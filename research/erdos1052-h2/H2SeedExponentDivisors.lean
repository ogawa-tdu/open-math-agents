import H2MultiplierDivisors

/-! Exclude exact powers of two in the exponent of the fixed seed. -/
namespace Erdos1052LayerCuts
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2PairModThree
open Erdos1052H2Audit Erdos1052H2ExponentCert Erdos1052H2SeedForest

private def seedCases : List (ℕ × ℕ × ℕ) := [
  (0,11,0),
  (1,8681,0),
  (2,17,0),
  (3,257,0),
  (4,4365089,0),
  (5,1409,0),
  (6,641,0),
  (7,14379237889,14379237889),
  (8,2478250459649,0),
  (9,70657,70657),
  (10,341114881,170557441),
  (11,730882049,0),
  (12,4513793,0),
  (15,3604481,0),
  (17,13108510721,0),
  (18,2967994369,2967994369),
  (20,211812353,0),
  (21,84013918191617,0),
  (23,3238002689,0)]

def excludedSeedOrders : List ℕ := seedCases.map Prod.fst

private def certs : List Entry := [
  (2,1,[]),
  (3,2,[2]),
  (5,2,[2,2]),
  (7,3,[2,3]),
  (11,2,[2,5]),
  (17,3,[2,2,2,2]),
  (19,2,[2,3,3]),
  (23,5,[2,11]),
  (37,2,[2,2,3,3]),
  (43,3,[2,3,7]),
  (71,7,[2,5,7]),
  (173,2,[2,2,43]),
  (191,19,[2,5,19]),
  (347,2,[2,173]),
  (2131,2,[2,3,5,71]),
  (70657,7,[2,2,2,2,2,2,2,2,2,2,3,23]),
  (170557441,11,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,347]),
  (341114881,11,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,347]),
  (2967994369,13,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,17,37]),
  (14379237889,29,[2,2,2,2,2,2,2,2,2,3,23,191,2131])]

set_option maxRecDepth 16000 in
private theorem certs_ok : certs.all (validEntryWithFuel 64 (certs.map Prod.fst)) = true := by
  decide +kernel

private abbrev admissibleShift (p : ℕ) := p ∈ certs.map Prod.fst ∧ 44089<p ∧ p%3=1

private def entryTest (entry : ℕ × ℕ × ℕ) :=
  let (j,p,q) := entry
  decide (j<25 ∧ modularPower p 25 65537 (2^j)+1=p ∧
    ((p%3=2 ∧ ¬2∣p ∧ ¬5∣p ∧ p.Coprime 65537) ∨
      (admissibleShift p ∧ admissibleShift q ∧ (q=p ∨ q∣p+1) ∧
       (5∣q+1 ∨ 7∣q+1 ∨ 11∣q+1))))

private theorem cases_ok : seedCases.all entryTest = true := by decide +kernel

private theorem seed_row {n : ℕ} (cand : n∈candidates) (s : LayerSupport n 4) :
    65537^(n.factorization 65537)+1 ∣ 2*n := by
  have perf := (candidate_data cand).1
  have zp : Nat.Prime 65537 := by norm_num
  have zn : 65537∣n := (zp.dvd_mul.mp (show 65537∣2*n from s.layer)).resolve_left (by decide)
  have mem := Nat.mem_primeFactors.mpr ⟨zp,zn,perf.2.ne'⟩
  have full := Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) mem
  rwa [perf.1,Nat.add_comm 1] at full

/-- A row at a certified index cannot divide 2n. Direct obstructions need
no primality certificate; the shifted cases use at most two simple rows. -/
theorem excluded_seed_row {n j : ℕ} (s : LayerSupport n 4) (index : j∈excludedSeedOrders) :
    ¬65537^(2^j)+1 ∣ 2*n := by
  intro row
  obtain ⟨⟨i,p,q⟩,mem,idxEq⟩ := List.mem_map.mp index
  change i=j at idxEq
  subst i
  obtain ⟨jb,powCheck,reason⟩ := of_decide_eq_true (List.all_eq_true.mp cases_ok _ mem)
  have bound : (2:ℕ)^j<2^25 := Nat.pow_lt_pow_right (by decide) jb
  have h := (modularPower_modEq p 25 65537 (2^j) bound).symm.add_right 1
  change (65537^(2^j)+1)%p=(modularPower p 25 65537 (2^j)+1)%p at h
  rw [powCheck,Nat.mod_self] at h
  have pn := (Nat.dvd_of_mod_eq_zero h).trans row
  rcases reason with ⟨res,two,five,cop⟩ | ⟨pd,qd,edge,bad⟩
  · obtain ⟨r,rp,rd,rm⟩ := witness_prime res
    have eq := s.exceptional r rp (rd.trans pn) (fun e => two (e ▸ rd)) (fun e => five (e ▸ rd)) rm
    have rf : r∣65537 := eq ▸ s.seed_dvd
    exact rp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd rd rf)
  · have shift (x : ℕ) (test : admissibleShift x) (div : x∣2*n) :=
      s.shift_of_dvd x (lucas_sound 64 certs certs_ok x test.1) div test.2.1 test.2.2
    have first := shift p pd pn
    change q=p ∨ q∣p+1 at edge
    have qn : q∣2*n := by
      rcases edge with eq | div
      · rw [eq]
        exact pn
      · exact div.trans first.1
    have second := shift q qd qn
    rcases bad with h5 | h7 | h11
    · exact second.2.1 h5
    · exact second.2.2.1 h7
    · have e := s.small 11 (by decide) (h11.trans second.1) (by decide)
      norm_num at e

/-- Every odd multiple of a blocked exponent is excluded at once. -/
theorem seed_order_lift {n m j : ℕ} (cand : n∈candidates)
    (ha : padicValNat 2 n=2^4*m) (hm : Odd m) (idx : j∈excludedSeedOrders)
    (dv : 2^j∣n.factorization 65537) : 2^(j+1)∣n.factorization 65537 := by
  obtain ⟨s⟩ := candidate_layer_support cand (by decide : 1<4) ha hm
  obtain ⟨k,hk⟩ := dv
  by_cases evenK : 2∣k
  · obtain ⟨b,hb⟩ := evenK
    refine ⟨b,?_⟩
    rw [hk,hb,pow_succ,Nat.mul_assoc]
  · have ko : Odd k := Nat.odd_iff.mpr (by omega)
    have full := seed_row cand s
    rw [hk,pow_mul] at full
    have subrow : 65537^(2^j)+1 ∣ (65537^(2^j))^k+1 := by
      simpa using ko.nat_add_dvd_pow_add_pow (65537^(2^j)) 1
    exact (excluded_seed_row s idx (subrow.trans full)).elim

/-- Unconditional throughout layer four, using the complete initial segment. -/
theorem layer_four_seed_divisibility {n m : ℕ} (cand : n∈candidates)
    (ha : padicValNat 2 n=2^4*m) (hm : Odd m) : 8192 ∣ n.factorization 65537 := by
  have cover : (List.range 13).all (fun j => decide (j∈excludedSeedOrders)) = true := by decide +kernel
  have all (j : ℕ) (le : j≤13) : 2^j∣n.factorization 65537 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have mem := of_decide_eq_true (List.all_eq_true.mp cover j (List.mem_range.mpr (by omega)))
      exact seed_order_lift cand ha hm mem (ih (by omega))
  exact all 13 (by decide)

/-- The unit multiplier is excluded by the existing lower bound from the
seven compulsory simple rows. -/
theorem layer_four_binary_at_least_1552 {n m : ℕ} (cand : n∈candidates)
    (ha : padicValNat 2 n=2^4*m) (hm : Odd m) : 1552≤padicValNat 2 n := by
  obtain ⟨perf,sevenIn,_⟩ := candidate_data cand
  have low := Erdos1052H2Two.binary_lower perf sevenIn
  have gap := layer_four_multiplier_gap cand ha hm
  change padicValNat 2 n=16*m at ha
  omega

/-- The exact fixed-branch balance now forces all but one of these units
to come from simple rows. -/
theorem layer_four_raised_simple_supply {n m w : ℕ} (cand : n∈candidates)
    (ha : padicValNat 2 n=2^4*m) (hm : Odd m)
    (hs : ∀ q, q ∈ ({3967,w,65537} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (wl : w ∈ ([20809,21031,22531,23011,24391] : List ℕ)) :
    8192-1 ≤ ∑ p ∈ simple n,(p+1).factorization 65537 := by
  have bal := layer_four_simple_balance cand ha hm hs wl
  obtain ⟨zp,_,sq⟩ := (hs 65537).mp (by simp)
  have pos := (zp.pow_dvd_iff_le_factorization (candidate_data cand).1.2.ne').mp sq
  have lower := Nat.le_of_dvd (by omega : 0<n.factorization 65537)
    (layer_four_seed_divisibility cand ha hm)
  omega

end Erdos1052LayerCuts
