import H2CompletionStandalone
import SeedForestActual
import SeedForestOwnership
import FermatShallowLedger

/-! The seed-forest restriction for actual candidates in the public H2 statement. -/
namespace Erdos1052H2SeedForest
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedActual

theorem candidate_data {n : ℕ} (candidate : n∈Erdos1052H2Audit.candidates) :
    ByUnitaryProduct n ∧ seven⊆simple n ∧
    (∃ z : ℕ, z.Prime ∧ z≠2 ∧ z^2∣n ∧ z%3=2 ∧ z∣2^(padicValNat 2 n)+1) ∧
    ∀ z : ℕ, z.Prime → z≠2 → z^2∣n → z%3=2 →
      6<z ∧ 2≤n.factorization z ∧ Even (n.factorization z) := by
  obtain ⟨hn,_hns,S,hS,hadm,hcap,_h4,h3,h5,h7,h19,hN,_h16,_h64,h31,
    _hsmall,h607,h223,_h433,_h991,_h1213,_h1783,_h3967,_ho,_h31e,_hexc,_h31source,
    _h3e,_hx,_hlo,_hhi,hgap,_hnew⟩ := candidate
  have perf : ByUnitaryProduct n :=
    ⟨OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,hn.2⟩
  have hs : seven ⊆ simple n := seven_mem perf.2.ne' hS (fun p hp pn => (hgap p hp pn).1)
    h3 h5 h7 h19 h31 h223 h607
  obtain ⟨⟨z,zm,zd,zmod⟩,parity⟩ := hN S (fun _ h=>h)
    (fun p hp=>⟨((hS p).mp hp).1,hadm p hp⟩) hcap
  obtain ⟨zp,z2,zsq⟩ := (hS z).mp zm
  refine ⟨perf,hs,⟨z,zp,z2,zsq,zmod,zd⟩,?_⟩
  intro q qp q2 qsq qmod
  have mem := (hS q).mpr ⟨qp,q2,qsq⟩
  exact ⟨lt_of_lt_of_le (by decide : 6<128) (hadm q mem).1,
    (qp.pow_dvd_iff_le_factorization perf.2.ne').mp qsq,parity q mem qmod⟩

/-- All occurrences in the full recursive traversal, with weight v_z(p+1) at p. -/
theorem candidate_multiset_outside_two {n z : ℕ} (candidate : n∈Erdos1052H2Audit.candidates)
    (zp : z.Prime) (z2 : z≠2) (zsq : z^2∣n) (zmod : z%3=2) :
    ((simpleVisits n z).map (k z)).sum+2≤n.factorization z := by
  obtain ⟨perf,hs,_,data⟩ := candidate_data candidate
  obtain ⟨hz,hg,eg⟩ := data z zp z2 zsq zmod
  exact actual_outside_two perf hs hz zp zmod hg eg

/-- Distinct simple suppliers reached by the recursively traced factors of the seed shift. -/
noncomputable def inside (n z : ℕ) : Finset ℕ := (simpleVisits n z).toFinset

/-- Valuation still contributed by shifted factors outside the set of reachable simple primes. -/
def shiftWeight (n z p : ℕ) : ℕ := (1+p^(n.factorization p)).factorization z

theorem candidate_outside_two {n z : ℕ} (candidate : n∈Erdos1052H2Audit.candidates)
    (zp : z.Prime) (z2 : z≠2) (zsq : z^2∣n) (zmod : z%3=2) :
    (∑ q∈inside n z, k z q)+2 ≤ n.factorization z := by
  obtain ⟨perf,hs,_,data⟩ := candidate_data candidate
  obtain ⟨hz,hg,eg⟩ := data z zp z2 zsq zmod
  exact actual_set_outside_two perf hs hz zp zmod hg eg

theorem candidate_external_weight {n z : ℕ} (candidate : n∈Erdos1052H2Audit.candidates)
    (zp : z.Prime) (z2 : z≠2) (zsq : z^2∣n) (zmod : z%3=2) :
    2 ≤ ∑ q∈n.primeFactors \ inside n z, shiftWeight n z q := by
  have bound := candidate_outside_two candidate zp z2 zsq zmod
  have perf := (candidate_data candidate).1
  have sub : inside n z⊆n.primeFactors :=
    fun q h => (mem_simple (simpleVisits_subset n z h)).1
  have internal : ∑ q∈inside n z,shiftWeight n z q = ∑ q∈inside n z,k z q := by
    apply Finset.sum_congr rfl
    intro q h
    simp only [shiftWeight,k,(mem_simple (simpleVisits_subset n z h)).2.2,pow_one,Nat.add_comm 1 q]
  have total := Finset.sum_sdiff sub (f:=shiftWeight n z)
  rw [internal,show (∑ p∈n.primeFactors,shiftWeight n z p)=n.factorization z from
    Erdos1052SeedFactors.valuation_sum perf z2] at total
  omega

/-- The public H2 hypotheses guarantee a seed dividing the binary shift, for which
at least two valuation units must come from outside its complete simple forest. -/
theorem exists_seed_external_weight {n : ℕ} (candidate : n∈Erdos1052H2Audit.candidates) :
    ∃ z : ℕ, z.Prime ∧ z≠2 ∧ z^2∣n ∧ z%3=2 ∧ z∣2^(padicValNat 2 n)+1 ∧
      2 ≤ ∑ q∈n.primeFactors \ inside n z, shiftWeight n z q := by
  obtain ⟨_,_,⟨z,zp,z2,zsq,zmod,zbin⟩,_⟩ := candidate_data candidate
  exact ⟨z,zp,z2,zsq,zmod,zbin,candidate_external_weight candidate zp z2 zsq zmod⟩

private theorem candidate_seed_range {n z : ℕ} (candidate : n∈Erdos1052H2Audit.candidates)
    (zp : z.Prime) (z2 : z≠2) (zsq : z^2∣n) (zmod : z%3=2) :
    Odd (n.factorization 3967) ∧ 7756≤z := by
  obtain ⟨_,_,S,sup,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hR,_,_,_,_,_,_,_,gap,_⟩ :=
    candidate
  have member := (sup z).mpr ⟨zp,z2,zsq⟩
  have ne : z≠3967 := by rintro rfl; norm_num at zmod
  exact ⟨hR,(gap z member ne).1⟩

private theorem donor_size {n z q : ℕ} (perf : ByUnitaryProduct n) (hs : seven⊆simple n)
    (qs : q∈simple n) (zp : z.Prime) (z2 : z≠2) (zmod : z%3=2) (big : 6<z)
    (div : z∣q+1) : 4*z≤q+1 := by
  have qlo : z≤q+1 := Nat.le_of_dvd (by omega) div
  have qm := simple_mod_three perf hs qs (by omega) (by omega)
  obtain ⟨m,eq⟩ := div
  have evenZ : z%2=1 := by obtain ⟨u,hu⟩ := zp.odd_of_ne_two z2; omega
  have evenQ := (Erdos1052SeedFactors.simple_shift_even qs)
  have me : m%2=0 := by
    have e := Nat.mod_eq_zero_of_dvd evenQ
    rw [eq,Nat.mul_mod,evenZ,one_mul,Nat.mod_mod] at e
    exact e
  have mt : m%3=1 := by
    have h : (q+1)%3=2 := by omega
    rw [eq,Nat.mul_mod,zmod] at h
    omega
  have mlo : 4≤m := by omega
  rw [eq,Nat.mul_comm 4]
  exact Nat.mul_le_mul_left z mlo

/-- In the three-repeated-prime Fermat branch, at least one simple supplier lies outside
the seed's entire descendant set. Its size follows from its residues modulo two and three. -/
theorem candidate_fermat_external {n w z : ℕ} (candidate : n∈Erdos1052H2Audit.candidates)
    (hS : ∀ p, p∈({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (zmod : z%3=2) (hz : z=2^(n.factorization 2)+1) (wz : ¬z∣1+w^n.factorization w) :
    ∃ q∈simple n, q∉inside n z ∧ z∣q+1 ∧ 4*z≤q+1 := by
  obtain ⟨perf,hs,_,data⟩ := candidate_data candidate
  obtain ⟨zp,z2,zsq⟩ := (hS z).mp (by simp)
  obtain ⟨lo,glo,eg⟩ := data z zp z2 zsq zmod
  obtain ⟨hR,big⟩ := candidate_seed_range candidate zp z2 zsq zmod
  have balance := Erdos1052FermatShallow.balance perf hS hR (by omega) hz wz
  have bal : n.factorization z≤1+∑ q∈simple n,k z q := by
    simpa only [k,Nat.add_comm 1] using balance.le
  obtain ⟨q,qs,out,div⟩ := exists_simple_outside perf hs lo zp zmod glo eg bal
  exact ⟨q,qs,out,div,donor_size perf hs qs zp z2 zmod lo div⟩

end Erdos1052H2SeedForest
#print axioms Erdos1052H2SeedForest.candidate_data
#print axioms Erdos1052H2SeedForest.candidate_multiset_outside_two
#print axioms Erdos1052H2SeedForest.candidate_outside_two
#print axioms Erdos1052H2SeedForest.candidate_external_weight
#print axioms Erdos1052H2SeedForest.exists_seed_external_weight
#print axioms Erdos1052H2SeedForest.candidate_fermat_external
