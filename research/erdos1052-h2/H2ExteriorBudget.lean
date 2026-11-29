import H2SeedReceiver
import H2ActualPath

/-! At external weight two, the binary term and the first simple donor
exhaust the budget. All the quotients on the actual ascending trace are
therefore prime to the seed, including the initial and terminal quotients. -/
namespace Erdos1052H2Exterior
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedActual
open Erdos1052H2SeedForest Erdos1052H2Path

private theorem two_slots {s : Finset ℕ} {f : ℕ → ℕ} {q : ℕ}
    (two : 2 ∈ s) (donor : q ∈ s) (ne : q ≠ 2)
    (one : f 2 = 1) (positive : 0 < f q) (total : ∑ p ∈ s, f p = 2) :
    f q = 1 ∧ ∀ p ∈ s, p ≠ 2 → p ≠ q → f p = 0 := by
  classical
  have qmem := Finset.mem_erase.mpr ⟨ne, donor⟩
  have h₂ := Finset.add_sum_erase s f two
  have hq := Finset.add_sum_erase (s.erase 2) f qmem
  constructor
  · omega
  · intro p hp hp2 hpq
    have pm : p ∈ (s.erase 2).erase q :=
      Finset.mem_erase.mpr ⟨hpq, Finset.mem_erase.mpr ⟨hp2, hp⟩⟩
    have h := Finset.add_sum_erase ((s.erase 2).erase q) f pm
    omega

/-- Exactly one unit at q and no z in the shifted terms of any other
exterior odd source. No bound on the labels of interior vertices is needed. -/
theorem external_rows {n z q : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (zp : z.Prime) (z2 : z ≠ 2) (zsq : z^2 ∣ n) (zm : z%3 = 2)
    (hz : z = 2^(n.factorization 2)+1)
    (qs : q ∈ simple n) (qout : q ∉ inside n z) (div : z ∣ q+1)
    (total : ∑ p ∈ n.primeFactors \ inside n z, shiftWeight n z p = 2) :
    (q+1).factorization z = 1 ∧
    ∀ p ∈ n.primeFactors \ inside n z, p ≠ 2 → p ≠ q →
      ¬ z ∣ 1+p^(n.factorization p) := by
  classical
  obtain ⟨perf, _, _, data⟩ := candidate_data cand
  have zlo := (data z zp z2 zsq zm).1
  have twoD : 2 ∣ n := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h, pow_zero] at hz
    omega
  have tm : 2 ∈ n.primeFactors \ inside n z := Finset.mem_sdiff.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,twoD,perf.2.ne'⟩,
     fun hi => (mem_simple (simpleVisits_subset n z hi)).2.1 rfl⟩
  have qm := Finset.mem_sdiff.mpr ⟨(mem_simple qs).1,qout⟩
  have one : shiftWeight n z 2 = 1 := by
    simp only [shiftWeight, Nat.add_comm 1, ← hz, zp.factorization_self]
  have eq : shiftWeight n z q = (q+1).factorization z := by
    simp only [shiftWeight,(mem_simple qs).2.2,pow_one,Nat.add_comm 1 q]
  have pos := zp.factorization_pos_of_dvd (by omega : q+1 ≠ 0) div
  have qpos : 0 < shiftWeight n z q := by simpa only [eq] using pos
  obtain ⟨single,rest⟩ := two_slots tm qm (mem_simple qs).2.1 one qpos total
  refine ⟨by simpa only [eq] using single, ?_⟩
  intro p hp hp2 hpq hd
  have h := rest p hp hp2 hpq
  have positive := zp.factorization_pos_of_dvd (by omega : 1+p^(n.factorization p) ≠ 0) hd
  change (1+p^(n.factorization p)).factorization z = 0 at h
  omega

private theorem initial_free {q z : ℕ} (zp : z.Prime) (div : z ∣ q+1)
    (single : (q+1).factorization z = 1) : ¬ z ∣ (q+1)/z := by
  intro h
  obtain ⟨k,hk⟩ := h
  have sq : z^2 ∣ q+1 := by
    refine ⟨k, ?_⟩
    calc q+1 = ((q+1)/z)*z := (Nat.div_mul_cancel div).symm
         _ = z^2*k := by rw [hk]; ring
  have le := (zp.pow_dvd_iff_le_factorization (by omega : q+1 ≠ 0)).mp sq
  omega

private theorem upstream_out {n z x y : ℕ} (xs : x ∈ simple n)
    (outside : x ∉ inside n z) (edge : upstream n x y) : y ∉ inside n z := by
  intro hy
  have kid : x ∈ kids n y := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_simple xs).1,
      edge.2.2, by omega⟩, xs⟩
  exact outside (visit_child hy kid)

/-- This is quantified over the very same quotient list as the arithmetic
identity; changing the path or choosing arbitrary even coefficients is unnecessary. -/
theorem path_product_free {n z q r : ℕ} {cs : List ℕ} (zp : z.Prime)
    (qs : q ∈ simple n) (qout : q ∉ inside n z)
    (rows : ∀ p ∈ n.primeFactors \ inside n z, p ≠ 2 → p ≠ q →
      ¬ z ∣ 1+p^(n.factorization p))
    (div : z ∣ q+1) (single : (q+1).factorization z = 1)
    (path : Trace (upstream n) q r cs) :
    r ∈ simple n ∧ r ∉ inside n z ∧ q ≤ r ∧ ¬ z ∣ prodCoeff ((q+1)/z) cs := by
  induction path with
  | nil => exact ⟨qs,qout,le_rfl,initial_free zp div single⟩
  | @snoc x y cs _ edge ih =>
    obtain ⟨xs,xout,qx,xfree⟩ := ih
    have ys := edge.1
    have yout := upstream_out xs xout edge
    have qy := lt_of_le_of_lt qx edge.2.1
    have bad := rows y (Finset.mem_sdiff.mpr ⟨(mem_simple ys).1,yout⟩)
      (mem_simple ys).2.1 (Ne.symm (Nat.ne_of_lt qy))
    rw [(mem_simple ys).2.2,pow_one,Nat.add_comm 1 y] at bad
    refine ⟨ys,yout,qy.le,?_⟩
    intro h
    rcases zp.dvd_mul.mp h with hc|hp
    · apply bad
      rw [← Nat.div_mul_cancel edge.2.2]
      exact hc.trans (dvd_mul_right _ _)
    · exact xfree hp

theorem terminal_product_free {n z q r b : ℕ} {cs : List ℕ} (zp : z.Prime)
    (qs : q ∈ simple n) (qout : q ∉ inside n z) (div : z ∣ q+1)
    (single : (q+1).factorization z = 1)
    (rows : ∀ p ∈ n.primeFactors \ inside n z, p ≠ 2 → p ≠ q →
      ¬ z ∣ 1+p^(n.factorization p))
    (path : Trace (upstream n) q r cs)
    (bp : b.Prime) (b2 : b ≠ 2) (bsq : b^2 ∣ n) (npos : 0 < n)
    (terminal : r ∣ b^(n.factorization b)+1) :
    ¬ z ∣ ((b^(n.factorization b)+1)/r)*prodCoeff ((q+1)/z) cs := by
  have rep := (bp.pow_dvd_iff_le_factorization npos.ne').mp bsq
  have bs : b ∉ simple n := fun h => by
    have one := (mem_simple h).2.2
    omega
  have bm := Nat.mem_primeFactors.mpr ⟨bp,(dvd_pow_self b (by decide : 2≠0)).trans bsq,npos.ne'⟩
  have bad := rows b (Finset.mem_sdiff.mpr ⟨bm,fun h => bs (simpleVisits_subset n z h)⟩)
    b2 (fun eq => by subst b; exact bs qs)
  rw [Nat.add_comm 1] at bad
  intro h
  rcases zp.dvd_mul.mp h with hd|hp
  · apply bad
    rw [← Nat.div_mul_cancel terminal]
    exact hd.trans (dvd_mul_right _ _)
  · exact (path_product_free zp qs qout rows div single path).2.2.2 hp

/-- Candidate-level statement with the same witness for the affine identity,
the reduced fraction, and the nondivisibility assertions. -/
theorem candidate_weight_two_coefficients {n w z : ℕ}
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (zm : z%3 = 2) (hz : z = 2^(n.factorization 2)+1)
    (wz : ¬z ∣ 1+w^(n.factorization w))
    (total : ∑ p ∈ n.primeFactors \ inside n z, shiftWeight n z p = 2) :
    ∃ q r b L cs c₀ d A J,
      q ∈ simple n ∧ q ∉ inside n z ∧ r ∈ simple n ∧ r ∉ inside n z ∧ q ≤ r ∧
      ((b = 3967 ∧ L = 3968) ∨ (b = w ∧ L = 2)) ∧
      ActualCoefficients n z q r b L cs c₀ d A J ∧
      (q+1).factorization z = 1 ∧ (¬ z ∣ A) ∧ (¬ z ∣ J) := by
  classical
  obtain ⟨q,r,b,L,cs,c₀,d,A,J,qs,qo,rs,ro,qr,alt,cert⟩ :=
    candidate_actual_coefficients cand hS zm hz wz
  obtain ⟨zp,z2,zsq⟩ := (hS z).mp (by simp)
  have zd : z ∣ q+1 := ⟨c₀, cert.initial_eq.trans (Nat.mul_comm _ _)⟩
  obtain ⟨single,rows⟩ := external_rows cand zp z2 zsq zm hz qs qo zd total
  have bm : b ∈ ({3967,w,z}:Finset ℕ) := by
    rcases alt with h|h <;> simp [h.1]
  obtain ⟨bp,b2,bsq⟩ := (hS b).mp bm
  have term : r ∣ b^(n.factorization b)+1 := ⟨d,cert.terminal_eq.trans (Nat.mul_comm _ _)⟩
  have afree : ¬ z ∣ A := by
    rw [cert.product,cert.initial,cert.terminal]
    exact terminal_product_free zp qs qo zd single rows cert.path bp b2 bsq
      (candidate_data cand).1.2 term
  have bns : b ∉ simple n := by
    have rep := (bp.pow_dvd_iff_le_factorization (candidate_data cand).1.2.ne').mp bsq
    intro h
    have one := (mem_simple h).2.2
    omega
  have bmem := Nat.mem_primeFactors.mpr ⟨bp,(dvd_pow_self b (by decide : 2≠0)).trans bsq,
    (candidate_data cand).1.2.ne'⟩
  have bfree := rows b (Finset.mem_sdiff.mpr ⟨bmem,fun h => bns (simpleVisits_subset n z h)⟩)
    b2 (fun eq => by subst b; exact bns qs)
  rw [Nat.add_comm 1] at bfree
  have jfree : ¬ z ∣ J := by
    intro hJ
    apply bfree
    have hzsum : z ∣ (b^(n.factorization b)+1)+J := by
      rw [cert.additive]
      exact dvd_mul_left _ _
    have hs := Nat.dvd_sub hzsum hJ
    simpa only [Nat.add_sub_cancel] using hs
  exact ⟨q,r,b,L,cs,c₀,d,A,J,qs,qo,rs,ro,qr,alt,cert,single,afree,jfree⟩

end Erdos1052H2Exterior

#print axioms Erdos1052H2Exterior.candidate_weight_two_coefficients
