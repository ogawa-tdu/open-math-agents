import HPLVertex

/-! A uniform finite family of linear tests for fibers of bounded cardinality.
If a point lies outside the fiber, the product of the Vandermonde polynomials
of its differences from the fiber points is nonzero, of degree at most nk.
Thus at least one of nk+1 fixed evaluations detects the point. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.HodgeLelong Polynomial
variable {n k : ℕ}

def probe (n : ℕ) (t : ℂ) : HomVec n →L[ℂ] ℂ :=
  ∑ j : Fin (n+1), t ^ j.val • (ContinuousLinearMap.proj j : HomVec n →L[ℂ] ℂ)

def encoded (v : HomVec n) : ℂ[X] :=
  ∑ j : Fin (n+1), C (v j) * X ^ j.val

theorem encoded_eval (v : HomVec n) (t : ℂ) :
    (encoded v).eval t = probe n t v := by
  rw [encoded,eval_finsetSum,probe,sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X]
  exact mul_comm _ _

theorem encoded_degree (v : HomVec n) : (encoded v).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.isLt)

theorem encoded_ne_zero {v : HomVec n} (hv : v ≠ 0) : encoded v ≠ 0 := by
  intro he
  apply hv
  funext i
  have h := congrArg (fun P : ℂ[X] => P.coeff i.val) he
  simpa [encoded,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj] using h

theorem probe_detects (z : HomVec n) (S : Finset (HomVec n)) (hs : S.card ≤ k)
    (h : ∀ i : Fin (k*n+1), ∃ y ∈ S, probe n i.val z = probe n i.val y) : z ∈ S := by
  classical
  by_contra hn
  let P := ∏ y ∈ S, encoded (z - y)
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y hy =>
    encoded_ne_zero (sub_ne_zero.mpr fun e => hn (e.symm ▸ hy))
  have deg : P.natDegree ≤ k*n := by
    refine (natDegree_prod_le S (fun y => encoded (z-y))).trans ?_
    calc
      _ ≤ ∑ _y ∈ S, n := Finset.sum_le_sum fun _ _ => encoded_degree _
      _ = S.card * n := by simp
      _ ≤ k*n := Nat.mul_le_mul_right n hs
  let T := (Finset.range (k*n+1)).image (Nat.cast : ℕ → ℂ)
  have ht : T.card = k*n+1 := by
    rw [show T = _ from rfl, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have roots : T.val ⊆ P.roots := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (show x ∈ T from hx)
    obtain ⟨y,hy,he⟩ := h ⟨i,Finset.mem_range.mp hi⟩
    rw [mem_roots hp, IsRoot, show P = _ from rfl, eval_prod]
    exact Finset.prod_eq_zero hy (by rw [encoded_eval,map_sub,sub_eq_zero]; exact he)
  exact Nat.not_succ_le_self _ (ht ▸ (card_le_degree_of_subset_roots roots).trans deg)

theorem finite_probes (n k : ℕ) :
    ∃ (m : ℕ) (L : Fin m → HomVec n →L[ℂ] ℂ),
    ∀ (z : HomVec n) (S : Finset (HomVec n)), S.card ≤ k →
      (∀ i, ∃ y ∈ S, L i z = L i y) → z ∈ S :=
  ⟨k*n+1,fun i => probe n i.val,fun z S hs h => probe_detects z S hs h⟩

end OMA.HodgeStein
