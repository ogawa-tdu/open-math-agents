import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The oriented determinant identity on the sloping face of a simplex. -/
namespace OMA.SmoothStokes
noncomputable section

private theorem subtract_column {ι V : Type*} [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (f : V [⋀^ι]→ₗ[ℝ] ℂ) (w : ι → V) (o : ι)
    (s : Finset ι) (ho : o ∉ s) :
    f (fun j => if j ∈ s then w j - w o else w j) = f w := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hko : k ≠ o := by rintro rfl; exact ho (Finset.mem_insert_self _ _)
    have hos : o ∉ s := fun h => ho (Finset.mem_insert_of_mem h)
    let u := fun j => if j ∈ s then w j - w o else w j
    have he : (fun j => if j ∈ insert k s then w j - w o else w j) =
        Function.update u k (u k - u o) := by
      funext j
      by_cases hj : j = k
      · subst j
        simp [u,hk,hos]
      · simp [Finset.mem_insert,hj,u]
    rw [he,f.map_update_sub,Function.update_eq_self,f.map_update_self u hko,sub_zero]
    exact ih hos

/-- The sloping face has tangent vectors `v (j+1) - v 0`. Its evaluation is
the signed sum of the coordinate minors. -/
theorem sloping_face_eval {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V [⋀^Fin n]→ₗ[ℝ] ℂ) (v : Fin (n+1) → V) :
    f (fun j => v j.succ - v 0) = ∑ i : Fin (n+1), (-1 : ℤ)^i.val • f (i.removeNth v) := by
  let w : Fin (n+1) → ℝ × V := fun j => (1,v j)
  let g := f.compLinearMap (LinearMap.snd ℝ ℝ V)
  let l := (LinearMap.fst ℝ ℝ V).smulRight g
  let a := AlternatingMap.alternatizeUncurryFin l
  let s := (Finset.univ : Finset (Fin (n+1))).erase 0
  let d := fun j => if j ∈ s then w j - w 0 else w j
  have he : a d = a w := subtract_column a w 0 s (Finset.notMem_erase _ _)
  have d0 : d 0 = (1,v 0) := by simp [d,s,w]
  have ds (i : Fin n) : d i.succ = (0, v i.succ - v 0) := by simp [d,s,w,Prod.sub_def]
  have hd : a d = f (fun j => v j.succ - v 0) := by
    rw [show a d = ∑ i : Fin (n+1), (-1 : ℤ)^i.val • l (d i) (i.removeNth d) from
      AlternatingMap.alternatizeUncurryFin_apply _ _,Fin.sum_univ_succ]
    simp [l,g,d0,ds,Fin.tail,LinearMap.smulRight_apply,AlternatingMap.compLinearMap_apply]
  have hw : a w = ∑ i : Fin (n+1), (-1 : ℤ)^i.val • f (i.removeNth v) := by
    rw [show a w = ∑ i : Fin (n+1), (-1 : ℤ)^i.val • l (w i) (i.removeNth w) from
      AlternatingMap.alternatizeUncurryFin_apply _ _]
    simp [l,g,w,LinearMap.smulRight_apply,AlternatingMap.compLinearMap_apply]
    rfl
  exact hd.symm.trans (he.trans hw)

end
end OMA.SmoothStokes
