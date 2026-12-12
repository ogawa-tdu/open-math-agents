import HodgeSmoothRelativeApprox

/-! Compatibility of prescribed data on the intersections of official faces. -/
namespace OMA.SmoothRelativeApprox
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
noncomputable section
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev insertFace (i : Fin (n+2)) (x : BarySimplex n) : BarySimplex (n+1) := _root_.stdSimplex.map i.succAbove x

theorem insert_weights (i : Fin (n+2)) (b : BarySimplex n) :
    (insertFace i b).val = i.insertNth 0 b.val := by
  funext j
  induction j using i.succAboveCases with
  | x => simp [_root_.stdSimplex.map,FunOnFinite.linearMap_apply_apply,Fin.succAbove_ne]
  | p j =>
    simp [_root_.stdSimplex.map,FunOnFinite.linearMap_apply_apply,i.succAbove_right_injective.eq_iff]
    rw [show (Finset.univ.filter (fun t : Fin (n+1) => t = j)) = {j} by ext t; simp]
    simp
    rfl

def removeFace (i : Fin (n+2)) (x : BarySimplex (n+1)) (h : x.val i = 0) : BarySimplex n :=
  ⟨i.removeNth x.val,fun j => x.property.1 _,by
    have hs := x.property.2
    rw [Fin.sum_univ_succAbove _ i,h,zero_add] at hs
    exact hs⟩

theorem insert_remove (i : Fin (n+2)) (x : BarySimplex (n+1)) (h : x.val i = 0) :
    insertFace i (removeFace i x h) = x := by
  apply Subtype.ext
  rw [insert_weights]
  exact h ▸ Fin.insertNth_self_removeNth i x.val

private theorem ins_inj (i : Fin (n+2)) : Function.Injective (insertFace i) := by
  intro x y h
  apply Subtype.ext
  funext j
  have e := congrArg (fun b : BarySimplex (n+1) => b.val (i.succAbove j)) h
  simpa only [insert_weights,Fin.insertNth_apply_succAbove] using e

/-- A smooth simplex regarded as a smooth map on all barycentric weight vectors. -/
def weightExtension (s : Simplex n E) (x : Weights n) : E :=
  simplexExtension s (fun k => x k.succ)

theorem weightExtension_smooth {s : Simplex n E} (hs : IsSmoothSimplex s) (r : ℕ) :
    ContDiff ℝ r (weightExtension s) := by
  have h : ContDiff ℝ r (simplexExtension s) := by
    simpa only [simplexExtension,dif_pos hs] using hs.choose_spec.1 r
  exact h.comp (contDiff_pi.mpr fun i => by fun_prop)

theorem weightExtension_val {s : Simplex n E} (hs : IsSmoothSimplex s) (b : BarySimplex n) :
    weightExtension s b.val = s b := by
  simpa only [weightExtension,simplexExtension,dif_pos hs] using hs.choose_spec.2 b

def ofWeightMap (f : Weights n → E) (hf : Continuous f) : Simplex n E :=
  ⟨fun b => f b.val,hf.comp continuous_subtype_val⟩

theorem ofWeightMap_smooth {f : Weights n → E} (hf : ∀ r : ℕ, ContDiff ℝ r f) :
    IsSmoothSimplex (ofWeightMap f (hf 0).continuous) := by
  let w (x : Param n) : Weights n := Fin.cons (1-∑ i, x i) x
  refine ⟨f ∘ w,fun r => (hf r).comp (contDiff_pi.mpr (fun j => ?_)),fun b => ?_⟩
  · induction j using Fin.cases with
    | zero => change ContDiff ℝ r (fun x : Param n => 1 - ∑ i, x i); fun_prop
    | succ j => change ContDiff ℝ r (fun x : Param n => x j); fun_prop
  · apply congrArg f
    ext j
    induction j using Fin.cases with
    | zero =>
      have hh := b.property.2
      rw [Fin.sum_univ_succ] at hh
      change 1 - ∑ i : Fin n, b.val i.succ = b.val 0
      linarith
    | succ j => rfl

theorem smooth_face_any {s : Simplex (n+1) E} (hs : IsSmoothSimplex s) (i : Fin (n+2)) :
    IsSmoothSimplex (simplexFace s i) := by
  let f (x : Weights n) := weightExtension s (i.insertNth 0 x)
  have hf (r : ℕ) : ContDiff ℝ r f := by
    apply (weightExtension_smooth hs r).comp
    apply contDiff_pi.mpr
    intro j
    induction j using i.succAboveCases with
    | x => simp only [Fin.insertNth_apply_same]; exact contDiff_const
    | p j => simp only [Fin.insertNth_apply_succAbove]; fun_prop
  have he : simplexFace s i = ofWeightMap f (hf 0).continuous := by
    ext b
    change s (insertFace i b) = weightExtension s (i.insertNth 0 b.val)
    rw [← insert_weights,weightExtension_val hs]
  rw [he]
  exact ofWeightMap_smooth hf

abbrev Family (E : Type*) [TopologicalSpace E] := (n : ℕ) → Simplex n E → Simplex n E
def FaceCompatible (F : Family E) (n : ℕ) :=
  ∀ (s : Simplex (n+1) E) (i : Fin (n+2)), simplexFace (F (n+1) s) i = F n (simplexFace s i)

omit [NormedSpace ℝ E] in
theorem compatible_intersection (F : Family E) (hc : ∀ k < n, FaceCompatible F k)
    (s : Simplex (n+1) E) (i j : Fin (n+2)) (x : BarySimplex (n+1))
    (hi : x.val i = 0) (hj : x.val j = 0) :
    F n (simplexFace s i) (removeFace i x hi) = F n (simplexFace s j) (removeFace j x hj) := by
  cases n with
  | zero =>
    by_cases h : i = j
    · subst j
      rfl
    · exfalso
      have hp (k : Fin 2) : x.val k = 0 := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> first | assumption | contradiction
      simpa [hp] using x.property.2
  | succ n =>
    induction j using i.succAboveCases with
    | x => rfl
    | p j =>
      let b := removeFace i x hi
      have hz : b.val j = 0 := hj
      let z := removeFace j b hz
      have hz₁ : insertFace j z = b := insert_remove _ _ _
      have hz₂ : insertFace (j.predAbove i) z = removeFace (i.succAbove j) x hj := by
        apply ins_inj (i.succAbove j)
        rw [insert_remove]
        change _root_.stdSimplex.map _ (_root_.stdSimplex.map _ z) = x
        rw [_root_.stdSimplex.map_comp_apply,
          show (i.succAbove j).succAbove ∘ (j.predAbove i).succAbove = i.succAbove ∘ j.succAbove
            from funext (Fin.succAbove_succAbove_succAbove_predAbove i j),
          ← _root_.stdSimplex.map_comp_apply]
        exact (congrArg (insertFace i) hz₁).trans (insert_remove _ _ _)
      change F (n+1) (simplexFace s i) b = _
      rw [← hz₁,← hz₂]
      change simplexFace (F (n+1) (simplexFace s i)) j z =
        simplexFace (F (n+1) (simplexFace s (i.succAbove j))) (j.predAbove i) z
      rw [hc n (by omega),hc n (by omega),doubleFace_swap]

end
end OMA.SmoothRelativeApprox
