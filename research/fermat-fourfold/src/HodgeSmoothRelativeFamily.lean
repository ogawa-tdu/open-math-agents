import HodgeSmoothRelativeFaces
import HodgeSmoothSimplexApprox

/-! Simultaneous uniform smoothing in bounded degree. Faces commute exactly,
and every already-smooth singular simplex is fixed. -/
namespace OMA.SmoothRelativeApprox
open OMA.S_wp_hodge_conjecture
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure Approximation (N : ℕ) (δ : ℝ) (F : Family E) : Prop where
  smooth : ∀ k ≤ N, ∀ s, IsSmoothSimplex (F k s)
  fixes : ∀ k ≤ N, ∀ s, IsSmoothSimplex s → F k s = s
  near : ∀ k ≤ N, ∀ s (x : BarySimplex k), ‖F k s x - s x‖ ≤ δ
  faces : ∀ k < N, FaceCompatible F k

private def data (F : Family E) (s : Simplex (n+1) E) (i : Fin (n+2)) (x : Weights (n+1)) :=
  weightExtension (F n (simplexFace s i)) (i.removeNth x)

private theorem data_val {F : Family E} {δ} (hF : Approximation n δ F) (s : Simplex (n+1) E)
    (i : Fin (n+2)) (x : BarySimplex (n+1)) (hi : x.val i = 0) :
    data F s i x.val = F n (simplexFace s i) (removeFace i x hi) :=
  weightExtension_val (hF.smooth n le_rfl (simplexFace s i)) (removeFace i x hi)

private theorem next (F : Family E) {δ} (hδ : 0 < δ) (hF : Approximation n δ F) (s : Simplex (n+1) E) :
    ∃ t : Simplex (n+1) E, IsSmoothSimplex t ∧ (IsSmoothSimplex s → t = s) ∧
      (∀ i, simplexFace t i = F n (simplexFace s i)) ∧
      ∀ x : BarySimplex (n+1), ‖t x - s x‖ ≤ 3^(n+2)*δ := by
  by_cases hs : IsSmoothSimplex s
  · refine ⟨s,hs,fun _ => rfl,fun i => (hF.fixes n le_rfl _ (smooth_face_any hs i)).symm,?_⟩
    intro x
    simpa only [sub_self,norm_zero] using (mul_nonneg (by positivity : 0 ≤ (3:ℝ)^(n+2)) hδ.le)
  obtain ⟨f,hf,hfb⟩ := ambient_approx s hδ
  have hdata (i : Fin (n+2)) (r : ℕ) : ContDiff ℝ r (data F s i) := by
    apply (weightExtension_smooth (hF.smooth n le_rfl _) r).comp
    exact contDiff_pi.mpr (fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+2) => ℝ)
      (i.succAbove j)).contDiff)
  have hcomp (i j : Fin (n+2)) (x : BarySimplex (n+1)) (hi : x.val i = 0) (hj : x.val j = 0) :
      data F s i x.val = data F s j x.val := by
    rw [data_val hF s i x hi,data_val hF s j x hj]
    exact compatible_intersection F hF.faces s i j x hi hj
  have hbd (i : Fin (n+2)) (x : BarySimplex (n+1)) (hi : x.val i = 0) :
      ‖data F s i x.val - s x‖ ≤ δ := by
    rw [data_val hF s i x hi]
    have hn := hF.near n le_rfl (simplexFace s i) (removeFace i x hi)
    change ‖_ - s (insertFace i (removeFace i x hi))‖ ≤ δ at hn
    rwa [insert_remove] at hn
  obtain ⟨g,hg,he,hb⟩ := impose_faces s (data F s) hdata hcomp δ hδ.le hbd f hf hfb
  refine ⟨ofWeightMap g (hg 0).continuous,ofWeightMap_smooth hg,fun h => (hs h).elim,?_,hb⟩
  intro i
  ext x
  change g (insertFace i x).val = _
  have hi : (insertFace i x).val i = 0 := by rw [insert_weights]; simp
  rw [he i _ hi,data,insert_weights]
  have hrem : i.removeNth (i.insertNth (α := fun _ => ℝ) 0 x.val) = x.val := by ext j; simp [Fin.removeNth]
  rw [hrem,weightExtension_val (hF.smooth n le_rfl _)]

private theorem smooth_vertex (s : Simplex 0 E) : IsSmoothSimplex s := by
  let v := _root_.stdSimplex.vertex (0 : Fin 1) (S := ℝ)
  refine ⟨fun _ => s v,fun _ => contDiff_const,fun t => congrArg s ?_⟩
  apply Subtype.ext
  funext j
  have e := t.property.2
  fin_cases j
  simpa [v,_root_.stdSimplex.vertex] using e.symm

/-- In any prescribed finite range of dimensions one can smooth all singular
simplices at once, arbitrarily closely, relative to the smooth subcomplex. -/
theorem exists_approximation (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Family E, Approximation N ε F := by
  classical
  induction N generalizing ε with
  | zero =>
    refine ⟨fun _ s => s,?_⟩
    constructor
    · intro k hk s
      obtain rfl : k = 0 := by omega
      exact smooth_vertex s
    · exact fun _ _ _ _ => rfl
    · intro k hk s x
      simpa using hε.le
    · intro k hk
      omega
  | succ n ih =>
    let m := (3:ℝ)^(n+2)
    have h1 : 1 ≤ m := one_le_pow₀ (by norm_num)
    let δ := ε / m
    have hδ : 0 < δ := div_pos hε (lt_of_lt_of_le zero_lt_one h1)
    have hδε : δ ≤ ε := div_le_self hε.le h1
    obtain ⟨F,hF⟩ := ih hδ
    choose G smooth fix compat near using next F hδ hF
    let T : Family E := Function.update F (n+1) G
    have ht : T (n+1) = G := Function.update_self _ _ _
    have ho {k} (hk : k ≤ n) : T k = F k := Function.update_of_ne (by omega) _ _
    refine ⟨T,⟨?_,?_,?_,?_⟩⟩
    · intro k hk s
      rcases Nat.lt_or_eq_of_le hk with hi|rfl
      · rw [ho (by omega)]; exact hF.smooth _ (by omega) _
      · rw [ht]; exact smooth s
    · intro k hk s hs
      rcases Nat.lt_or_eq_of_le hk with hi|rfl
      · rw [ho (by omega)]; exact hF.fixes _ (by omega) _ hs
      · rw [ht]; exact fix s hs
    · intro k hk s x
      rcases Nat.lt_or_eq_of_le hk with hi|rfl
      · rw [ho (by omega)]; exact (hF.near _ (by omega) _ _).trans hδε
      · rw [ht]
        exact (near s x).trans (le_of_eq (mul_div_cancel₀ ε (by linarith : m ≠ 0)))
    · intro k hk s i
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hi|rfl
      · rw [ho (by omega),ho (by omega)]; exact hF.faces k hi s i
      · rw [ht,ho le_rfl]; exact compat s i

end
end OMA.SmoothRelativeApprox
