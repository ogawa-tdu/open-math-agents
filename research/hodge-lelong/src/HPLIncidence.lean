import Mathlib

/-! Local parametrization of the union of the kernels of a C¹ family.
A fixed right inverse trivializes the moving kernel, with no rank or
regular-value assertion about an infinite dimensional space. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Set Filter
open scoped Topology
variable {E A B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {U : Set E} {J : E → A →L[ℝ] B}

theorem incidence_chart (ho : IsOpen U) (hj : ContDiffOn ℝ 1 J U)
    (dim : Module.finrank ℝ E < Module.finrank ℝ B)
    (x : E) (hx : x ∈ U) (hs : Function.Surjective (J x)) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧
      ∃ f : E × (LinearMap.ker (J x).toLinearMap) → A,
      (∀ u, u.1 ∈ V → ContDiffAt ℝ 1 f u) ∧
      (∀ y ∈ V, ∀ a, J y a = 0 → ∃ k, f (y,k) = a) ∧
      Module.finrank ℝ (E × (LinearMap.ker (J x).toLinearMap)) < Module.finrank ℝ A := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let K := LinearMap.ker (J x).toLinearMap
  have full : LinearMap.range (J x).toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hs
  obtain ⟨s,h⟩ := (J x).toLinearMap.exists_rightInverse_of_surjective full
  let S := s.toContinuousLinearMap
  have right (b : B) : J x (S b) = b := DFunLike.congr_fun h b
  let T (y : E) := ContinuousLinearMap.id ℝ A + S.comp (J y - J x)
  have sm (y) (hy : y ∈ U) : ContDiffAt ℝ 1 T y :=
    contDiffAt_const.add (contDiffAt_const.clm_comp
      ((hj.contDiffAt (ho.mem_nhds hy)).sub contDiffAt_const))
  have hi : (T x).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ A,?_⟩
    ext v
    simp [T]
  have op : IsOpen {t : A →L[ℝ] A | t.IsInvertible} := ContinuousLinearEquiv.isOpen
  have he : ∀ᶠ y in 𝓝 x, (T y).IsInvertible :=
    (sm x hx).continuousAt.eventually (op.mem_nhds hi)
  let V := U ∩ interior {y | (T y).IsInvertible}
  have inv {y} (hy : y ∈ V) : (T y).IsInvertible := (interior_subset (s := {y | (T y).IsInvertible}) hy.2)
  refine ⟨V,ho.inter isOpen_interior,⟨hx,mem_interior_iff_mem_nhds.mpr he⟩,
    fun u : E × K => (T u.1).inverse (K.subtypeL u.2),?_,?_,?_⟩
  · intro u hu
    have hT : ContDiffAt ℝ 1 (fun v : E × K => T v.1) u :=
      (sm u.1 hu.1).comp u contDiffAt_fst
    exact ((inv hu).contDiffAt_map_inverse.comp u hT).clm_apply
      (K.subtypeL.contDiff.contDiffAt.comp u contDiffAt_snd)
  · intro y hy a ha
    have hk : T y a ∈ K := by
      change J x (a + S (J y a - J x a)) = 0
      rw [map_add,right,ha,zero_sub,add_neg_cancel]
    exact ⟨⟨T y a,hk⟩,(inv hy).inverse_apply_eq.mpr rfl⟩
  · have e := (J x).toLinearMap.finrank_range_add_finrank_ker
    rw [full,finrank_top] at e
    rw [Module.finrank_prod]
    exact (Nat.add_lt_add_right dim _).trans_eq e


end OMA.HodgeLelong
