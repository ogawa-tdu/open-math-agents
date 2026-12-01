import HodgeFermatEigenperiod
import HodgeFermatYangYuIndependence

/-! # Cubic-character periods of off-diagonal tests -/

namespace OMA.FermatFourfold.Eigenperiod

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.HolomorphicSurface

noncomputable section

private theorem rotate_lift {d : ℕ} {U : Set (HChartSpace d)} {g : HChartSpace d → Fin 6 → ℂ}
    (h : HolLiftInto cubic U g) : HolLiftInto cubic U (rotateVector ∘ g) := by
  refine ⟨h.1, ?_, ?_⟩
  · let D : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) := LinearMap.pi fun i =>
        (if i = 0 then cubicRoot else 1) • LinearMap.proj i
    exact D.toContinuousLinearMap.differentiable.differentiableOn.comp h.2.1 (Set.mapsTo_univ _ _)
  · intro u hu
    refine ⟨?_, ?_⟩
    · intro hz
      apply (h.2.2 u hu).1
      funext i
      have hi := congrFun hz i
      change (if i = 0 then cubicRoot else 1) * g u i = 0 at hi
      have hn : (if i = 0 then cubicRoot else 1) ≠ 0 := by
        split <;> simp [primitive_cubicRoot.ne_zero (by decide)]
      exact (mul_eq_zero.mp hi).resolve_left hn
    · change projPt (rotateVector (g u)) ∈ cubic
      rw [rotate_projPt]
      exact rotate_preserves_cubic (h.2.2 u hu).2

/-- The smoothness, tangent closedness and fixed bidegree in the official test. -/
def ClosedOfType (a b : ℕ) (ω : AmbientForm (HSpace 5) 4) : Prop :=
  (∀ r : ℕ, ContDiff ℝ r ω) ∧
  ∀ U g, HolLiftInto (d := 4) cubic U g → ∀ u ∈ U,
    let f := fun t => projPt (g t)
    let D := fderiv ℝ f u
    (∀ v : Fin 5 → HChartSpace 4, extDeriv ω (f u) (fun i => D (v i)) = 0) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin 4 → HChartSpace 4,
      ω (f u) (fun i => D (z • v i)) = (z ^ a * star z ^ b) * ω (f u) (fun i => D (v i))

/-- Pullback by the Fermat rotation preserves the same bidegree. -/
theorem rotate_closedOfType {a b : ℕ} {ω : AmbientForm (HSpace 5) 4} (hω : ClosedOfType a b ω) :
    ClosedOfType a b (linearPullback rotateAmbient ω) := by
  obtain ⟨hsm, ht⟩ := hω
  let B := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 4) (F := ℂ) rotateAmbient
  refine ⟨fun r => B.contDiff.comp ((hsm r).comp rotateAmbient.contDiff), ?_⟩
  intro U g hg u hu
  let f := fun t => projPt (g t)
  have hd := differentiableAt_lift hg hu
  have hf : (fun t => projPt ((rotateVector ∘ g) t)) = rotateAmbient ∘ f :=
    funext fun t => rotate_projPt (g t)
  have df : fderiv ℝ (rotateAmbient ∘ f) u = rotateAmbient.comp (fderiv ℝ f u) :=
    (rotateAmbient.hasFDerivAt.comp u hd.hasFDerivAt).fderiv
  have ht' := ht U _ (rotate_lift hg) u hu
  dsimp only at ht' ⊢
  rw [hf, df] at ht'
  rw [show projPt ((rotateVector ∘ g) u) = rotateAmbient (f u) from rotate_projPt _] at ht'
  constructor
  · intro v
    have hdiff := ((hsm 1).differentiable (by simp)) (rotateAmbient (f u))
    have he := extDeriv_pullback (r := 2) (f := rotateAmbient) hdiff rotateAmbient.contDiff.contDiffAt (by simp)
    simp only [ContinuousLinearMap.fderiv] at he
    change extDeriv (linearPullback rotateAmbient ω) (f u) _ = _
    rw [show extDeriv (linearPullback rotateAmbient ω) (f u) = _ from he]
    exact ht'.1 v
  · exact ht'.2

theorem rotate_offDiagonal {ω : AmbientForm (HSpace 5) 4} (hω : OffDiagonalTest cubic 4 2 ω) :
    OffDiagonalTest cubic 4 2 (linearPullback rotateAmbient ω) := by
  obtain ⟨hsm, a, b, hab, hne, ht⟩ := hω
  obtain ⟨hs, htype⟩ := rotate_closedOfType (a := a) (b := b) (ω := ω) ⟨hsm,ht⟩
  exact ⟨hs, a, b, hab, hne, htype⟩

/-- On a smooth cycle the character component is the discrete Fourier coefficient
of three explicit integrals. -/
theorem project_descend_orbit {ω : AmbientForm (HSpace 5) 4}
    (h : VanishesOnSmoothBoundaries cubic ω) (c : fourCycles cubic) (hc : IsSmoothChain c.val) :
    project (descend h) (fourCycleClass cubic c) =
      (period ω c.val + cubicRoot ^ 2 * period (linearPullback rotateAmbient ω) c.val +
       cubicRoot * period (linearPullback rotateAmbient (linearPullback rotateAmbient ω)) c.val) / 3 := by
  let d := moveFourCycles rotateCubic c
  have hd : IsSmoothChain d.val := isSmoothChain_move_rotate c.val hc c.property.1
  have he : IsSmoothChain (moveFourCycles rotateCubic d).val := isSmoothChain_move_rotate d.val hd d.property.1
  rw [project_apply, descend_smooth h c hc]
  change (_ + _ * descend h (fourCycleClass cubic d) +
    _ * descend h (fourCycleClass cubic (moveFourCycles rotateCubic d))) / 3 = _
  rw [descend_smooth h d hd, descend_smooth h _ he]
  change (_ + _ * period ω (moveChain rotateCubic 4 c.val) +
    _ * period ω (moveChain rotateCubic 4 d.val)) / 3 = _
  rw [period_rotate ω c.val hc c.property.1, period_rotate ω d.val hd d.property.1,
    show period (linearPullback rotateAmbient ω) d.val = _ from
      period_rotate (linearPullback rotateAmbient ω) c.val hc c.property.1]

/-- The projected functional annihilates every official diagonal class even when
the seed form has no prescribed eigencharacter. -/
theorem diagonal_le_project_ker {ω : AmbientForm (HSpace 5) 4} (hω : OffDiagonalTest cubic 4 2 ω)
    (h : VanishesOnSmoothBoundaries cubic ω) :
    diagonalFourClasses cubic ≤ LinearMap.ker (project (descend h)) := by
  rintro _ ⟨c, hdiag, rfl⟩
  obtain ⟨_, hs, _, hv⟩ := mem_fourfoldHodgeCycles.mp hdiag
  change ∀ η, OffDiagonalTest cubic 4 2 η → period η c.val = 0 at hv
  change project (descend h) (fourCycleClass cubic c) = 0
  rw [project_descend_orbit h c hs, hv ω hω, hv _ (rotate_offDiagonal hω),
    hv _ (rotate_offDiagonal (rotate_offDiagonal hω))]
  ring

/-- A single nonzero character coefficient on smooth homology suffices for
the diagonal upper bound once the fourth Betti number has been computed. -/
theorem diagonal_eq_span_of_orbit [FiniteDimensional ℚ (FourHomology cubic)]
    (hdim : Module.finrank ℚ (FourHomology cubic) = 23) {ω : AmbientForm (HSpace 5) 4}
    (hω : OffDiagonalTest cubic 4 2 ω) (h : VanishesOnSmoothBoundaries cubic ω)
    (c : fourCycles cubic) (hc : IsSmoothChain c.val)
    (nonzero : period ω c.val + cubicRoot ^ 2 * period (linearPullback rotateAmbient ω) c.val +
      cubicRoot * period (linearPullback rotateAmbient (linearPullback rotateAmbient ω)) c.val ≠ 0) :
    diagonalFourClasses cubic = Submodule.span ℚ (Set.range yangYuClass) := by
  let L := project (descend h)
  have hn : L (fourCycleClass cubic c) ≠ 0 := by
    rw [show L (fourCycleClass cubic c) = _ from project_descend_orbit h c hc]
    exact div_ne_zero nonzero (by norm_num)
  have hr := FermatPeriod.two_le_finrank_range_of_pair L cubicRoot cubicRoot_character _ _ hn
    (project_eigen (descend h) (fourCycleClass cubic c))
  have hle := diagonal_le_project_ker hω h
  have he := FermatPeriod.ker_eq_span_planes_of_two_le hdim L hr yangYuClass yangYu_linearIndependent
    (fun i => hle (yangYuPlane i).cubicClass_diagonal)
  exact le_antisymm (he ▸ hle) yangYu_plane_span_diagonal

end
end OMA.FermatFourfold.Eigenperiod
