import HodgeFermatDolbeaultForms

/-! The top smooth Dolbeault differential in the Fermat graph atlas, and
the quotient of its closed top forms by the range of this differential. -/
namespace OMA.FermatFourfold.Pham.FermatDolbeault
open ResidueCharts Martinelli KoppelmanOff Set Filter
open scoped Topology ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev standard : Fin 4 → V := (1 : Matrix (Fin 4) (Fin 4) ℂ)

private theorem dbar_germ {F G : V → TargetThree} {y : V} (h : F =ᶠ[𝓝 y] G) (v : Fin 4 → V) :
    dbarThree F y v = dbarThree G y v := by
  simp only [dbarThree,extDeriv,h.fderiv_eq (𝕜 := ℝ)]

private theorem dbar_regular {F : V → TargetThree} {y : V} (h : ContDiffAt ℝ ∞ F y) (v : Fin 4 → V) :
    ContDiffAt ℝ ∞ (fun z => dbarThree F z v) y := by
  let alt := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ (n := 3)
  have hD := alt.contDiff.contDiffAt.comp y (h.fderiv_right (m := ∞) (by simp))
  have he (w : Fin 4 → V) : ContDiffAt ℝ ∞ (fun z => extDeriv F z w) y :=
    (ContinuousAlternatingMap.apply ℝ V ℂ w).contDiff.contDiffAt.comp y hD
  exact ((he v).add (he _)).div_const 2

private def topCoeff (u : threeForms) (A : ProjectiveChart) (y : V) : ℂ :=
  dbarThree (u.val A) y standard

private theorem dbar_factor (u : threeForms) (A : ProjectiveChart) {y : V}
    (hy : y ∈ A.target) (v : Fin 4 → V) :
    dbarThree (u.val A) y v = topCoeff u A y * ProjectiveChart.antiTopFrame v := by
  let flux := fluxTriple (ContinuousLinearEquiv.refl ℂ V)
  have hdiff (i : Fin 4) : DifferentiableAt ℝ (fun z => u.val A z (flux i)) y :=
    ((ContinuousAlternatingMap.apply ℝ V ℂ (flux i)).differentiableAt.comp y
      (((u.property.1 A).contDiffAt (A.hol.1.mem_nhds hy)).differentiableAt (by simp)))
  have hf (w) := dbar_flux_expansion A (asThree u) hy hdiff w
  have he := hf standard
  rw [ProjectiveChart.antiTopFrame_standard,mul_one] at he
  exact (hf v).trans (congrArg (· * ProjectiveChart.antiTopFrame v) he.symm)

private theorem coeff_overlap (u : threeForms) (A B : ProjectiveChart) {y : V}
    (hy : y ∈ (A.transition B).source) :
    topCoeff u A y = topCoeff u B (A.transition B y) * A.antiMultiplier B y := by
  have hB : A.transition B y ∈ B.target := ((A.transition B).map_source hy).1
  have hEq : u.val A =ᶠ[𝓝 y] A.pullThree B (u.val B) := by
    filter_upwards [(A.transition B).open_source.mem_nhds hy] with z hz using (u.property.2.1 A B z hz).symm
  change dbarThree _ y standard = _
  rw [dbar_germ hEq,A.dbar_pullThree B hy
    (((u.property.1 B).contDiffAt (B.hol.1.mem_nhds hB)).differentiableAt (by simp)),
    dbar_factor u B hB,A.topFrame_transition B hy,ProjectiveChart.antiTopFrame_standard,mul_one]

private theorem dbar_add {F G : V → TargetThree} {y : V}
    (hf : DifferentiableAt ℝ F y) (hg : DifferentiableAt ℝ G y) (v : Fin 4 → V) :
    dbarThree (fun z => F z + G z) y v = dbarThree F y v + dbarThree G y v := by
  have h : extDeriv (fun z => F z + G z) y = extDeriv F y + extDeriv G y := by
    change (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ) (fderiv ℝ (fun z => F z + G z) y) = _
    rw [fderiv_fun_add hf hg,map_add]
    rfl
  simp only [dbarThree,h,ContinuousAlternatingMap.add_apply]
  ring

/-- Chartwise exterior differentiation and projection to type (0,4),
as a complex-linear map on actual compatible smooth sections. -/
def dbar : threeForms →ₗ[ℂ] topForms where
  toFun u := by
    classical
    refine ⟨fun A => A.target.indicator (topCoeff u A),?_,?_,?_⟩
    · intro A
      apply ContDiffOn.congr (f := topCoeff u A) _ (fun _ h => indicator_of_mem h _)
      exact fun y hy => (dbar_regular ((u.property.1 A).contDiffAt (A.hol.1.mem_nhds hy)) standard).contDiffWithinAt
    · intro A B y hy
      have hA : y ∈ A.target := hy.1
      have hB : A.transition B y ∈ B.target := ((A.transition B).map_source hy).1
      simpa only [indicator_of_mem hA,indicator_of_mem hB] using coeff_overlap u A B hy
    · exact fun A _ hy => indicator_of_notMem hy _
  map_add' u w := by
    ext A y
    by_cases hy : y ∈ A.target
    · simp only [Submodule.coe_add,Pi.add_apply,indicator_of_mem hy,topCoeff]
      exact dbar_add (((u.property.1 A).contDiffAt (A.hol.1.mem_nhds hy)).differentiableAt (by simp))
          (((w.property.1 A).contDiffAt (A.hol.1.mem_nhds hy)).differentiableAt (by simp)) standard
    · simp [hy]
  map_smul' c u := by
    ext A y
    by_cases hy : y ∈ A.target
    · simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,indicator_of_mem hy,topCoeff,
        smul_eq_mul,RingHom.id_apply]
      exact dbar_const_smul c
          (((u.property.1 A).contDiffAt (A.hol.1.mem_nhds hy)).differentiableAt (by simp)) standard
    · simp [hy]

theorem dbar_apply (u : threeForms) (A : ProjectiveChart) {y : V} (hy : y ∈ A.target) (v : Fin 4 → V) :
    (dbar u).val A y * ProjectiveChart.antiTopFrame v = dbarThree (u.val A) y v := by
  change (A.target.indicator (topCoeff u A) y) * _ = _
  rw [indicator_of_mem hy,dbar_factor u A hy v]

/-- The (0,5) fiber in a graph chart. -/
def antiFiveFiber : Submodule ℂ (V [⋀^Fin 5]→L[ℝ] ℂ) where
  carrier := {T | ∀ (v : Fin 5 → V) (i : Fin 5) (c : ℂ),
     T (Function.update v i (c • v i)) = star c * T v}
  zero_mem' := by simp
  add_mem' := by intro u w hu hw v i c; simp [hu v i c,hw v i c,mul_add]
  smul_mem' := by intro d u hu v i c; simp [hu v i c,mul_left_comm]

instance : Subsingleton antiFiveFiber := ⟨fun u w => Subtype.ext ((antiFive_zero u u.property).trans
  (antiFive_zero w w.property).symm)⟩

/-- Every family of (0,5) fibers is the zero family; consequently it is a
smooth global section. The outgoing differential is uniquely determined. -/
abbrev fiveForms := (A : ProjectiveChart) → A.target → antiFiveFiber

def dbarTop : topForms →ₗ[ℂ] fiveForms := 0

theorem dbarTop_unique (d : topForms →ₗ[ℂ] fiveForms) : d = dbarTop := Subsingleton.elim _ _

theorem topForms_closed : LinearMap.ker dbarTop = ⊤ := LinearMap.ker_zero

/-- The degree-(0,4) smooth Dolbeault cohomology of the projective Fermat
cubic. Its cycle space is all of `topForms` by `topForms_closed`. -/
abbrev H04 := topForms ⧸ LinearMap.range dbar

theorem class_eq_zero_iff (f : topForms) :
    (Submodule.Quotient.mk f : H04) = 0 ↔ ∃ u : threeForms, dbar u = f :=
  Submodule.Quotient.mk_eq_zero _

/-- Two smooth top forms give the same cohomology class exactly when their
difference is the actual Dolbeault differential of a smooth three-form. -/
theorem class_eq_iff (f g : topForms) :
    (Submodule.Quotient.mk f : H04) = Submodule.Quotient.mk g ↔
      ∃ u : threeForms, dbar u = f - g := by
  rw [← class_eq_zero_iff]
  change (LinearMap.range dbar).mkQ f = (LinearMap.range dbar).mkQ g ↔
    (LinearMap.range dbar).mkQ (f - g) = 0
  rw [map_sub,sub_eq_zero]

/-- A smooth Koppelman primitive represents a genuine preimage for the
smooth differential, including the normalization of sections off chart domains. -/
theorem dbar_surjective_of_smooth
    (hK : ∀ (f : ProjectiveTopForm), (∀ A : ProjectiveChart, ContDiffOn ℝ ∞ (f.coeff A) A.target) →
      ∀ B : ProjectiveChart, ContDiffOn ℝ ∞ ((projectiveTopHomotopy f).chart B) B.target) :
    Function.Surjective dbar := by
  intro f
  let T := projectiveTopHomotopy (asTop f)
  have hs := hK (asTop f) f.property.1
  let u := ofThree T hs
  refine ⟨u,?_⟩
  ext A y
  by_cases hy : y ∈ A.target
  · have huv : u.val A =ᶠ[𝓝 y] T.chart A := by
      filter_upwards [A.hol.1.mem_nhds hy] with z hz using ofThree_eqOn T hs A hz
    have h := (dbar_apply u A hy standard).trans ((dbar_germ huv standard).trans
      (projective_top_homotopy (asTop f) A hy standard))
    simpa only [ProjectiveChart.antiTopFrame_standard,mul_one,asTop] using h
  · exact ((dbar u).property.2.2 A y hy).trans (f.property.2.2 A y hy).symm

theorem h04_subsingleton_of_surjective (h : Function.Surjective dbar) : Subsingleton H04 := by
  have hz (x : H04) : x = 0 := Submodule.Quotient.induction_on (LinearMap.range dbar) x fun f =>
    (class_eq_zero_iff f).mpr (h f)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end
end OMA.FermatFourfold.Pham.FermatDolbeault
