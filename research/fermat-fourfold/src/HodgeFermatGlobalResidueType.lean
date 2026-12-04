import HodgeFermatGlobalResidueLifts

/-! # The official tangent-space bidegree law for the global component -/
namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture OMA.HolomorphicSurface
noncomputable section
set_option maxRecDepth 4096

def columnFactor (j : Fin 6) (z : V) : ℂ := star (z j) / ∑ k, z k * star (z k)

theorem column_projector (z : V) (j : Fin 6) : column j (projPt z) = columnFactor j z • z := by
  funext k
  change z k * star (z j) / _ = (star (z j) / _) * z k
  ring

theorem columnFactor_differentiable (z : V) (hz : z ≠ 0) (j : Fin 6) :
    DifferentiableAt ℝ (columnFactor j) z := by
  unfold columnFactor
  simp only [div_eq_mul_inv]
  exact ((differentiableAt_apply j z).star).mul
    ((DifferentiableAt.fun_sum (fun k _ => by fun_prop)).inv (projPt_den_ne_zero hz))

theorem column_projector_derivative (z v : V) (hz : z ≠ 0) (j : Fin 6) :
    column j (fderiv ℝ (@projPt 5) z v) =
      columnFactor j z • v + fderiv ℝ (columnFactor j) z v • z := by
  have hl := (column j).hasFDerivAt.comp z (differentiableAt_projPt hz).hasFDerivAt
  have hr := ((columnFactor_differentiable z hz j).hasFDerivAt.smul (hasFDerivAt_id z))
  have he : ((column j) ∘ @projPt 5) = fun x => columnFactor j x • x := funext fun x => column_projector x j
  rw [he] at hl
  exact congrArg (fun L : V →L[ℝ] V => L v) (hl.fderiv.symm.trans hr.fderiv)

def totalWeight (z : V) : ℝ := ∑ j, Complex.normSq (columnFactor j z)^4

theorem denominator_projector (z : V) (hz : z ≠ 0) :
    denominator (projPt z) = totalWeight z * mass z ^ 2 := by
  have tr : (∑ i, projPt z (i,i)) = 1 := by
    simp only [projPt,← Finset.sum_div,div_self (projPt_den_ne_zero hz)]
  simp only [denominator,tr,sub_self,map_zero,add_zero,column_projector,mass_smul,mul_pow,
    ← pow_mul, totalWeight,Finset.sum_mul]

theorem form_projector (z : V) (hz : z ≠ 0) (v : Fin 4 → V) :
    form (projPt z) (fun j => fderiv ℝ (@projPt 5) z (v j)) = homogeneous z v := by
  have he (j : Fin 6) :
      (numerator (column j (projPt z))).compContinuousLinearMap (column j)
        (fun k => fderiv ℝ (@projPt 5) z (v k)) =
        (Complex.normSq (columnFactor j z) : ℂ)^4 * numerator z v := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,column_projector]
    change numerator _ (fun k => column j (fderiv ℝ (@projPt 5) z (v k))) = _
    simp only [column_projector_derivative _ _ hz,numerator_lift]
  have hd := denominator_pos (projPt z)
  rw [denominator_projector _ hz] at hd
  have ht : totalWeight z ≠ 0 := left_ne_zero_of_mul hd.ne'
  have htc : (totalWeight z : ℂ) ≠ 0 := by exact_mod_cast ht
  have hm : (mass z : ℂ) ≠ 0 := by exact_mod_cast mt (mass_eq_zero_iff z).mp hz
  simp only [form,homogeneous,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    ContinuousAlternatingMap.sum_apply,he,← Finset.sum_mul,denominator_projector _ hz,
    Complex.ofReal_mul,Complex.ofReal_pow]
  have ht' : (∑ j, (Complex.normSq (columnFactor j z) : ℂ)^4) = (totalWeight z : ℂ) := by
    unfold totalWeight
    push_cast
    rfl
  rw [ht']
  field_simp

/-- Pullback by an arbitrary differentiable homogeneous parametrization. -/
theorem form_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → V}
    {u : E} (hu : g u ≠ 0) (hg : DifferentiableAt ℝ g u) (v : Fin 4 → E) :
    form (projPt (g u)) (fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)) =
      homogeneous (g u) (fun i => fderiv ℝ g u (v i)) := by
  rw [show (fun t => projPt (g t)) = (@projPt 5) ∘ g from rfl,
    fderiv_comp u (differentiableAt_projPt hu) hg]
  exact form_projector _ hu _

/-- The rotation identity in the official type test holds on every holomorphic
lift, and even for arbitrary complex scalars. -/
theorem form_type {d : ℕ} {X : Set (HSpace 5)} {U : Set (HChartSpace d)}
    {g : HChartSpace d → V} (hg : HolLiftInto X U g) {u : HChartSpace d} (hu : u ∈ U)
    (a : ℂ) (v : Fin 4 → HChartSpace d) :
    let D := fderiv ℝ (fun t => projPt (g t)) u
    form (projPt (g u)) (fun j => D (a • v j)) =
      (a^3 * (star a)^1) * form (projPt (g u)) (fun j => D (v j)) := by
  have hc := (hg.2.1 u hu).differentiableAt (hg.1.mem_nhds hu)
  dsimp only
  rw [form_pullback (hg.2.2 u hu).1 (hc.restrictScalars ℝ),
    form_pullback (hg.2.2 u hu).1 (hc.restrictScalars ℝ),
    (hc.hasFDerivAt.restrictScalars ℝ).fderiv,pow_one]
  change homogeneous (g u) (fun j => fderiv ℂ g u (a • v j)) = _
  simp only [map_smul,homogeneous_type]
  rfl

end
end OMA.FermatFourfold.Pham.GlobalResidue
