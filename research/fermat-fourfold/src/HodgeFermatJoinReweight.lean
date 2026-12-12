import HodgeFermatJoinPinch
import HodgeFermatPhamChart
import HodgeFermatBettiRealization

/-! # The smooth and barycentric parametrizations of the Fermat chambers

The squared homogeneous coordinates in the smooth Pham cycle give normalized
sixth powers in the barycentric model. Interpolating the weights, with the
phase labels fixed, gives one homotopy on the whole glued skeleton. -/

namespace OMA.FermatFourfold.AffineSkeleton

open scoped unitInterval
open OMA.S_wp_hodge_conjecture OMA.FermatFourfold.Pham OMA.ProjectorCells

noncomputable section

private def sixthSum (t : Weights 5) := ∑ i, t.val i ^ 6

private theorem sixthSum_pos (t : Weights 5) : 0 < sixthSum t := by
  simpa [sixthSum, Pham.mass, bary_affine] using mass_pos (affine t)

def sixthWeights : C(Weights 5, Weights 5) where
  toFun t := ⟨fun i => t.val i ^ 6 / sixthSum t,
    fun i => div_nonneg (pow_nonneg (t.property.1 i) _) (sixthSum_pos t).le, by
      rw [← Finset.sum_div]; exact div_self (sixthSum_pos t).ne'⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have ev (j : Fin 5) : Continuous (fun t : Weights 5 => t.val j) :=
      (continuous_apply j).comp continuous_subtype_val
    exact ((ev i).pow 6).div (continuous_finsetSum _ fun j _ => (ev j).pow 6)
      fun t => (sixthSum_pos t).ne'

private def interpolatedWeights (s : I) (t : Weights 5) : Weights 5 :=
  ⟨fun i => (1 - s.val) * t.val i + s.val * (sixthWeights t).val i,
    fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) (t.property.1 i))
      (mul_nonneg s.property.1 ((sixthWeights t).property.1 i)), by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, t.property.2,
        (sixthWeights t).property.2]; ring⟩

private theorem continuous_interpolatedWeights : Continuous (fun p : I × Weights 5 => interpolatedWeights p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have h : Continuous (fun p : I × Weights 5 => p.1.val) := continuous_subtype_val.comp continuous_fst
  have ev : Continuous (fun t : Weights 5 => t.val i) := (continuous_apply i).comp continuous_subtype_val
  exact ((continuous_const.sub h).mul (ev.comp continuous_snd)).add
    (h.mul (ev.comp (sixthWeights.continuous.comp continuous_snd)))

private def interpolate (s : I) (x : skeleton 5) : skeleton 5 :=
  let p := (glue_surjective 5 x).choose
  glue (p.1,interpolatedWeights s p.2)

@[simp] private theorem interpolate_glue (s : I) (a : Labels 5) (t : Weights 5) :
    interpolate s (glue (a,t)) = glue (a,interpolatedWeights s t) := by
  let p := (glue_surjective 5 (glue (a,t))).choose
  have h : glue (p.1,p.2) = glue (a,t) := (glue_surjective 5 (glue (a,t))).choose_spec
  obtain ⟨ht,ha⟩ := (glue_eq_iff _ _ _ _).mp h
  apply (glue_eq_iff _ _ _ _).mpr
  refine ⟨congrArg (interpolatedWeights s) ht, fun i hi => ha i ?_⟩
  intro hz
  change (interpolatedWeights s p.2).val i ≠ 0 at hi
  exact hi (by simp [interpolatedWeights, sixthWeights, hz])

private theorem continuous_interpolate : Continuous (fun p : I × skeleton 5 => interpolate p.1 p.2) := by
  let f := fun p : I × (Labels 5 × Weights 5) => (p.1, glue p.2)
  have hf : Continuous f := continuous_fst.prodMk ((glue_continuous 5).comp continuous_snd)
  have hs : Function.Surjective f := by
    rintro ⟨s,x⟩
    obtain ⟨p,rfl⟩ := glue_surjective 5 x
    exact ⟨(s,p),rfl⟩
  apply (hf.isClosedMap.isQuotientMap hf hs).continuous_iff.mpr
  have e : (fun p : I × skeleton 5 => interpolate p.1 p.2) ∘ f =
      fun p : I × (Labels 5 × Weights 5) => glue (p.2.1,interpolatedWeights p.1 p.2.2) :=
    funext fun p => interpolate_glue ..
  rw [e]
  exact (glue_continuous 5).comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_interpolatedWeights.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))

def smoothReweight : C(skeleton 5, skeleton 5) :=
  ⟨interpolate 1, continuous_interpolate.comp (continuous_const.prodMk continuous_id)⟩

@[simp] theorem smoothReweight_glue (a : Labels 5) (t : Weights 5) :
    smoothReweight (glue (a,t)) = glue (a,sixthWeights t) := by
  change interpolate 1 _ = _
  rw [interpolate_glue]
  congr 2
  ext i
  simp [interpolatedWeights]

def smoothReweightHomotopy : (ContinuousMap.id _).Homotopy smoothReweight where
  toFun p := interpolate p.1 p.2
  continuous_toFun := continuous_interpolate
  map_zero_left x := by
    obtain ⟨⟨a,t⟩,rfl⟩ := glue_surjective 5 x
    rw [interpolate_glue]
    change glue (a,_) = glue (a,t)
    congr 2
    ext i
    simp [interpolatedWeights]
  map_one_left _ := rfl

def skeletonToChart : C(skeleton 5, lastChart) :=
  (⟨lastChartEquiv.symm,lastChartEquiv.symm.continuous⟩ : C(Fibre 5,lastChart)).comp
    ⟨Subtype.val,continuous_subtype_val⟩

def chartProjection : C(lastChart, HSpace 5) := ⟨Subtype.val,continuous_subtype_val⟩

private theorem cubicRoot_sixthWeights (t : Weights 5) (i : Fin 5) :
    (sixthWeights t).val i ^ ((3 : ℝ)⁻¹) = t.val i ^ 2 / height (affine t) := by
  change (t.val i ^ 6 / sixthSum t) ^ ((3 : ℝ)⁻¹) = _
  rw [Real.div_rpow (pow_nonneg (t.property.1 i) _) (sixthSum_pos t).le,
    ← Real.rpow_natCast_mul (t.property.1 i)]
  norm_num [height, Pham.mass, sixthSum, bary_affine, one_div]

def smoothChartProjection : C(skeleton 5, HSpace 5) :=
  chartProjection.comp (skeletonToChart.comp smoothReweight)

/-- The same reweighting works on all 243 chambers simultaneously. -/
theorem smoothChartProjection_chamber (a : Labels 5) :
    smoothChartProjection.comp (skeletonChamber a) = Join.simplex a := by
  ext t : 1
  change (skeletonToChart (smoothReweight (glue (a,t)))).val = Join.simplex a t
  rw [smoothReweight_glue, Join.simplex_rep]
  let h := (height (affine t) : ℂ)
  have hh : h ≠ 0 := by
    change (height (affine t) : ℂ) ≠ 0
    exact_mod_cast (Real.rpow_pos_of_pos (mass_pos (affine t)) (1/3 : ℝ)).ne'
  let z : Fin 6 → ℂ := Fin.snoc (fun i : Fin 5 => cubicRoot ^ (a i).val * (t.val i : ℂ)^2) (-h)
  change projPt (Fin.snoc _ (-1)) = projPt z
  refine Eq.trans ?_ (projector_scale h⁻¹ (inv_ne_zero hh) z)
  apply congrArg projPt
  funext k
  induction k using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Pi.smul_apply, smul_eq_mul]
    simp only [z, Fin.snoc_last, mul_neg, inv_mul_cancel₀ hh]
  | cast i =>
    simp only [z, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
    change cubicRoot ^ (a i).val * (((sixthWeights t).val i ^ ((3 : ℝ)⁻¹) : ℝ) : ℂ) =
      h⁻¹ * (cubicRoot ^ (a i).val * (t.val i : ℂ)^2)
    rw [cubicRoot_sixthWeights]
    push_cast
    simp only [h, div_eq_mul_inv]
    ring

/-- The actual smooth Pham realization is the pushforward of the affine
simplicial realization on every signed linear combination. -/
theorem smoothChartProjection_push (x : Join.Label → ℚ) :
    OMA.SegreChains.pushAlong smoothChartProjection 4 (skeletonChain x) = Join.realize x := by
  change OMA.SegreChains.pushAlong _ _ (∑ a, Finsupp.single (skeletonChamber a) (x a)) =
    ∑ a, Finsupp.single (Join.simplex a) (x a)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [OMA.SegreChains.pushAlong_single]
  exact congrArg (fun f : Simplex 4 (HSpace 5) => Finsupp.single f (x a)) (smoothChartProjection_chamber a)

end
end OMA.FermatFourfold.AffineSkeleton
