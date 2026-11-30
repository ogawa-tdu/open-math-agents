import HodgeQuadraticCycle
import Mathlib.LinearAlgebra.TensorProduct.Tower

namespace OMA.HodgeLineBundle

open OMA.S_wp_hodge_conjecture OMA.SegreGeometry OMA.SegreQuadratic
open scoped TensorProduct

abbrev Vec := Fin 3 → ℂ

/-- The tautological fiber is the column space of the official rank-one projector. -/
noncomputable def fiber (x : HSpace 2) : Submodule ℂ Vec :=
  Submodule.span ℂ (Set.range (fun j : Fin 3 => fun i : Fin 3 => x (i,j)))

private noncomputable def den (u : Vec) : ℂ := ∑ j, u j * star (u j)

private theorem den_ne {u : Vec} (hu : u ≠ 0) : den u ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by by_contra! h; exact hu (funext h)
  have hp : 0 < ∑ j, Complex.normSq (u j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i,Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  simpa only [den,Complex.star_def,Complex.mul_conj,← Complex.ofReal_sum,
    ne_eq,Complex.ofReal_eq_zero] using hp.ne'

theorem fiber_projPt {u : Vec} (hu : u ≠ 0) :
    fiber (projPt u) = Submodule.span ℂ {u} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨star (u j) / den u, funext fun i => ?_⟩
    change _ * u i = u i * star (u j) / den u
    ring
  · apply Submodule.span_le.mpr
    intro u' hu'
    rw [show u' = u from hu']
    obtain ⟨j,hj⟩ : ∃ j, u j ≠ 0 := by by_contra! h; exact hu (funext h)
    have h : (fun i => projPt u (i,j)) ∈ fiber (projPt u) := Submodule.subset_span ⟨j,rfl⟩
    have eqv : (den u / star (u j)) • (fun i => projPt u (i,j)) = u := by
      funext i
      change den u / star (u j) * (u i * star (u j) / den u) = u i
      have hj' : star (u j) ≠ 0 := by simpa using hj
      field_simp [den_ne hu, hj']
    have hmem := (fiber (projPt u)).smul_mem (den u / star (u j)) h
    rw [eqv] at hmem
    exact hmem

def chart (i : Fin 3) : Set (HSpace 2) := {x | x (i,i) ≠ 0}

theorem chart_open (i : Fin 3) : IsOpen (chart i) :=
  isOpen_ne_fun (continuous_apply _) continuous_const

theorem chart_projPt {u : Vec} (hu : u ≠ 0) (i : Fin 3) :
    projPt u ∈ chart i ↔ u i ≠ 0 := by
  change u i * star (u i) / den u ≠ 0 ↔ _
  simp [den_ne hu]

theorem charts_cover {x : HSpace 2} (hx : x ∈ projectorPlane) : ∃ i, x ∈ chart i := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ 0 := by by_contra! h; exact hu (funext h)
  exact ⟨j,(chart_projPt hu j).mpr hj⟩

noncomputable def frame (x : HSpace 2) (i : Fin 3) : Vec := fun j => x (j,i) / x (i,i)

theorem frame_continuousOn (i : Fin 3) : ContinuousOn (fun x => frame x i) (chart i) := by
  apply continuousOn_pi.mpr
  intro j
  exact (continuous_apply _).continuousOn.div (continuous_apply _).continuousOn (fun x hx => hx)

theorem frame_projPt {u : Vec} (hu : u ≠ 0) {i : Fin 3} (hi : u i ≠ 0) :
    frame (projPt u) i = (u i)⁻¹ • u := by
  funext j
  change (u j * star (u i) / den u) / (u i * star (u i) / den u) = (u i)⁻¹ * u j
  field_simp [den_ne hu,hi,(by simpa using hi : star (u i) ≠ 0)]

theorem frame_self {x : HSpace 2} {i : Fin 3} (hi : x ∈ chart i) : frame x i i = 1 :=
  div_self hi

theorem frame_mem {x : HSpace 2} (hx : x ∈ projectorPlane) {i : Fin 3} (hi : x ∈ chart i) :
    frame x i ∈ fiber x := by
  obtain ⟨u,hu,rfl⟩ := hx
  rw [fiber_projPt hu, frame_projPt hu ((chart_projPt hu i).mp hi)]
  exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

theorem frame_expansion {x : HSpace 2} (hx : x ∈ projectorPlane) {i : Fin 3} (hi : x ∈ chart i)
    {v : Vec} (hv : v ∈ fiber x) : v i • frame x i = v := by
  obtain ⟨u,hu,rfl⟩ := hx
  rw [fiber_projPt hu,Submodule.mem_span_singleton] at hv
  obtain ⟨r,rfl⟩ := hv
  have h := (chart_projPt hu i).mp hi
  rw [frame_projPt hu h, smul_smul]
  simp [Pi.smul_apply,smul_eq_mul,h]

noncomputable def fiberCoord {x : HSpace 2} (hx : x ∈ projectorPlane) {i : Fin 3} (hi : x ∈ chart i) :
    fiber x ≃ₗ[ℂ] ℂ where
  toFun v := v.val i
  invFun t := ⟨t • frame x i, (fiber x).smul_mem _ (frame_mem hx hi)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := Subtype.ext (frame_expansion hx hi v.property)
  right_inv t := by simp [Pi.smul_apply,frame_self hi]

abbrev chartBase (i : Fin 3) := ↥(projectorPlane ∩ chart i)
abbrev chartTotal (i : Fin 3) := {p : chartBase i × Vec // p.2 ∈ fiber p.1.val}

/-- A genuine homeomorphism of the tautological total space over every coordinate chart. -/
noncomputable def chartTrivialization (i : Fin 3) : chartTotal i ≃ₜ chartBase i × ℂ where
  toFun p := (p.val.1, p.val.2 i)
  invFun q := ⟨(q.1, q.2 • frame q.1.val i), (fiber q.1.val).smul_mem _ (frame_mem q.1.property.1 q.1.property.2)⟩
  left_inv p := Subtype.ext (Prod.ext rfl (frame_expansion p.val.1.property.1 p.val.1.property.2 p.property))
  right_inv q := Prod.ext rfl (by simp [Pi.smul_apply,frame_self q.1.property.2])
  continuous_toFun := continuous_subtype_val.fst.prodMk ((continuous_apply _).comp continuous_subtype_val.snd)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk continuous_fst
    apply Continuous.smul continuous_snd
    exact ((frame_continuousOn i).comp_continuous (continuous_subtype_val.comp continuous_fst)
      (fun q => q.1.property.2))

/-- The coefficient sending the j-frame to the i-frame on an overlap. -/
noncomputable def transition (x : HSpace 2) (i j : Fin 3) : ℂ := frame x i j

theorem transition_change {x : HSpace 2} (hx : x ∈ projectorPlane) {i j : Fin 3}
    (hi : x ∈ chart i) (hj : x ∈ chart j) :
    transition x i j • frame x j = frame x i := frame_expansion hx hj (frame_mem hx hi)

theorem transition_chain {x : HSpace 2} (hx : x ∈ projectorPlane) {i j k : Fin 3}
    (hi : x ∈ chart i) (hj : x ∈ chart j) :
    transition x i j * transition x j k = transition x i k :=
  congrFun (transition_change hx hi hj) k

theorem transition_nonzero {x : HSpace 2} (hx : x ∈ projectorPlane) {i j : Fin 3}
    (hi : x ∈ chart i) (hj : x ∈ chart j) : transition x i j ≠ 0 := by
  intro h
  have he := transition_chain (k := i) hx hi hj
  rw [h,zero_mul] at he
  exact zero_ne_one (he.trans (frame_self hi))

theorem binaryProduct_smul (a b : ℂ) (u v : Vec) :
    binaryProduct (a • u) (b • v) = (a*b) • binaryProduct u v := by
  funext i
  fin_cases i <;> simp [binaryProduct, Pi.smul_apply, smul_eq_mul] <;> ring

theorem binaryProduct_continuous : Continuous (fun p : Vec × Vec => binaryProduct p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [binaryProduct] <;> fun_prop

theorem last_eq_zero {u : Vec} (h : projPt u ∈ planeCoordinates {0,1}) : u 2 = 0 := by
  obtain ⟨v,hv,e,hV⟩ := h
  obtain ⟨r,hr⟩ := OMA.HodgeFourCycles.scalar_multiple_of_projPt_eq hv e.symm
  rw [hr]
  simp [Pi.smul_apply,hV 2 (by decide)]

/-- Product of arbitrary lifts in the coordinate line, independent of choice of charts. -/
theorem product_lift {u v : Vec} (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : projPt u ∈ planeCoordinates {0,1}) (hy : projPt v ∈ planeCoordinates {0,1}) :
    binaryProduct u v ≠ 0 ∧ projPt (binaryProduct u v) = quadraticValue (projPt u) (projPt v) :=
  ⟨binaryProduct_ne_zero hu hv (last_eq_zero hx) (last_eq_zero hy),
    (quadraticValue_projectors hu hv).symm⟩

noncomputable def productFrame (x y : HSpace 2) (i j : Fin 3) :=
  binaryProduct (frame x i) (frame y j)

private theorem line_in_plane {x : HSpace 2} (hx : x ∈ planeCoordinates {0,1}) : x ∈ projectorPlane :=
  OMA.SegreProducts.planeCoordinates_subset _ hx

theorem productFrame_spans {x y : HSpace 2} (hx : x ∈ planeCoordinates {0,1})
    (hy : y ∈ planeCoordinates {0,1}) {i j : Fin 3} (hi : x ∈ chart i) (hj : y ∈ chart j) :
    fiber (quadraticValue x y) = Submodule.span ℂ {productFrame x y i j} := by
  obtain ⟨u,hu,rfl,hU⟩ := hx
  obtain ⟨v,hv,rfl,hV⟩ := hy
  have hi' := (chart_projPt hu i).mp hi
  have hj' := (chart_projPt hv j).mp hj
  have hp := binaryProduct_ne_zero hu hv (hU 2 (by decide)) (hV 2 (by decide))
  let c := (u i)⁻¹ * (v j)⁻¹
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero hi') (inv_ne_zero hj')
  rw [quadraticValue_projectors hu hv, productFrame, frame_projPt hu hi', frame_projPt hv hj',binaryProduct_smul]
  change fiber (projPt (binaryProduct u v)) = Submodule.span ℂ {c • binaryProduct u v}
  rw [← OMA.ProjectiveLineCycle.projector_scale_invariant (binaryProduct u v) hc]
  exact fiber_projPt (smul_ne_zero hc hp)

theorem productFrame_ne {x y : HSpace 2} (hx : x ∈ planeCoordinates {0,1})
    (hy : y ∈ planeCoordinates {0,1}) {i j : Fin 3} (hi : x ∈ chart i) (hj : y ∈ chart j) :
    productFrame x y i j ≠ 0 := by
  obtain ⟨u,hu,rfl,hU⟩ := hx
  obtain ⟨v,hv,rfl,hV⟩ := hy
  have hi' := (chart_projPt hu i).mp hi
  have hj' := (chart_projPt hv j).mp hj
  rw [productFrame, frame_projPt hu hi', frame_projPt hv hj', binaryProduct_smul]
  exact smul_ne_zero (mul_ne_zero (inv_ne_zero hi') (inv_ne_zero hj'))
    (binaryProduct_ne_zero hu hv (hU 2 (by decide)) (hV 2 (by decide)))

theorem productFrame_change {x y : HSpace 2} (hx : x ∈ planeCoordinates {0,1})
    (hy : y ∈ planeCoordinates {0,1}) {i j i' j' : Fin 3}
    (hi : x ∈ chart i) (hj : y ∈ chart j) (hi' : x ∈ chart i') (hj' : y ∈ chart j') :
    (transition x i i' * transition y j j') • productFrame x y i' j' = productFrame x y i j := by
  rw [productFrame, ← binaryProduct_smul,transition_change (line_in_plane hx) hi hi',
    transition_change (line_in_plane hy) hj hj']
  rfl

theorem productFrame_continuousOn (i j : Fin 3) :
    ContinuousOn (fun p : HSpace 2 × HSpace 2 => productFrame p.1 p.2 i j)
      (chart i ×ˢ chart j) :=
  binaryProduct_continuous.comp_continuousOn
    (((frame_continuousOn i).comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
     ((frame_continuousOn j).comp continuous_snd.continuousOn (fun _ h => h.2)))

private noncomputable def productGenerator {x y : HSpace 2} (hx : x ∈ planeCoordinates {0,1})
    (hy : y ∈ planeCoordinates {0,1}) {i j : Fin 3} (hi : x ∈ chart i) (hj : y ∈ chart j) :
    fiber (quadraticValue x y) :=
  ⟨productFrame x y i j, by
    rw [productFrame_spans hx hy hi hj]
    exact Submodule.subset_span (Set.mem_singleton _)⟩

private noncomputable def generatorEquiv {x y : HSpace 2} (hx : x ∈ planeCoordinates {0,1})
    (hy : y ∈ planeCoordinates {0,1}) {i j : Fin 3} (hi : x ∈ chart i) (hj : y ∈ chart j) :
    ℂ ≃ₗ[ℂ] fiber (quadraticValue x y) := by
  let w := productGenerator hx hy hi hj
  apply LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ _ w)
  constructor
  · intro r t h
    have hh : (r-t) • productFrame x y i j = 0 := by
      rw [sub_smul,sub_eq_zero]
      exact congrArg Subtype.val h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right (productFrame_ne hx hy hi hj))
  · intro v
    have hv := (productFrame_spans hx hy hi hj).le v.property
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨r,hr⟩ := hv
    exact ⟨r,Subtype.ext hr⟩

private noncomputable def fiberTensorIsoIn {x y : HSpace 2} (hx : x ∈ planeCoordinates {0,1})
    (hy : y ∈ planeCoordinates {0,1}) {i j : Fin 3} (hi : x ∈ chart i) (hj : y ∈ chart j) :
    (fiber x ⊗[ℂ] fiber y) ≃ₗ[ℂ] fiber (quadraticValue x y) :=
  ((TensorProduct.congr (fiberCoord (line_in_plane hx) hi) (fiberCoord (line_in_plane hy) hj)).trans
    (TensorProduct.lid ℂ ℂ)).trans (generatorEquiv hx hy hi hj)

private theorem fiberTensorIsoIn_tmul {x y : HSpace 2} (hx : x ∈ planeCoordinates {0,1})
    (hy : y ∈ planeCoordinates {0,1}) {i j : Fin 3} (hi : x ∈ chart i) (hj : y ∈ chart j)
    (v : fiber x) (w : fiber y) :
    (fiberTensorIsoIn hx hy hi hj (v ⊗ₜ[ℂ] w)).val = binaryProduct v.val w.val := by
  change (v.val i * w.val j) • binaryProduct (frame x i) (frame y j) = _
  rw [← binaryProduct_smul, frame_expansion (line_in_plane hx) hi v.property,
    frame_expansion (line_in_plane hy) hj w.property]

/-- On every individual fiber this is the canonical tensor-product isomorphism
for the pullback of the tautological bundle by binary quadratic multiplication.
Its action on decomposable tensors is multiplication of the two linear forms. -/
noncomputable def fiberTensorIso {x y : HSpace 2} (hx : x ∈ planeCoordinates {0,1})
    (hy : y ∈ planeCoordinates {0,1}) :
    (fiber x ⊗[ℂ] fiber y) ≃ₗ[ℂ] fiber (quadraticValue x y) :=
  fiberTensorIsoIn hx hy (Classical.choose_spec (charts_cover (line_in_plane hx)))
    (Classical.choose_spec (charts_cover (line_in_plane hy)))

theorem fiberTensorIso_tmul {x y : HSpace 2} (hx : x ∈ planeCoordinates {0,1})
    (hy : y ∈ planeCoordinates {0,1}) (v : fiber x) (w : fiber y) :
    (fiberTensorIso hx hy (v ⊗ₜ[ℂ] w)).val = binaryProduct v.val w.val :=
  fiberTensorIsoIn_tmul _ _ _ _ _ _

/-- The hyperplane bundle has the dual transition functions. On the product
chart they multiply with the identical order and inverse factors. -/
theorem dual_product_transition {x y : HSpace 2} (hx : x ∈ planeCoordinates {0,1})
    (hy : y ∈ planeCoordinates {0,1}) {i j i' j' : Fin 3}
    (hi : x ∈ chart i) (hj : y ∈ chart j) (hi' : x ∈ chart i') (hj' : y ∈ chart j')
    (v : Module.Dual ℂ (fiber (quadraticValue x y))) :
    v (productGenerator hx hy hi' hj') =
      ((transition x i i')⁻¹ * (transition y j j')⁻¹) *
        v (productGenerator hx hy hi hj) := by
  have he : (transition x i i' * transition y j j') • productGenerator hx hy hi' hj' =
      productGenerator hx hy hi hj := Subtype.ext (productFrame_change hx hy hi hj hi' hj')
  rw [← he,map_smul,smul_eq_mul]
  field_simp [transition_nonzero (line_in_plane hx) hi hi',transition_nonzero (line_in_plane hy) hj hj']

end OMA.HodgeLineBundle
