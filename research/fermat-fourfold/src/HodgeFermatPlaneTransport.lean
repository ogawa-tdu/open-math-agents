import HodgeFermatTransverseIntersection

/-! The paired-coordinate planes form a single orbit under permutations and
diagonal cube roots on the Fermat cubic. The normalizing symmetry preserves
the projective orientation of every plane, hence transports the standard
intersection test on the official rational singular homology. -/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.ProjectorCells OMA.SegreQuadratic StandardPlane

noncomputable section

namespace PlaneTransport

private abbrev Param := Fin 3 → ℂ

private def weight (Q : PlaneData) : Fin 6 → ℂ := ![Q.phase 0,1,Q.phase 1,1,Q.phase 2,1]

private theorem weight_cube (Q : PlaneData) (i : Fin 6) : weight Q i ^ 3 = 1 := by
  fin_cases i <;> simp [weight,Q.cube_one]

private theorem weight_ne (Q : PlaneData) (i : Fin 6) : weight Q i ≠ 0 := by
  intro h
  simpa [h] using weight_cube Q i

private theorem weight_first (Q : PlaneData) (j : Fin 3) : weight Q (firstSlot j) = Q.phase j := by
  fin_cases j <;> rfl

private theorem weight_second (Q : PlaneData) (j : Fin 3) : weight Q (secondSlot j) = 1 := by
  fin_cases j <;> rfl

/-- Normalize the equations of `Q` by reading the slots in paired order and
multiplying the leading coordinate of each pair by its phase. -/
def normalizeVector (Q : PlaneData) : Vec →ₗ[ℂ] Vec :=
  LinearMap.pi fun i => weight Q i • LinearMap.proj (Q.order i)

private theorem norm_apply (Q : PlaneData) (w : Vec) (i : Fin 6) :
    normalizeVector Q w i = weight Q i * w (Q.order i) := rfl

private def undoVector (Q : PlaneData) (v : Vec) : Vec :=
  fun i => v (Q.order.symm i) / weight Q (Q.order.symm i)

private theorem undo_norm (Q : PlaneData) (w : Vec) : undoVector Q (normalizeVector Q w) = w := by
  ext i; simp [undoVector,norm_apply,weight_ne]

private theorem norm_undo (Q : PlaneData) (w : Vec) : normalizeVector Q (undoVector Q w) = w := by
  ext i
  simp only [undoVector,norm_apply,Equiv.symm_apply_apply]
  field_simp [weight_ne]

private theorem vec_inj (Q : PlaneData) : Function.Injective (normalizeVector Q) :=
  (show Function.LeftInverse (undoVector Q) (normalizeVector Q) from undo_norm Q).injective

private theorem cube_sum (Q : PlaneData) (w : Vec) : ∑ i, normalizeVector Q w i ^ 3 = ∑ i, w i ^ 3 := by
  simp only [norm_apply, mul_pow, weight_cube,one_mul]
  exact Equiv.sum_comp Q.order (fun i => w i ^ 3)

private def project {m n : ℕ} {S : Set (HSpace m)} (hS : S ⊆ points m)
    (L : (Fin (m+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → ℂ)) (hL : Function.Injective L) : C(S,points n) :=
  (PlaneLocalClass.induced (T := Unit) hS (fun _ v => L v)
    (L.toContinuousLinearMap.continuous.comp continuous_snd) (fun _ => L.map_smul)
    (fun _ _u hu _ h => hu (hL (h.trans L.map_zero.symm)))).comp
    ((ContinuousMap.const _ ()).prodMk (ContinuousMap.id _))

private theorem project_rep {m n : ℕ} {S : Set (HSpace m)} (hS : S ⊆ points m)
    (L : (Fin (m+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → ℂ)) (hL : Function.Injective L) (x : S)
    {u : Fin (m+1) → ℂ} (hu : u ≠ 0) (he : projPt u = x.val) :
    (project hS L hL x).val = projPt (L u) := by
  exact PlaneLocalClass.induced_rep hS (fun _ : Unit => fun v => L v)
    (L.toContinuousLinearMap.continuous.comp continuous_snd) (fun _ => L.map_smul)
    (fun _ _u hv _ h => hv (hL (h.trans L.map_zero.symm))) () x u hu he

/-- The actual self-map of the projector cubic inducing the transported functional. -/
def normalizeCubic (Q : PlaneData) : C(cubic,cubic) := by
  let f := project (n := 5) cubic_subset_projective (normalizeVector Q) (vec_inj Q)
  have hmem (x : cubic) : (f x).val ∈ cubic := by
    obtain ⟨u,hu,he,hc⟩ := x.property
    exact ⟨normalizeVector Q u,fun h => hu (vec_inj Q (h.trans (normalizeVector Q).map_zero.symm)),
      (project_rep cubic_subset_projective (normalizeVector Q) (vec_inj Q) x hu he).symm,(cube_sum Q u).trans hc⟩
  exact ⟨fun x => ⟨(f x).val, hmem x⟩,(continuous_subtype_val.comp f.continuous).subtype_mk hmem⟩

private theorem normalize_rep (Q : PlaneData) (x : cubic) {u : Vec} (hu : u ≠ 0) (he : projPt u = x.val) :
    (normalizeCubic Q x).val = projPt (normalizeVector Q u) :=
  project_rep cubic_subset_projective (normalizeVector Q) (vec_inj Q) x hu he

theorem normalize_injective (Q : PlaneData) : Function.Injective (normalizeCubic Q) := by
  intro x y h
  obtain ⟨u,hu,eu,_⟩ := x.property
  obtain ⟨v,hv,ev,_⟩ := y.property
  have hn : normalizeVector Q v ≠ 0 := fun e => hv (vec_inj Q (e.trans (normalizeVector Q).map_zero.symm))
  have eqn := ((normalize_rep Q x hu eu).symm.trans (congrArg Subtype.val h)).trans (normalize_rep Q y hv ev)
  obtain ⟨c,hc⟩ := scalar_multiple_of_projPt_eq hn eqn
  have huv : u = c • v := vec_inj Q (hc.trans ((normalizeVector Q).map_smul c v).symm)
  have hc' : c ≠ 0 := fun e => hu (by simpa [e] using huv)
  apply Subtype.ext
  rw [← eu,← ev,huv,projector_scale c hc']

theorem normalize_surjective (Q : PlaneData) : Function.Surjective (normalizeCubic Q) := by
  intro x
  obtain ⟨u,hu,he,hc⟩ := x.property
  let v := undoVector Q u
  have hn : normalizeVector Q v = u := norm_undo Q u
  have hv : v ≠ 0 := fun h => hu (hn.symm.trans (by rw [h,map_zero]))
  have hs : ∑ i, v i ^ 3 = 0 := (cube_sum Q v).symm.trans (by rw [hn,hc])
  let y : cubic := ⟨projPt v, v,hv,rfl,hs⟩
  exact ⟨y,Subtype.ext ((normalize_rep Q y hv rfl).trans ((congrArg projPt hn).trans he))⟩

/-- The normalizing monomial transformation and its projectivized inverse on the cubic. -/
def normalizeHomeomorph (Q : PlaneData) : cubic ≃ₜ cubic := by
  let e := Equiv.ofBijective (normalizeCubic Q) ⟨normalize_injective Q,normalize_surjective Q⟩
  let L := LinearEquiv.ofBijective (normalizeVector Q)
    ⟨vec_inj Q, fun u => ⟨undoVector Q u, norm_undo Q u⟩⟩
  let g := project (n := 5) cubic_subset_projective L.symm.toLinearMap L.symm.injective
  refine ⟨e,(normalizeCubic Q).continuous,?_⟩
  apply continuous_induced_rng.mpr
  have he : Subtype.val ∘ e.symm = Subtype.val ∘ g := by
    funext x
    let y := e.symm x
    obtain ⟨v,hv,ev,_⟩ := y.property
    have hn : normalizeVector Q v ≠ 0 := fun h => hv (vec_inj Q (h.trans (normalizeVector Q).map_zero.symm))
    have hxy : normalizeCubic Q y = x := e.apply_symm_apply x
    have hx := (normalize_rep Q y hv ev).symm.trans (congrArg Subtype.val hxy)
    change y.val = (g x).val
    rw [project_rep cubic_subset_projective L.symm.toLinearMap L.symm.injective x hn hx]
    exact ev.symm.trans (congrArg (projPt (n := 5)) (L.symm_apply_apply v).symm)
  change Continuous (Subtype.val ∘ e.symm)
  rw [he]
  exact continuous_subtype_val.comp g.continuous

theorem normalize_mem_standard (Q : PlaneData) (x : cubic) :
    (normalizeCubic Q x).val ∈ standard.carrier ↔ x.val ∈ Q.carrier := by
  obtain ⟨u,hu,he,_⟩ := x.property
  have hn : normalizeVector Q u ≠ 0 := fun h => hu (vec_inj Q (h.trans (normalizeVector Q).map_zero.symm))
  rw [normalize_rep Q x hu he, ← he,PlaneData.carrier,PlaneData.carrier,
    projPt_mem_projectivized_iff hn,projPt_mem_projectivized_iff hu,PlaneData.mem_range_iff,PlaneData.mem_range_iff]
  simp [standard,norm_apply,weight_first,weight_second]

private def reordered (Q P : PlaneData) : Equiv.Perm (Fin 6) := P.order.trans Q.order.symm

/-- Image of another paired plane under the normalization. -/
def imagePlane (Q P : PlaneData) : PlaneData where
  order := reordered Q P
  phase r := weight Q (reordered Q P (secondSlot r)) * P.phase r / weight Q (reordered Q P (firstSlot r))
  cube_one r := by rw [div_pow,mul_pow,weight_cube,weight_cube,P.cube_one]; norm_num

private def rescale (Q P : PlaneData) : Param →ₗ[ℂ] Param :=
  LinearMap.pi fun r => weight Q (reordered Q P (firstSlot r)) • LinearMap.proj r

private theorem rescale_apply (Q P : PlaneData) (u : Param) (r : Fin 3) :
    rescale Q P u r = weight Q (reordered Q P (firstSlot r)) * u r := rfl

private theorem rescale_bijective (Q P : PlaneData) : Function.Bijective (rescale Q P) := by
  constructor
  · intro a b h
    funext r
    exact mul_left_cancel₀ (weight_ne Q _) (congrFun h r)
  · intro b; refine ⟨fun r => b r / weight Q (reordered Q P (firstSlot r)), ?_⟩
    funext r
    rw [rescale_apply]
    field_simp [weight_ne]

private theorem leading (P : PlaneData) (u : Param) (j : Fin 3) :
    P.embedding u (P.order (firstSlot j)) = u j :=
  congrFun (P.retraction_embedding u) j

private theorem trailing (P : PlaneData) (u : Param) (j : Fin 3) :
    P.embedding u (P.order (secondSlot j)) = -P.phase j * u j := by
  have h := (P.mem_range_iff _).mp (show P.embedding u ∈ P.embedding.toLinearMap.range from ⟨u,rfl⟩) j
  rw [leading] at h
  linear_combination h

private theorem image_embedding (Q P : PlaneData) (u : Param) :
    normalizeVector Q (P.embedding u) = (imagePlane Q P).embedding (rescale Q P u) := by
  funext i
  obtain ⟨i,rfl⟩ := (reordered Q P).surjective i
  have hslots (s : Fin 6) : (∃ r, s = firstSlot r) ∨ (∃ r, s = secondSlot r) := by revert s; decide
  have order (s : Fin 6) : Q.order (reordered Q P s) = P.order s := Q.order.apply_symm_apply _
  rcases hslots i with ⟨r,rfl⟩ | ⟨r,rfl⟩
  · rw [norm_apply,order,leading]
    exact (leading (imagePlane Q P) (rescale Q P u) r).symm
  · rw [norm_apply,order,trailing]
    change _ = (imagePlane Q P).embedding _ ((imagePlane Q P).order (secondSlot r))
    rw [trailing]
    rw [rescale_apply]
    change _ = -(weight Q (reordered Q P (secondSlot r)) * P.phase r /
      weight Q (reordered Q P (firstSlot r))) * _
    field_simp [weight_ne]

theorem normalize_mem_image (Q P : PlaneData) (x : cubic) :
    (normalizeCubic Q x).val ∈ (imagePlane Q P).carrier ↔ x.val ∈ P.carrier := by
  obtain ⟨w,hw,he,_⟩ := x.property
  have hn : normalizeVector Q w ≠ 0 := fun h => hw (vec_inj Q (h.trans (normalizeVector Q).map_zero.symm))
  rw [normalize_rep Q x hw he, ← he,PlaneData.carrier,PlaneData.carrier,
    projPt_mem_projectivized_iff hn,projPt_mem_projectivized_iff hw]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨u,rfl⟩ := (rescale_bijective Q P).surjective v
    exact ⟨u,vec_inj Q ((image_embedding Q P u).trans hv)⟩
  · rintro ⟨u,rfl⟩
    exact ⟨rescale Q P u,(image_embedding Q P u).symm⟩

private def paramCubic (P : PlaneData) : C(projectorPlane,cubic) :=
  (ContinuousMap.inclusion P.carrier_subset_cubic).comp ⟨P.projectiveHomeomorph,P.projectiveHomeomorph.continuous⟩

private theorem param_rep (P : PlaneData) {u : Param} (hu : u ≠ 0) :
    (paramCubic P ⟨projPt u,u,hu,rfl⟩).val = projPt (P.embedding u) := P.projectiveHomeomorph_rep u hu

private theorem param_class (P : PlaneData) :
    moveFourHomology (paramCubic P) (fourCycleClass _ namedPlaneCycle) = P.cubicClass := by
  unfold paramCubic
  rw [← moveFourHomology_comp]
  exact moveFourHomology_inclusion P.carrier_subset_cubic _

set_option maxHeartbeats 1200000 in
/-- Reparametrization of the source projective plane acts by +1 on its normalized class. -/
theorem normalize_cubicClass (Q P : PlaneData) :
    moveFourHomology (normalizeCubic Q) P.cubicClass = (imagePlane Q P).cubicClass := by
  let D := rescale Q P
  have hD : Function.Injective D := (rescale_bijective Q P).injective
  let f : C(projectorPlane,projectorPlane) := project (m := 2) (n := 2) Set.Subset.rfl D hD
  have frep (u : Param) (hu : u ≠ 0) : (f ⟨projPt u,u,hu,rfl⟩).val = projPt (D u) :=
    project_rep _ _ _ _ hu rfl
  have he : (normalizeCubic Q).comp (paramCubic P) = (paramCubic (imagePlane Q P)).comp f := by
    ext x : 1
    obtain ⟨_,u,hu,rfl⟩ := x
    have hne : P.embedding u ≠ 0 := fun h => hu (P.embedding_injective (h.trans P.embedding.map_zero.symm))
    have hd : D u ≠ 0 := fun h => hu (hD (h.trans D.map_zero.symm))
    have hf : f ⟨projPt u,u,hu,rfl⟩ = ⟨projPt (D u),D u,hd,rfl⟩ := Subtype.ext (frep u hu)
    apply Subtype.ext
    change (normalizeCubic Q (paramCubic P ⟨projPt u,u,hu,rfl⟩)).val =
      (paramCubic (imagePlane Q P) (f ⟨projPt u,u,hu,rfl⟩)).val
    rw [normalize_rep _ _ hne (param_rep P hu).symm,hf,param_rep _ hd,image_embedding]
  rw [← param_class P,← param_class (imagePlane Q P), moveFourHomology_comp,he,← moveFourHomology_comp,
    projective_linear_H4 f D hD frep,LinearMap.id_apply]

end PlaneTransport

namespace PlaneData
open PlaneTransport

/-- Intersection with an arbitrary paired-coordinate test plane on the official fourth homology. -/
def intersectionFunctional (Q : PlaneData) : FourHomology cubic →ₗ[ℚ] ℚ :=
  StandardPlane.intersection.comp (moveFourHomology (normalizeCubic Q))

theorem intersectionFunctional_disjoint (Q P : PlaneData) (h : Disjoint P.carrier Q.carrier) :
    Q.intersectionFunctional P.cubicClass = 0 := by
  change StandardPlane.intersection (moveFourHomology _ _) = _
  rw [normalize_cubicClass]
  apply StandardPlane.intersection_disjoint_plane
  apply Set.disjoint_left.mpr
  intro y hy hs
  let yc : cubic := ⟨y,(imagePlane Q P).carrier_subset_cubic hy⟩
  obtain ⟨x,hx⟩ := normalize_surjective Q yc
  have he : (normalizeCubic Q x).val = y := congrArg Subtype.val hx
  exact Set.disjoint_left.mp h ((normalize_mem_image Q P x).mp (he.symm ▸ hy))
    ((normalize_mem_standard Q x).mp (he.symm ▸ hs))

theorem intersectionFunctional_singleton (Q P : PlaneData) {p : HSpace 5} (h : P.carrier ∩ Q.carrier = {p}) :
    Q.intersectionFunctional P.cubicClass = 1 := by
  have hp : p ∈ P.carrier ∩ Q.carrier := h.symm ▸ Set.mem_singleton _
  let pc : cubic := ⟨p,P.carrier_subset_cubic hp.1⟩
  change StandardPlane.intersection (moveFourHomology _ _) = _
  rw [normalize_cubicClass]
  apply StandardPlane.intersection_singleton _ (p := (normalizeCubic Q pc).val)
  ext y
  constructor
  · rintro ⟨hy,hs⟩
    let yc : cubic := ⟨y,(imagePlane Q P).carrier_subset_cubic hy⟩
    obtain ⟨x,hx⟩ := normalize_surjective Q yc
    have he : (normalizeCubic Q x).val = y := congrArg Subtype.val hx
    have hp' := (normalize_mem_image Q P x).mp (he.symm ▸ hy)
    have hq := (normalize_mem_standard Q x).mp (he.symm ▸ hs)
    have hm : x.val ∈ ({p} : Set _) := h ▸ (show x.val ∈ P.carrier ∩ Q.carrier from ⟨hp',hq⟩)
    have ex : x = pc := Subtype.ext hm
    exact he.symm.trans (congrArg (fun u : cubic => (normalizeCubic Q u).val) ex)
  · rintro rfl
    exact ⟨(normalize_mem_image Q P pc).mpr hp.1,(normalize_mem_standard Q pc).mpr hp.2⟩

end PlaneData
end
end OMA.FermatFourfold
