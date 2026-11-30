import HodgeSegreFourfold

namespace OMA.HodgeFourCycles

open OMA.S_wp_hodge_conjecture

variable {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
variable {X : Set E} {Y : Set F} {Z : Set G}

def imageSimplexOn {k : ℕ} (f : C(X, Y)) (s : Simplex k E) (hs : ∀ t, s t ∈ X) :
    Simplex k F :=
  ⟨fun t => (f ⟨s t, hs t⟩).val,
    continuous_subtype_val.comp (f.continuous.comp (s.continuous.subtype_mk _))⟩

theorem moveChain_single_on {k : ℕ} (f : C(X,Y)) (s : Simplex k E)
    (hs : ∀ t, s t ∈ X) (q : ℚ) :
    moveChain f k (Finsupp.single s q) = Finsupp.single (imageSimplexOn f s hs) q := by
  classical
  simp [moveChain, hs, Finsupp.smul_single]
  rfl

theorem moveChain_comp {k : ℕ} (g : C(Y,Z)) (f : C(X,Y)) (c : Chain k E) (hc : ChainIn X c) :
    moveChain g k (moveChain f k c) = moveChain (g.comp f) k c := by
  classical
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  rw [← he]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hX := hc s (Finsupp.mem_support_iff.mp hs)
  rw [moveChain_single_on f s hX, moveChain_single_on (g.comp f) s hX]
  exact moveChain_single_on g _ (fun t => (f ⟨s t, hX t⟩).property) _

theorem moveFourHomology_comp (g : C(Y,Z)) (f : C(X,Y)) (c : FourHomology X) :
    moveFourHomology g (moveFourHomology f c) = moveFourHomology (g.comp f) c := by
  obtain ⟨a, rfl⟩ := (fourBoundaries X).mkQ_surjective c
  apply congrArg (fourCycleClass _)
  exact Subtype.ext (moveChain_comp g f a.val a.property.1)

theorem moveFourHomology_id (c : FourHomology X) :
    moveFourHomology (ContinuousMap.id X) c = c := by
  classical
  obtain ⟨a, rfl⟩ := (fourBoundaries X).mkQ_surjective c
  apply congrArg (fourCycleClass _)
  apply Subtype.ext
  change moveChain (ContinuousMap.id X) 4 a.val = a.val
  have he : (∑ s ∈ a.val.support, Finsupp.single s (a.val s)) = a.val := Finsupp.sum_single _
  rw [← he, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  exact moveChain_single_on _ s (a.property.1 s (Finsupp.mem_support_iff.mp hs)) _

theorem moveFourHomology_inclusion {A : Set E} (h : A ⊆ X) (c : FourHomology A) :
    moveFourHomology (⟨Set.inclusion h, continuous_inclusion h⟩ : C(A,X)) c =
      includeFourHomology h c := by
  classical
  obtain ⟨a, rfl⟩ := (fourBoundaries A).mkQ_surjective c
  apply congrArg (fourCycleClass _)
  apply Subtype.ext
  change moveChain _ 4 a.val = a.val
  have he : (∑ s ∈ a.val.support, Finsupp.single s (a.val s)) = a.val := Finsupp.sum_single _
  rw [← he, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  exact moveChain_single_on _ s (a.property.1 s (Finsupp.mem_support_iff.mp hs)) _

private theorem moveChain_const_single {k : ℕ} (y : Y) (c : Chain k E) (hc : ChainIn X c) :
    ∃ q : ℚ, moveChain (ContinuousMap.const X y) k c =
      Finsupp.single (ContinuousMap.const _ y.val) q := by
  classical
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  refine ⟨∑ s ∈ c.support, c s, ?_⟩
  conv_lhs => rw [← he, map_sum]
  change _ = Finsupp.lsingle (R := ℚ) (ContinuousMap.const _ y.val) (∑ s ∈ c.support, c s)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  exact moveChain_single_on _ s (hc s (Finsupp.mem_support_iff.mp hs)) _

private theorem boundary_constant_four (y : F) (q : ℚ) :
    boundary 3 (Finsupp.single (ContinuousMap.const _ y) q) =
      Finsupp.single (ContinuousMap.const _ y) q := by
  rw [boundary_single]
  change (∑ i : Fin 5, Finsupp.single (ContinuousMap.const _ y : Simplex 3 F)
    (q * (-1 : ℚ) ^ i.val)) = _
  simp [Fin.sum_univ_succ, ← Finsupp.single_add]
  congr 1
  ring

/-- Every four-cycle pushed along a constant map is already zero as a chain. -/
theorem moveFourHomology_const (y : Y) (c : FourHomology X) :
    moveFourHomology (ContinuousMap.const X y) c = 0 := by
  classical
  obtain ⟨a,rfl⟩ := (fourBoundaries X).mkQ_surjective c
  obtain ⟨q,hq⟩ := moveChain_const_single y a.val a.property.1
  have hz := (moveChain_boundary (k := 3) (ContinuousMap.const X y) a.val a.property.1).symm
  rw [hq, boundary_constant_four, (show boundary 3 a.val = 0 from a.property.2), map_zero] at hz
  have hq0 : q = 0 := by
    simpa using DFunLike.congr_fun hz (ContinuousMap.const (BarySimplex 3) y.val)
  rw [hq0, Finsupp.single_zero] at hq
  suffices h : moveFourCycles (ContinuousMap.const X y) a = 0 by
    change fourCycleClass Y _ = 0
    rw [h, map_zero]
  exact Subtype.ext hq

end OMA.HodgeFourCycles

namespace OMA.SegreGeometry
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

private def anchorVector : Fin 3 → ℂ := ![0,0,1]

private theorem anchor_ne_zero : anchorVector ≠ 0 := by
  intro h
  exact one_ne_zero (show (1 : ℂ) = 0 from congrFun h 2)

/-- The coordinate point used to define the two actual fibers. -/
noncomputable def fiberAnchor : projectorPlane :=
  ⟨projPt anchorVector, anchorVector, anchor_ne_zero, rfl⟩

private theorem anchor_mem : fiberAnchor.val ∈ planeCoordinates {2} := by
  refine ⟨anchorVector, anchor_ne_zero, rfl, ?_⟩
  intro i hi
  fin_cases i <;> simp_all [anchorVector]

private theorem plane_full (x : projectorPlane) : x.val ∈ planeCoordinates Finset.univ := by
  obtain ⟨u,hu,he⟩ := x.property
  exact ⟨u,hu,he,by simp⟩

noncomputable def rowInsertion : C(projectorPlane, segreFourfold) :=
  ⟨fun x => segreHomeomorph (fiberAnchor,x),
    segreHomeomorph.continuous.comp (continuous_const.prodMk continuous_id)⟩

noncomputable def columnInsertion : C(projectorPlane, segreFourfold) :=
  ⟨fun x => segreHomeomorph (x,fiberAnchor),
    segreHomeomorph.continuous.comp (continuous_id.prodMk continuous_const)⟩

noncomputable def rowProjection : C(segreFourfold, projectorPlane) :=
  ⟨fun x => (segreHomeomorph.symm x).2, continuous_snd.comp segreHomeomorph.symm.continuous⟩

noncomputable def columnProjection : C(segreFourfold, projectorPlane) :=
  ⟨fun x => (segreHomeomorph.symm x).1, continuous_fst.comp segreHomeomorph.symm.continuous⟩

noncomputable def rowParam : C(projectorPlane, rowFiber) :=
  ⟨fun x => ⟨(rowInsertion x).val,
      ((segreHomeomorph_surface_carriers (fiberAnchor,x)).1).mpr ⟨anchor_mem,plane_full x⟩⟩,
    (continuous_subtype_val.comp rowInsertion.continuous).subtype_mk _⟩

noncomputable def columnParam : C(projectorPlane, columnFiber) :=
  ⟨fun x => ⟨(columnInsertion x).val,
      ((segreHomeomorph_surface_carriers (x,fiberAnchor)).2.2).mpr ⟨plane_full x,anchor_mem⟩⟩,
    (continuous_subtype_val.comp columnInsertion.continuous).subtype_mk _⟩

theorem row_class_has_carrier (a : FourHomology projectorPlane) :
    includeFourHomology (segreCarrier_subset _) (moveFourHomology rowParam a) =
      moveFourHomology rowInsertion a := by
  let h : rowFiber ⊆ segreFourfold := segreCarrier_subset _
  exact (moveFourHomology_inclusion h (moveFourHomology rowParam a)).symm.trans
    (moveFourHomology_comp _ rowParam a)

theorem column_class_has_carrier (a : FourHomology projectorPlane) :
    includeFourHomology (segreCarrier_subset _) (moveFourHomology columnParam a) =
      moveFourHomology columnInsertion a := by
  let h : columnFiber ⊆ segreFourfold := segreCarrier_subset _
  exact (moveFourHomology_inclusion h (moveFourHomology columnParam a)).symm.trans
    (moveFourHomology_comp _ columnParam a)

private theorem projections_on_sections :
    rowProjection.comp rowInsertion = ContinuousMap.id _ ∧
    rowProjection.comp columnInsertion = ContinuousMap.const _ fiberAnchor ∧
    columnProjection.comp rowInsertion = ContinuousMap.const _ fiberAnchor ∧
    columnProjection.comp columnInsertion = ContinuousMap.id _ := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply ContinuousMap.ext <;> intro x
  · exact congrArg Prod.snd (segreHomeomorph.symm_apply_apply (fiberAnchor,x))
  · exact congrArg Prod.snd (segreHomeomorph.symm_apply_apply (x,fiberAnchor))
  · exact congrArg Prod.fst (segreHomeomorph.symm_apply_apply (fiberAnchor,x))
  · exact congrArg Prod.fst (segreHomeomorph.symm_apply_apply (x,fiberAnchor))

noncomputable def fiberProjections : FourHomology segreFourfold →ₗ[ℚ]
    FourHomology projectorPlane × FourHomology projectorPlane :=
  (moveFourHomology rowProjection).prod (moveFourHomology columnProjection)

noncomputable def fiberSections : (FourHomology projectorPlane × FourHomology projectorPlane) →ₗ[ℚ]
    FourHomology segreFourfold :=
  (moveFourHomology rowInsertion).comp (LinearMap.fst ℚ _ _) +
    (moveFourHomology columnInsertion).comp (LinearMap.snd ℚ _ _)

theorem fiberProjections_row (a : FourHomology projectorPlane) :
    fiberProjections (moveFourHomology rowInsertion a) = (a,0) := by
  apply Prod.ext
  · change moveFourHomology rowProjection (moveFourHomology rowInsertion a) = a
    rw [moveFourHomology_comp, projections_on_sections.1, moveFourHomology_id]
  · change moveFourHomology columnProjection (moveFourHomology rowInsertion a) = 0
    rw [moveFourHomology_comp, projections_on_sections.2.2.1, moveFourHomology_const]

theorem fiberProjections_column (a : FourHomology projectorPlane) :
    fiberProjections (moveFourHomology columnInsertion a) = (0,a) := by
  apply Prod.ext
  · change moveFourHomology rowProjection (moveFourHomology columnInsertion a) = 0
    rw [moveFourHomology_comp, projections_on_sections.2.1, moveFourHomology_const]
  · change moveFourHomology columnProjection (moveFourHomology columnInsertion a) = a
    rw [moveFourHomology_comp, projections_on_sections.2.2.2, moveFourHomology_id]

theorem fiberProjections_sections (x : FourHomology projectorPlane × FourHomology projectorPlane) :
    fiberProjections (fiberSections x) = x := by
  change fiberProjections (moveFourHomology rowInsertion x.1 + moveFourHomology columnInsertion x.2) = x
  rw [map_add, fiberProjections_row, fiberProjections_column]
  exact Prod.ext (add_zero _) (zero_add _)

noncomputable def mixedFourComponent :
    FourHomology segreFourfold →ₗ[ℚ] LinearMap.ker fiberProjections :=
  (LinearMap.id - fiberSections.comp fiberProjections).codRestrict _ (by
    intro c
    change fiberProjections (c - fiberSections (fiberProjections c)) = 0
    rw [map_sub, fiberProjections_sections, sub_self])

/-- On the official chains the two fiber summands split off, without a Künneth
isomorphism or any assumption about the dimensions of the three factors. -/
noncomputable def segreFiberSplitting : FourHomology segreFourfold ≃ₗ[ℚ]
    (FourHomology projectorPlane × FourHomology projectorPlane) × LinearMap.ker fiberProjections :=
  { fiberProjections.prod mixedFourComponent with
    invFun := fun w => fiberSections w.1 + w.2.val
    left_inv := by
      intro c
      change fiberSections (fiberProjections c) + (c - fiberSections (fiberProjections c)) = c
      abel
    right_inv := by
      rintro ⟨x,c⟩
      have hx : fiberProjections (fiberSections x + c.val) = x := by
        rw [map_add, fiberProjections_sections, (show fiberProjections c.val = 0 from c.property), add_zero]
      apply Prod.ext hx
      apply Subtype.ext
      change fiberSections x + c.val - fiberSections (fiberProjections (fiberSections x + c.val)) = c.val
      rw [hx]
      abel }

theorem mixedFourComponent_section (x : FourHomology projectorPlane × FourHomology projectorPlane) :
    mixedFourComponent (fiberSections x) = 0 := by
  apply Subtype.ext
  change fiberSections x - fiberSections (fiberProjections (fiberSections x)) = 0
  rw [fiberProjections_sections, sub_self]

theorem mixedFourComponent_on_kernel (z : LinearMap.ker fiberProjections) :
    mixedFourComponent z.val = z := by
  apply Subtype.ext
  change z.val - fiberSections (fiberProjections z.val) = z.val
  rw [(show fiberProjections z.val = 0 from z.property), map_zero, sub_zero]

/-- After the single-factor top homology is generated by A, the entire remaining
spanning problem for the actual Segre homology is the cyclicity of the joint
kernel with the specified mixed component of B. -/
theorem segre_span_iff_mixed_cyclic
    (a : FourHomology projectorPlane) (b : FourHomology middleQuadric)
    (hplane : ∀ x : FourHomology projectorPlane, ∃ t : ℚ, x = t • a) :
    Submodule.span ℚ (Set.range ![moveFourHomology rowInsertion a,
      includeFourHomology (segreCarrier_subset _) b, moveFourHomology columnInsertion a]) = ⊤ ↔
    ∀ z : LinearMap.ker fiberProjections, ∃ t : ℚ,
      z = t • mixedFourComponent (includeFourHomology (segreCarrier_subset _) b) := by
  let m := includeFourHomology (segreCarrier_subset _) b
  let R := moveFourHomology rowInsertion
  let C := moveFourHomology columnInsertion
  let T := Submodule.span ℚ (Set.range ![R a,m,C a])
  change T = ⊤ ↔ ∀ z, ∃ t : ℚ, z = t • mixedFourComponent m
  have hr (x : FourHomology projectorPlane) : mixedFourComponent (R x) = 0 := by
    have h : fiberSections (x,0) = R x := by
      change R x + C 0 = R x
      rw [map_zero, add_zero]
    rw [← h, mixedFourComponent_section]
  have hc (x : FourHomology projectorPlane) : mixedFourComponent (C x) = 0 := by
    have h : fiberSections (0,x) = C x := by
      change R 0 + C x = C x
      rw [map_zero, zero_add]
    rw [← h, mixedFourComponent_section]
  constructor
  · intro hT z
    let M := Submodule.span ℚ {mixedFourComponent m}
    have hm : mixedFourComponent m ∈ M := Submodule.subset_span (Set.mem_singleton _)
    have hle : T ≤ M.comap mixedFourComponent := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · change mixedFourComponent (R a) ∈ M
        rw [hr]; exact M.zero_mem
      · exact hm
      · change mixedFourComponent (C a) ∈ M
        rw [hc]; exact M.zero_mem
    have hz : z.val ∈ T := hT ▸ trivial
    have hzm : mixedFourComponent z.val ∈ M := hle hz
    rw [mixedFourComponent_on_kernel] at hzm
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hzm
    exact ⟨t,ht.symm⟩
  · intro hm
    apply top_unique
    rintro x _
    have hrow : R a ∈ T := Submodule.subset_span ⟨(0 : Fin 3),rfl⟩
    have hmid : m ∈ T := Submodule.subset_span ⟨(1 : Fin 3),rfl⟩
    have hcol : C a ∈ T := Submodule.subset_span ⟨(2 : Fin 3),rfl⟩
    have hsec (p : FourHomology projectorPlane × FourHomology projectorPlane) : fiberSections p ∈ T := by
      obtain ⟨u,hu⟩ := hplane p.1
      obtain ⟨v,hv⟩ := hplane p.2
      change R p.1 + C p.2 ∈ T
      rw [hu,hv,map_smul,map_smul]
      exact T.add_mem (T.smul_mem u hrow) (T.smul_mem v hcol)
    obtain ⟨t,ht⟩ := hm (mixedFourComponent x)
    have hd : mixedFourComponent (x - t • m) = 0 := by rw [map_sub,map_smul,ht,sub_self]
    have h := congrArg Subtype.val hd
    change x - t • m - fiberSections (fiberProjections (x - t • m)) = 0 at h
    have he := sub_eq_zero.mp h
    have hx : x = fiberSections (fiberProjections (x - t • m)) + t • m := by rw [← he]; abel
    rw [hx]
    exact T.add_mem (hsec _) (T.smul_mem t hmid)

end OMA.SegreGeometry
