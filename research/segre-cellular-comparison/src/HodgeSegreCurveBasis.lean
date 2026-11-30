import HodgeSegreAllDegrees

namespace OMA.SegreAssembly
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.SegreProducts OMA.SegreChains OMA.SegreTransport OMA.ProjectiveLineCycle
open OMA.Chern OMA.ProjectorCells
open OMA.SegreAllDegrees

/-- In the two rulings the fixed factor is the coordinate point [0:0:1]
and the moving factor lies on the coordinate line with final coordinate zero. -/
def rulingUnion : Set (HSpace 8) := segreCarrier {6,7} ∪ segreCarrier {2,5}

theorem rulingUnion_subset : rulingUnion ⊆ segreFourfold :=
  Set.union_subset (segreCarrier_subset _) (segreCarrier_subset _)

theorem rulingUnion_smallSupport : SmallSupport 8 1 rulingUnion := by
  let forms : Fin 2 → Fin 9 → ℂ :=
    ![![0,0,1,0,0,0,1,0,0], ![0,0,0,0,0,1,0,1,0]]
  refine ⟨projAlg_union (segreCarrier_projAlg _) (segreCarrier_projAlg _), forms, ?_⟩
  intro z hz h
  by_contra! hall
  have h0 := hall (0 : Fin 2)
  have h1 := hall (1 : Fin 2)
  simp [forms, Fin.sum_univ_succ] at h0 h1
  apply hz
  have coord {A : Finset (Fin 9)} (hA : projPt z ∈ segreCarrier A) :
      ∀ i ∉ A, z i = 0 := by
    obtain ⟨w,hw,e,_,hwA⟩ := hA
    obtain ⟨c, rfl⟩ := scalar_multiple_of_projPt_eq hw e.symm
    intro i hi
    simp [Pi.smul_apply, hwA i hi]
  rcases h with h | h
  · have zero := coord h
    have hz2 := zero 2 (by decide)
    have hz5 := zero 5 (by decide)
    have hz6 : z 6 = 0 := by simpa [hz2] using h0
    have hz7 : z 7 = 0 := by simpa [hz5] using h1
    funext i
    fin_cases i <;> first | exact hz6 | exact hz7 | exact zero _ (by decide)
  · have zero := coord h
    have hz6 := zero 6 (by decide)
    have hz7 := zero 7 (by decide)
    have hz2 : z 2 = 0 := by simpa [hz6] using h0
    have hz5 : z 5 = 0 := by simpa [hz7] using h1
    funext i
    fin_cases i <;> first | exact hz2 | exact hz5 | exact zero _ (by decide)

private theorem tensor_ruling_supported (i : C(HSpace 2,HSpace 2 × HSpace 2))
    (hi : Set.MapsTo i (planeCoordinates {0,1}) (projectorPlane ×ˢ projectorPlane))
    (hr : ∀ x ∈ planeCoordinates {0,1}, projectorTensor (i x).1 (i x).2 ∈ rulingUnion)
    (l : twoCycles (planeCoordinates {0,1})) :
    ChainIn rulingUnion (moveChain productToSegre 2 (pushAlong i 2 l.val)) := by
  classical
  change _ ∈ chainsIn rulingUnion 2
  have he : (∑ s ∈ l.val.support, Finsupp.single s (l.val s)) = l.val := Finsupp.sum_single _
  rw [← he, map_sum, map_sum]
  apply (chainsIn rulingUnion 2).sum_mem
  intro s hs
  have hline := l.property.1 s (Finsupp.mem_support_iff.mp hs)
  rw [pushAlong_single, moveChain_single_on productToSegre (i.comp s) (fun t => hi (hline t))]
  intro u hu t
  by_cases e : imageSimplexOn productToSegre (i.comp s) (fun t => hi (hline t)) = u
  · subst u
    exact hr (s t) (hline t)
  · simp [e] at hu

private theorem left_curve_supported :
    ChainIn rulingUnion (moveTwoCycles productToSegre (leftRulingCycle explicitLineCycle)).val := by
  apply tensor_ruling_supported (atLeft coordinatePoint)
  · intro x hx
    exact ⟨planeCoordinates_subset _ coordinatePoint_mem,planeCoordinates_subset _ hx⟩
  · intro x hx
    apply Or.inl
    exact (tensor_mem_rectangle_iff (planeCoordinates_subset _ coordinatePoint_mem)
      (planeCoordinates_subset _ hx) {6,7} {2} {0,1} (by decide)).mpr ⟨coordinatePoint_mem,hx⟩

private theorem right_curve_supported :
    ChainIn rulingUnion (moveTwoCycles productToSegre (rightRulingCycle explicitLineCycle)).val := by
  apply tensor_ruling_supported (atRight coordinatePoint)
  · intro x hx
    exact ⟨planeCoordinates_subset _ hx,planeCoordinates_subset _ coordinatePoint_mem⟩
  · intro x hx
    apply Or.inr
    exact (tensor_mem_rectangle_iff (planeCoordinates_subset _ hx)
      (planeCoordinates_subset _ coordinatePoint_mem) {2,5} {0,1} {2} (by decide)).mpr
        ⟨hx,coordinatePoint_mem⟩

noncomputable def rulingFamily : Fin 2 → TwoHomology segreFourfold :=
  ![leftCurve explicitLineCycle, rightCurve explicitLineCycle]

theorem named_ruling_independent : LinearIndependent ℚ rulingFamily :=
  ruling_independent hyperplaneCochain_closed explicitLineCycle (chern_value_line planeFrameSystem)

theorem two_rulings_span_all : Submodule.span ℚ (Set.range rulingFamily) = ⊤ := by
  let e : (productCellIndices 2 →₀ ℚ) ≃ₗ[ℚ] TwoHomology segreFourfold := supportedSegreCellBasis 2
  let := Module.Finite.of_surjective e.toLinearMap e.surjective
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card named_ruling_independent, Fintype.card_fin]
  exact (supportedSegreBettiTable 2).symm

noncomputable def rulingBasis : Module.Basis (Fin 2) ℚ (TwoHomology segreFourfold) :=
  Module.Basis.mk named_ruling_independent (by rw [two_rulings_span_all])

theorem rulingBasis_apply (i : Fin 2) : rulingBasis i = rulingFamily i :=
  Module.Basis.mk_apply _ _ _

/-- Lift the two ruling classes to the row and column surface classes. -/
noncomputable def hyperplaneCapSection : TwoHomology segreFourfold →ₗ[ℚ] FourHomology segreFourfold :=
  rulingBasis.constr ℚ ![surfaceFamily 0, surfaceFamily 2]

theorem hyperplaneCap_comp_section : hyperplaneCap.comp hyperplaneCapSection = LinearMap.id := by
  apply rulingBasis.ext
  intro i
  change hyperplaneCap (rulingBasis.constr ℚ _ (rulingBasis i)) = rulingBasis i
  rw [Module.Basis.constr_basis,rulingBasis_apply]
  fin_cases i
  · exact hyperplane_surface_caps.1
  · exact hyperplane_surface_caps.2.2

theorem hyperplaneCap_surjective : Function.Surjective hyperplaneCap := by
  intro x
  exact ⟨hyperplaneCapSection x, DFunLike.congr_fun hyperplaneCap_comp_section x⟩

theorem segre_two_cycle_support (v : twoCycles segreFourfold) :
    SmallSupport 8 1 rulingUnion ∧ rulingUnion ⊆ segreFourfold ∧
      ∃ c : Chain 2 (HSpace 8), ChainIn rulingUnion c ∧ IsCycle c ∧
        ∃ b : Chain 3 (HSpace 8), ChainIn segreFourfold b ∧ boundary 2 b = v.val - c := by
  have hv : twoCycleClass _ v ∈ Submodule.span ℚ (Set.range rulingFamily) :=
    two_rulings_span_all ▸ Submodule.mem_top
  obtain ⟨coeff,hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hv
  let p := moveTwoCycles productToSegre (leftRulingCycle explicitLineCycle)
  let q := moveTwoCycles productToSegre (rightRulingCycle explicitLineCycle)
  let a : twoCycles segreFourfold := coeff 0 • p + coeff 1 • q
  have ha : twoCycleClass _ v = twoCycleClass _ a := by
    change twoCycleClass _ v = twoCycleClass _ (coeff 0 • p + coeff 1 • q)
    rw [map_add,map_smul,map_smul]
    have h : twoCycleClass _ v = coeff 0 • rulingFamily 0 + coeff 1 • rulingFamily 1 := by
      simpa [Fin.sum_univ_succ] using hcoeff.symm
    exact h
  have hs : a.val ∈ chainsIn rulingUnion 2 := (chainsIn rulingUnion 2).add_mem
    ((chainsIn rulingUnion 2).smul_mem _ left_curve_supported)
    ((chainsIn rulingUnion 2).smul_mem _ right_curve_supported)
  exact ⟨rulingUnion_smallSupport,rulingUnion_subset,a.val,hs,a.property.2,
    (twoCycleClass_eq_iff v a).mp ha⟩

end OMA.SegreAssembly
