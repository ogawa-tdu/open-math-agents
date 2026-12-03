import HodgeFermatPureGriffiths
import HodgeFermatResidueOrbit

/-! Rational middle Hodge classes of the Fermat cubic fourfold in the
official period and singular-chain formalization. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
noncomputable section

theorem middle_hodge_eq_plane_span :
    diagonalFourClasses cubic = Submodule.span ℚ (Set.range yangYuClass) :=
  diagonal_eq_plane_span_of_residue griffithsTest_spec.1 griffithsTest_spec.2.1

theorem middle_hodge_finrank : Module.finrank ℚ (diagonalFourClasses cubic) = 21 := by
  rw [middle_hodge_eq_plane_span,yangYu_span_finrank]

/-- The two periods detect every non-Hodge direction in rational homology. -/
theorem middle_hodge_eq_period_kernel : diagonalFourClasses cubic = LinearMap.ker orbitPeriod := by
  rw [middle_hodge_eq_plane_span, orbitPeriod_kernel]

/-- On a smooth representative it suffices to integrate the pure (3,1)
residue and its pullback by one coordinate rotation. -/
theorem middle_hodge_iff_two_periods (c : fourCycles cubic) (hs : IsSmoothChain c.val) :
    fourCycleClass cubic c ∈ diagonalFourClasses cubic ↔
      period griffithsTest c.val = 0 ∧ period (linearPullback rotateAmbient griffithsTest) c.val = 0 := by
  let d := moveFourCycles rotateCubic c
  have hr : mixedHomologyPeriod (fourCycleClass cubic d) =
      period (linearPullback rotateAmbient griffithsTest) c.val :=
    (griffithsTest_spec.2.1 d (isSmoothChain_move_rotate c.val hs c.property.1)).trans
      (period_rotate griffithsTest c.val hs c.property.1)
  rw [middle_hodge_eq_period_kernel]
  change (mixedHomologyPeriod (fourCycleClass cubic c), mixedHomologyPeriod (fourCycleClass cubic d)) = (0,0) ↔ _
  rw [griffithsTest_spec.2.1 c hs,hr,Prod.mk.injEq]

/-- The twenty differences from the final Yang–Yu plane form a basis of
the entire primitive rational Hodge space of the cubic. -/
def middlePrimitiveBasis : Module.Basis (Fin 20) ℚ ↥(primitiveFourClasses cubic hyperplaneCap) :=
  primitiveBasisOfDiagonal middle_hodge_eq_plane_span

theorem middlePrimitiveBasis_apply (i : Fin 20) :
    (middlePrimitiveBasis i : FourHomology cubic) =
      yangYuClass i.castSucc - yangYuClass (Fin.last 20) := by
  exact primitiveBasisOfDiagonal_apply middle_hodge_eq_plane_span i

theorem middle_primitive_finrank : Module.finrank ℚ ↥(primitiveFourClasses cubic hyperplaneCap) = 20 := by
  simpa using Module.finrank_eq_card_basis middlePrimitiveBasis

/-- The official middle-degree support conclusion, with the same fixed
union of 21 algebraic planes for every input and a smooth representative. -/
theorem middle_hodge_support (c : Chain 4 (HSpace 5)) (hX : ChainIn cubic c) (hs : IsSmoothChain c)
    (hc : IsCycle c) (hp : ∀ ω, OffDiagonalTest cubic 4 2 ω → period ω c = 0) :
    SmallSupport 5 2 yangYuSupport ∧ yangYuSupport ⊆ cubic ∧
      ∃ a : Chain 4 (HSpace 5), ChainIn yangYuSupport a ∧ IsSmoothChain a ∧ IsCycle a ∧
        ∃ b : Chain 5 (HSpace 5), ChainIn cubic b ∧ boundary 4 b = c - a :=
  algebraic_support_of_diagonal middle_hodge_eq_plane_span c hX hs hc hp

/-- The two explicit period tests already give a smooth representative
on the fixed 21-plane support, with a bounding chain in the cubic. -/
theorem middle_support_of_two_periods (c : fourCycles cubic) (hs : IsSmoothChain c.val)
    (h₁ : period griffithsTest c.val = 0)
    (h₂ : period (linearPullback rotateAmbient griffithsTest) c.val = 0) :
    ∃ a : Chain 4 (HSpace 5), ChainIn yangYuSupport a ∧ IsSmoothChain a ∧ IsCycle a ∧
      ∃ b : Chain 5 (HSpace 5), ChainIn cubic b ∧ boundary 4 b = c.val - a := by
  have h := (middle_hodge_iff_two_periods c hs).2 ⟨h₁,h₂⟩
  rw [middle_hodge_eq_plane_span] at h
  obtain ⟨a,ha,had,b,hb,he⟩ := smooth_support_of_plane_span c h
  exact ⟨a.val,ha,(mem_fourfoldHodgeCycles.mp had).2.1,a.property.2,b,hb,he⟩

/-- The official Hodge support conclusion for this cubic at d = 4, k = 2. -/
theorem fermat_middle_hodge_case (c : Chain 4 (HSpace 5)) (hX : ChainIn cubic c)
    (hs : IsSmoothChain c) (hc : IsCycle c)
    (hp : ∀ ω, OffDiagonalTest cubic 4 2 ω → period ω c = 0) :
    ∃ Y : Set (HSpace 5), Y ⊆ cubic ∧ SmallSupport 5 2 Y ∧
      ∃ a : Chain 4 (HSpace 5), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain 5 (HSpace 5), ChainIn cubic b ∧ boundary 4 b = c - a := by
  obtain ⟨hsmall,hsub,a,ha,_,hac,b,hb,he⟩ := middle_hodge_support c hX hs hc hp
  exact ⟨yangYuSupport,hsub,hsmall,a,ha,hac,b,hb,he⟩

end
end OMA.FermatFourfold.Pham
