import HodgeFermatIntegralPeriodLattice

/-! Normalized integral Yang–Yu plane classes from the symmetric square of a line. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.SegreProducts
open OMA.SegreQuadratic OMA.ProjectiveLineCycle OMA.IntegralChains OMA.IntegralSingular
noncomputable section
set_option maxRecDepth 4096

private abbrev line := planeCoordinates {0,1}
private abbrev LineSimplex := {s : Simplex 2 (HSpace 2) // ∀ t, s t ∈ line}
private abbrev triangle : LineSimplex := ⟨lineSimplex,lineSimplex_mem⟩
private abbrev point : LineSimplex := ⟨ContinuousMap.const _ infinityPoint,fun _ => infinity_mem⟩
private abbrev liftPlane : C(projectorPlane,(Set.univ : Set projectorPlane)) :=
  ⟨(Homeomorph.Set.univ _).symm,(Homeomorph.Set.univ _).symm.continuous⟩

private theorem quadratic_comm {x y : HSpace 2} (hx : x ∈ line) (hy : y ∈ line) :
    quadraticValue x y = quadraticValue y x := by
  obtain ⟨u,hu,rfl,_⟩ := hx
  obtain ⟨v,hv,rfl,_⟩ := hy
  rw [quadraticValue_projectors hu hv,quadraticValue_projectors hv hu]
  apply congrArg (projPt (n := 2))
  funext i
  fin_cases i <;> simp [binaryProduct,mul_comm,add_comm]

private def term (s t : LineSimplex) (f g : Fin 5 → Fin 3) : Simplex 4 projectorPlane :=
  imageSimplexOn (liftPlane.comp quadraticMap) (stair s.val t.val f g) fun _ =>
    ⟨s.property _,t.property _⟩

private theorem term_swap (s t : LineSimplex) (f g : Fin 5 → Fin 3) :
    term s t f g = term t s g f := by
  ext u : 1
  apply Subtype.ext
  exact quadratic_comm (s.property _) (t.property _)

private theorem move_term (s t : LineSimplex) (f g : Fin 5 → Fin 3) :
    moveChain (liftPlane.comp quadraticMap) 4 (unitChain (stair s.val t.val f g)) =
      Finsupp.single (term s t f g) 1 :=
  moveChain_single_on (liftPlane.comp quadraticMap) (stair s.val t.val f g) (fun _ => ⟨s.property _,t.property _⟩) 1

private abbrev x₁ : Fin 5 → Fin 3 := ![0,1,2,2,2]
private abbrev y₁ : Fin 5 → Fin 3 := ![0,0,0,1,2]
private abbrev x₂ : Fin 5 → Fin 3 := ![0,1,1,2,2]
private abbrev y₂ : Fin 5 → Fin 3 := ![0,0,1,1,2]
private abbrev x₃ : Fin 5 → Fin 3 := ![0,1,1,1,2]
private abbrev y₃ : Fin 5 → Fin 3 := ![0,0,1,2,2]

private def halfShuffle (s t : LineSimplex) : ZChain 4 projectorPlane :=
  Finsupp.single (term s t x₁ y₁) 1 - Finsupp.single (term s t x₂ y₂) 1 +
    Finsupp.single (term s t x₃ y₃) 1

private theorem move_shuffle (s t : LineSimplex) :
    moveChain (liftPlane.comp quadraticMap) 4 (shuffle22Simplex s.val t.val) =
      rat (halfShuffle s t) + rat (halfShuffle t s) := by
  simp only [shuffle22Simplex,map_add,map_sub,move_term,halfShuffle,rat_single,Int.cast_one]
  rw [term_swap s t y₃ x₃,term_swap s t y₂ x₂,term_swap s t y₁ x₁]
  abel

/-- Three signed shuffles represent each pair of triangles in the normalized
symmetric square. Swapping the two factors gives the complementary three. -/
def integralStandardPlaneChain : ZChain 4 projectorPlane :=
  halfShuffle triangle triangle - halfShuffle point triangle -
    halfShuffle triangle point + halfShuffle point point

theorem integralStandardPlaneChain_rat :
    rat integralStandardPlaneChain = moveChain liftPlane 4 namedPlaneCycle.val := by
  change _ = moveChain liftPlane 4 ((1/2 : ℚ) • moveChain quadraticMap 4 SegreQuadratic.lineSquareCycle.val)
  rw [map_smul,moveChain_comp _ _ _ SegreQuadratic.lineSquareCycle.property.1]
  change _ = (1/2 : ℚ) • moveChain (liftPlane.comp quadraticMap) 4
    (shuffle22 (unitChain triangle.val - unitChain point.val) (unitChain triangle.val - unitChain point.val))
  simp only [map_sub,LinearMap.sub_apply,unitChain,shuffle22_single,one_mul,one_smul,
    integralStandardPlaneChain,map_add]
  rw [move_shuffle triangle triangle,move_shuffle point triangle,move_shuffle triangle point,move_shuffle point point]
  module

theorem integralStandardPlaneChain_closed : zBoundary 3 integralStandardPlaneChain = 0 := by
  apply rat_injective 3
  rw [rat_boundary,integralStandardPlaneChain_rat,← moveChain_boundary _ _ namedPlaneCycle.property.1,
    (show boundary 3 namedPlaneCycle.val = 0 from namedPlaneCycle.property.2),map_zero,map_zero]

def integralStandardPlaneClass : (standardZ projectorPlane).homology 4 :=
  (standardZ projectorPlane).homologyπ 4 (singularIntegralCycle ⟨integralStandardPlaneChain,integralStandardPlaneChain_closed⟩)

theorem integralToSupported_standardPlane :
    integralToSupported projectorPlane integralStandardPlaneClass = fourCycleClass _ namedPlaneCycle := by
  let e := fourHomologyOfHomeomorph (X := (Set.univ : Set projectorPlane)) (Y := projectorPlane)
    (Homeomorph.Set.univ projectorPlane)
  rw [integralStandardPlaneClass,integralToSupported_cycle]
  calc
    _ = e (e.symm (fourCycleClass _ namedPlaneCycle)) :=
      congrArg e (congrArg (fourCycleClass _) (Subtype.ext integralStandardPlaneChain_rat))
    _ = _ := e.apply_symm_apply _

private abbrev intoPlane (P : PlaneData) : C(projectorPlane,P.carrier) :=
  ⟨P.projectiveHomeomorph,P.projectiveHomeomorph.continuous⟩

def integralPlaneClass (P : PlaneData) : (standardZ P.carrier).homology 4 :=
  integralFourMap (intoPlane P) integralStandardPlaneClass

theorem integralToSupported_planeClass (P : PlaneData) :
    integralToSupported P.carrier (integralPlaneClass P) = fourCycleClass _ P.planeCycle := by
  rw [integralPlaneClass,integralToSupported_natural,integralToSupported_standardPlane]
  rfl

def integralYangYuClass (i : Fin 21) : (standardZ cubic).homology 4 :=
  integralFourMap (ContinuousMap.inclusion (yangYuPlane i).carrier_subset_cubic) (integralPlaneClass _)

theorem integralToOfficial_yangYu (i : Fin 21) :
    integralToOfficial (integralYangYuClass i) = yangYuClass i := by
  rw [integralYangYuClass,integralToSupported_natural,integralToSupported_planeClass]
  exact moveFourHomology_inclusion (yangYuPlane i).carrier_subset_cubic _

theorem integralYangYu_linearIndependent : LinearIndependent ℤ integralYangYuClass := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have h := congrArg integralToOfficial ha
  simp only [map_sum,map_smul,integralToOfficial_yangYu,map_zero] at h
  have he : ∑ j, (a j : ℚ) • yangYuClass j = 0 := by
    simpa only [Int.cast_smul_eq_zsmul] using h
  exact_mod_cast Fintype.linearIndependent_iff.mp yangYu_linearIndependent _ he i

def integralYangYuSpan := Submodule.span ℤ (Set.range integralYangYuClass)

theorem integralYangYuSpan_le_periodKernel : integralYangYuSpan ≤ LinearMap.ker integralGriffithsPeriod := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change mixedHomologyPeriod (integralToOfficial (integralYangYuClass i)) = 0
  rw [integralToOfficial_yangYu]
  exact congrArg Prod.fst (orbitPeriod_yangYu i)

theorem integralYangYuSpan_finrank : Module.finrank ℤ integralYangYuSpan = 21 := by
  rw [integralYangYuSpan,finrank_span_eq_card integralYangYu_linearIndependent,Fintype.card_fin]

end
end OMA.FermatFourfold.Pham
