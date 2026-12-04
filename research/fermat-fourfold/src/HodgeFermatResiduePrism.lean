import HodgeFermatResiduePeriod
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! # Closed singular tube chains in the projective complement

The prism of a loop of maps raises singular-chain degree by one. Its
anticommutation with the boundary makes the tube of a cycle closed and
the tube of a boundary a boundary.
-/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SingularComparison
open CategoryTheory OMA.ProjectorCells
noncomputable section

abbrev complement := points 5 \ cubic

private def normalCircle (R : ℝ) (hR : 0 < R) : C(unitInterval, Metric.sphere (1 : ℂ) R) :=
  ⟨fun t => ⟨circleMap 1 R (2 * Real.pi * t.val), circleMap_mem_sphere _ hR.le _⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

private theorem normalCircle_closes (R : ℝ) (hR : 0 < R) :
    normalCircle R hR 1 = normalCircle R hR 0 := by
  apply Subtype.ext
  change circleMap 1 R (2 * Real.pi * 1) = circleMap 1 R (2 * Real.pi * 0)
  simpa using periodic_circleMap (1 : ℂ) R 0

private def baseSection (R : ℝ) (hR : 0 < R) (hs : R ≤ 1/2) :
    C(lastChart, ↥complement) := (radialTube R hR hs).comp
      ((ContinuousMap.const _ (normalCircle R hR 0)).prodMk (ContinuousMap.id _))

def normalLoop (R : ℝ) (hR : 0 < R) (hs : R ≤ 1/2) :
    (baseSection R hR hs).Homotopy (baseSection R hR hs) where
  toFun q := radialTube R hR hs (normalCircle R hR q.1,q.2)
  continuous_toFun := (radialTube R hR hs).continuous.comp
    (((normalCircle R hR).continuous.comp continuous_fst).prodMk continuous_snd)
  map_zero_left _ := rfl
  map_one_left _ := by dsimp only; rw [normalCircle_closes]; rfl

private def prismHomotopy (R : ℝ) (hR : 0 < R) (hs : R ≤ 1/2) :=
  TopCat.Homotopy.singularChainComplexFunctorObjMap
    (f := TopCat.ofHom (baseSection R hR hs)) (g := TopCat.ofHom (baseSection R hR hs))
    (normalLoop R hR hs) coeff

/-- The actual singular chain swept out by the loop, in the complement. -/
def tubePrism (R : ℝ) (hR : 0 < R) (hs : R ≤ 1/2) (k : ℕ) :
    Chain k lastChart →ₗ[ℚ] Chain (k+1) ↥complement :=
  (chainEquiv ↥complement (k+1)).symm.toLinearMap.comp
    (((prismHomotopy R hR hs).hom k (k+1)).hom.comp (chainEquiv lastChart k).toLinearMap)

theorem boundary_tubePrism (R : ℝ) (hR : 0 < R) (hs : R ≤ 1/2) (n : ℕ)
    (c : Chain (n+1) lastChart) :
    boundary (n+1) (tubePrism R hR hs (n+1) c) = -tubePrism R hR hs n (boundary n c) := by
  let f : standard lastChart ⟶ standard ↥complement :=
    SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (baseSection R hR hs))) coeff
  let H : _root_.Homotopy f f := prismHomotopy R hR hs
  have he := H.comm (n+1)
  rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex] at he
  have cancel := add_right_cancel (he.symm.trans (zero_add (f.f (n+1))).symm)
  let z := chainEquiv lastChart (n+1) c
  have hz' : H.hom n (n+1) ((standard lastChart).d (n+1) n z) +
      (standard ↥complement).d (n+2) (n+1) (H.hom (n+1) (n+2) z) = 0 :=
    ConcreteCategory.congr_hom cancel z
  apply (chainEquiv ↥complement (n+1)).injective
  rw [chainEquiv_boundary,map_neg]
  have hp (k : ℕ) (a : Chain k lastChart) :
      chainEquiv ↥complement (k+1) (tubePrism R hR hs k a) =
        H.hom k (k+1) (chainEquiv lastChart k a) :=
    (chainEquiv ↥complement (k+1)).apply_symm_apply _
  rw [hp,hp,chainEquiv_boundary]
  exact eq_neg_of_add_eq_zero_right hz'

/-- The Pham cycle lifted to the affine subspace as a space in its own right. -/
def chartChainCycle : fourCycles (Set.univ : Set lastChart) :=
  moveFourCycles ⟨_,(Homeomorph.Set.univ lastChart).symm.continuous⟩
    (⟨cycle.val,fun σ hσ t => ⟨cycle.property.1 σ hσ t,cycle_affine σ hσ t⟩,
      cycle.property.2⟩ : fourCycles lastChart)

theorem tubePrism_cycle_closed (R : ℝ) (hR : 0 < R) (hs : R ≤ 1/2) :
    boundary 4 (tubePrism R hR hs 4 chartChainCycle.val) = 0 := by
  rw [boundary_tubePrism R hR hs 3, show boundary 3 chartChainCycle.val = 0 from chartChainCycle.property.2,
    map_zero,neg_zero]

end
end OMA.FermatFourfold.Pham
