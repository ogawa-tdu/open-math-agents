import HodgeFermatIntegralKernelGenerators
import HodgeFermatIntegralPlaneClasses
import HodgeFermatIntegralHyperplaneSquare

/-! The normalized plane fundamental class generates integrally, yielding
thirty-one named integral generators for the projective period kernel. -/
namespace OMA.FermatFourfold.Pham
open CategoryTheory AlgebraicTopology Topology
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.IntegralSingular
open OMA.ProjectorCells OMA.ProjectiveCW OMA.ProjectivePlaneDegree OMA.SegreGeometry OMA.SegreQuadratic
noncomputable section

/-- The sparse projective CW decomposition has a single real four-cell in the plane. -/
theorem integral_projective_plane_cyclic : IsAddCyclic ((standardZ projectorPlane).homology 4) := by
  let _ := projectiveCW 2
  have sparse (n : ℕ) : ¬ (Nonempty (RelCWComplex.cell (points 2) n) ∧
      Nonempty (RelCWComplex.cell (points 2) (n+1))) := by
    rintro ⟨⟨i⟩,⟨j⟩⟩
    have hi := (show cellIndices 2 n from i).property
    have hj := (show cellIndices 2 (n+1) from j).property
    omega
  obtain ⟨_,_,e,_⟩ := Hatcher.ClassicalCW.homologyCellBasisOfSparseCells (points 2) sparse 4
  let y : cellIndices 2 4 := ⟨2,rfl⟩
  let E : (cellIndices 2 4 →₀ ℤ) ≃+ (standardZ projectorPlane).homology 4 := e.addCommGroupIsoToAddEquiv
  refine ⟨⟨E (Finsupp.single y 1),?_⟩⟩
  intro x
  obtain ⟨u,rfl⟩ := E.surjective x
  refine ⟨u y,?_⟩
  change u y • E (Finsupp.single y 1) = E u
  refine (map_zsmul E _ _).symm.trans ?_
  apply congrArg E
  ext i
  have hi : i = y := by
    apply Subtype.ext
    apply Fin.ext
    have h := i.property
    change i.val.val = 2
    omega
  subst i
  simp

private def planeDegreeZ := (hyperplaneSquareDegree.restrictScalars ℤ).comp (integralToSupported projectorPlane)

private theorem planeDegreeZ_standard : planeDegreeZ integralStandardPlaneClass = 1 := by
  change hyperplaneSquareDegree (integralToSupported projectorPlane integralStandardPlaneClass) = 1
  rw [integralToSupported_standardPlane,hyperplaneSquareDegree_named]

/-- Evaluation of the square of the integral hyperplane class normalizes the generator to degree one. -/
theorem integralStandardPlaneClass_generates (y : (standardZ projectorPlane).homology 4) :
    ∃ n : ℤ, n • integralStandardPlaneClass = y := by
  let _ := integral_projective_plane_cyclic
  obtain ⟨g,hg⟩ := IsAddCyclic.exists_generator (α := (standardZ projectorPlane).homology 4)
  obtain ⟨k,hk⟩ := hg integralStandardPlaneClass
  obtain ⟨n,hn⟩ := integral_plane_square g
  have hg' : planeDegreeZ g = n := hn
  have hkn : k*n = 1 := by
    have h := (congrArg planeDegreeZ hk).trans planeDegreeZ_standard
    rw [map_zsmul,hg',zsmul_eq_mul] at h
    exact_mod_cast h
  obtain ⟨m,hm⟩ := hg y
  refine ⟨m*n,?_⟩
  rw [← hk,← mul_smul, mul_assoc, mul_comm n k,hkn,mul_one]
  exact hm

/-- The only two orientations of an integral generator are the normalized
symmetric-square fundamental class and its negative. -/
theorem integral_plane_generator_sign (g : (standardZ projectorPlane).homology 4)
    (hg : ∀ y, ∃ k : ℤ, k • g = y) :
    g = integralStandardPlaneClass ∨ g = -integralStandardPlaneClass := by
  obtain ⟨k,hk⟩ := hg integralStandardPlaneClass
  obtain ⟨n,hn⟩ := integralStandardPlaneClass_generates g
  have h := (congrArg planeDegreeZ hk).trans planeDegreeZ_standard
  rw [← hn,← mul_smul, map_zsmul,planeDegreeZ_standard,zsmul_eq_mul,mul_one] at h
  have hkn : k*n = 1 := by exact_mod_cast h
  let u : ℤˣ := ⟨n,k,by rw [mul_comm,hkn],hkn⟩
  rcases Int.units_eq_one_or u with hu | hu
  · have he : n = 1 := congrArg Units.val hu
    exact Or.inl (by simpa [he] using hn.symm)
  · have he : n = -1 := congrArg Units.val hu
    exact Or.inr (by simpa [he] using hn.symm)

/-- The normalized fundamental class of each paired plane generates the
whole integral fourth homology of its carrier. -/
theorem integralPlaneClass_generates (P : PlaneData) (p : (standardZ P.carrier).homology 4) :
    ∃ n : ℤ, n • integralPlaneClass P = p := by
  let h : TopCat.of projectorPlane ≅ TopCat.of P.carrier := TopCat.isoOfHomeo P.projectiveHomeomorph
  let E := ((singularHomologyFunctor AddCommGrpCat 4).obj Zcoeff).mapIso h
  let e : (standardZ projectorPlane).homology 4 ≃+ (standardZ P.carrier).homology 4 :=
    E.addCommGroupIsoToAddEquiv
  obtain ⟨q,rfl⟩ := e.surjective p
  obtain ⟨n,hn⟩ := integralStandardPlaneClass_generates q
  exact ⟨n,(map_zsmul e _ _).symm.trans (congrArg e hn)⟩

/-- Thirty corrected compactified affine cycles and the first normalized
Yang–Yu plane generate the entire integral projective period kernel. -/
theorem integral_kernel_iff_named_generators (x : (standardZ cubic).homology 4) :
    integralGriffithsPeriod x = 0 ↔ ∃ (a : NonpivotMonomial → ℤ) (n : ℤ),
      x = (∑ j, a j • compactifyIntegral (correctedAffineClass j)) + n • integralYangYuClass 0 := by
  rw [integral_period_kernel_generators]
  constructor
  · rintro ⟨a,p,hp⟩
    obtain ⟨n,rfl⟩ := integralPlaneClass_generates _ p
    exact ⟨a,n,hp.trans (congrArg (_ + ·) (map_zsmul _ _ _))⟩
  · rintro ⟨a,n,hp⟩
    refine ⟨a,n • integralPlaneClass _,?_⟩
    rw [map_zsmul]
    exact hp

end
end OMA.FermatFourfold.Pham
