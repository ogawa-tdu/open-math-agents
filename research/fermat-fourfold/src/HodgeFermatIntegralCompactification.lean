import HodgeFermatIntegralInfinity
import HodgeFermatIntegralPlaneDegree
import HodgeFermatIntegralNaturality

/-! Integral compactification of the affine Fermat fourfold in degree four. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.IntegralChains OMA.IntegralSingular
open CategoryTheory Hatcher.Relative OMA.ProjectiveDegreeFour OMA.ProjectorCells
noncomputable section

private abbrev relativeZ :=
  HomologicalComplex.homologyMap ((chainComplexFunctorπ Zcoeff).app Infinity.compactificationPair) 4

private abbrev affineZ := integralFourMap (ContinuousMap.inclusion Infinity.affineIncl)

private theorem affine_exact (x : (standardZ cubic).homology 4) :
    relativeZ x = 0 ↔ ∃ a, affineZ a = x := by
  let T := Infinity.compactificationPair
  let h := pairSequence_exact T Zcoeff 4 3 rfl
  let S := (pairSequence T Zcoeff 4 3 rfl).sc h.toIsComplex 0
  constructor
  · exact S.ab_exact_iff.mp (h.exact 0) x
  · rintro ⟨a,rfl⟩
    exact ConcreteCategory.congr_hom S.zero a

/-- On a cyclic image a nonzero rational degree detects precisely the
kernel of the original map. -/
private theorem cyclic_kernel {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [IsAddCyclic B] (g : A →ₗ[ℤ] B) (d : A →ₗ[ℤ] ℚ)
    (h : LinearMap.ker g ≤ LinearMap.ker d) (hn : ∃ x, d x ≠ 0) :
    LinearMap.ker d = LinearMap.ker g := by
  let : IsAddCyclic (LinearMap.range g) := isAddCyclic_of_injective
    (LinearMap.range g).subtype.toAddMonoidHom (LinearMap.range g).subtype_injective
  obtain ⟨y,hy⟩ := IsAddCyclic.exists_generator (α := LinearMap.range g)
  obtain ⟨u,hu⟩ := y.property
  have hmultiple (x : A) : ∃ n : ℤ, g x = n • g u ∧ d x = n • d u := by
    obtain ⟨n,hn⟩ := hy (g.rangeRestrict x)
    have hx : g x = n • g u := by
      rw [hu]
      exact (congrArg Subtype.val hn).symm
    have hz : x - n • u ∈ LinearMap.ker g := by rw [LinearMap.mem_ker,map_sub,map_smul,hx,sub_self]
    have hd : d (x-n • u) = 0 := h hz
    rw [map_sub,map_smul,sub_eq_zero] at hd
    exact ⟨n,hx,hd⟩
  have hdu : d u ≠ 0 := by
    obtain ⟨v,hv⟩ := hn
    obtain ⟨n,_,he⟩ := hmultiple v
    intro e
    exact hv (by rw [he,e,smul_zero])
  refine le_antisymm ?_ h
  intro x hx
  obtain ⟨n,hg,hd⟩ := hmultiple x
  have hzero : (n : ℚ) * d u = 0 := by
    simpa only [zsmul_eq_mul] using hd.symm.trans (LinearMap.mem_ker.mp hx)
  have hn0 : n = 0 := by exact_mod_cast (mul_eq_zero.mp hzero).resolve_right hdu
  exact LinearMap.mem_ker.mpr (by rw [hg,hn0,zero_smul])

private def degreeZ := (geometricDegree.restrictScalars ℤ).comp integralToOfficial

private theorem degreeZ_nonzero : ∃ x, degreeZ x ≠ 0 := by
  let e := fourHomologyOfHomeomorph (X := (Set.univ : Set cubic)) (Y := cubic) (Homeomorph.Set.univ cubic)
  let p := yangYuClass 0
  obtain ⟨n,hn,z,hz⟩ := clear_class (e.symm p)
  let x := integralHomologyEquiv cubic z
  have hx : integralToOfficial x = (n : ℚ) • p := by
    change e (ratClass ((integralHomologyEquiv cubic).symm ((integralHomologyEquiv cubic) z))) = _
    rw [AddEquiv.symm_apply_apply,hz,map_smul,LinearEquiv.apply_symm_apply]
  refine ⟨x,?_⟩
  change geometricDegree (integralToOfficial x) ≠ 0
  rw [hx,map_smul,geometricDegree_yangYu,smul_eq_mul,mul_one]
  exact_mod_cast hn

theorem integral_affine_natural (a : (standardZ lastChart).homology 4) :
    integralToOfficial (affineZ a) = includeFourHomology Infinity.affineIncl (integralToSupported lastChart a) :=
  (integralToSupported_natural (ContinuousMap.inclusion Infinity.affineIncl) a).trans
    (moveFourHomology_inclusion Infinity.affineIncl _)

/-- Every integral class of geometric degree zero comes from integral
homology of the affine chart, with no multiple needed for the lift. -/
theorem integral_degree_zero_iff_affine (x : (standardZ cubic).homology 4) :
    geometricDegree (integralToOfficial x) = 0 ↔
      ∃ a : (standardZ lastChart).homology 4,
        integralFourMap (ContinuousMap.inclusion Infinity.affineIncl) a = x := by
  let g : (standardZ cubic).homology 4 →ₗ[ℤ] (homologyFunctor Zcoeff 4).obj Infinity.compactificationPair :=
    relativeZ.hom.toIntLinearMap
  let := Flag.integral_infinity_cyclic
  have hk : LinearMap.ker g ≤ LinearMap.ker degreeZ := by
    intro z hz
    obtain ⟨a,rfl⟩ := (affine_exact z).mp hz
    change geometricDegree (integralToOfficial (affineZ a)) = 0
    rw [integral_affine_natural]
    exact affineImage_le_degreeKernel ⟨_,rfl⟩
  have h := cyclic_kernel g degreeZ hk degreeZ_nonzero
  change x ∈ LinearMap.ker degreeZ ↔ _
  exact (SetLike.ext_iff.mp h x).trans (affine_exact x)

/-- One chosen paired plane supplies the ambient part of every integral
four-class. The rest is an integral affine class. -/
theorem integral_affine_plane_decomposition (Q : PlaneData) (x : (standardZ cubic).homology 4) :
    ∃ (a : (standardZ lastChart).homology 4) (p : (standardZ Q.carrier).homology 4),
      x = integralFourMap (ContinuousMap.inclusion Infinity.affineIncl) a +
        integralFourMap (ContinuousMap.inclusion Q.carrier_subset_cubic) p := by
  let f := ContinuousMap.inclusion cubic_subset_projective
  let i := ContinuousMap.inclusion Q.carrier_subset_cubic
  obtain ⟨p,hp⟩ := integral_ambient_lift_on_plane Q (integralFourMap f x)
  have hd (z : (standardZ cubic).homology 4) :
      geometricDegree (integralToOfficial z) = ambientDegree (integralToSupported (points 5) (integralFourMap f z)) := by
    rw [integralToSupported_natural f z]
    exact congrArg ambientDegree (moveFourHomology_inclusion cubic_subset_projective (integralToOfficial z)).symm
  have hz : geometricDegree (integralToOfficial (x - integralFourMap i p)) = 0 := by
    rw [map_sub,map_sub,hd,hd]
    exact sub_eq_zero.mpr (congrArg (fun w => ambientDegree (integralToSupported (points 5) w)) hp.symm)
  obtain ⟨a,ha⟩ := (integral_degree_zero_iff_affine _).mp hz
  exact ⟨a,p,(eq_sub_iff_add_eq.mp ha).symm⟩

end
end OMA.FermatFourfold.Pham
