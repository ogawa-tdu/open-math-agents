import HodgeQuadraticCycle
import HodgePlaneCells
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card

namespace OMA.SegreQuadratic

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry

private def linearRoot (r : ℂ) : Fin 3 → ℂ := ![-r,1,0]
private def coefficients (b c : ℂ) : Fin 3 → ℂ := ![c,b,1]
private theorem root_ne_zero (r : ℂ) : linearRoot r ≠ 0 := fun e => one_ne_zero (congrFun e 1)
private theorem coeff_ne_zero (b c : ℂ) : coefficients b c ≠ 0 := fun e => one_ne_zero (congrFun e 2)

noncomputable def rootPoint (r : ℂ) : planeCoordinates {0,1} :=
  ⟨projPt (linearRoot r),linearRoot r,root_ne_zero r,rfl,by
    intro i hi
    fin_cases i <;> simp_all [linearRoot]⟩

noncomputable def orderedRoots (r s : ℂ) : ↥(planeCoordinates {0,1} ×ˢ planeCoordinates {0,1}) :=
  ⟨((rootPoint r).val,(rootPoint s).val),(rootPoint r).property,(rootPoint s).property⟩

noncomputable def monicQuadratic (b c : ℂ) : projectorPlane :=
  ⟨projPt (coefficients b c), coefficients b c, coeff_ne_zero b c,rfl⟩

theorem orderedRoots_image (r s : ℂ) :
    quadraticMap (orderedRoots r s) = monicQuadratic (-(r+s)) (r*s) := by
  apply Subtype.ext
  rw [show (quadraticMap (orderedRoots r s)).val = projPt (binaryProduct (linearRoot r) (linearRoot s)) from
    quadraticMap_projectors (root_ne_zero r) (root_ne_zero s) _]
  apply congrArg (projPt (n := 2))
  funext i
  fin_cases i <;> simp [binaryProduct,linearRoot,coefficients] <;> ring

private theorem roots_algebra (x y r s : ℂ) (hs : x+y=r+s) (hp : x*y=r*s) :
    (x=r ∧ y=s) ∨ (x=s ∧ y=r) := by
  have hz : (x-r)*(x-s) = 0 := by linear_combination x*hs-hp
  rcases mul_eq_zero.mp hz with h|h
  · exact Or.inl ⟨sub_eq_zero.mp h, by linear_combination hs-h⟩
  · exact Or.inr ⟨sub_eq_zero.mp h, by linear_combination hs-h⟩

private theorem monic_coefficients_injective {b c d e : ℂ}
    (h : monicQuadratic b c = monicQuadratic d e) : b = d ∧ c = e := by
  obtain ⟨k,hk⟩ := scalar_multiple_of_projPt_eq (coeff_ne_zero d e) (congrArg Subtype.val h)
  have hone : (1 : ℂ) = k*1 := congrFun hk 2
  have ke : k = 1 := by simpa using hone.symm
  rw [ke,one_smul] at hk
  exact ⟨congrFun hk 1,congrFun hk 0⟩

private theorem root_injective : Function.Injective rootPoint := by
  intro r s h
  obtain ⟨k,hk⟩ := scalar_multiple_of_projPt_eq (root_ne_zero s) (congrArg Subtype.val h)
  have hone : (1 : ℂ) = k*1 := congrFun hk 1
  have ke : k = 1 := by simpa using hone.symm
  rw [ke,one_smul] at hk
  exact neg_injective (show -r = -s from congrFun hk 0)

private theorem normalize_linear (u : Fin 3 → ℂ) (hu1 : u 1 ≠ 0) (hu2 : u 2 = 0) :
    u = u 1 • linearRoot (-(u 0/u 1)) := by
  funext i
  fin_cases i
  · change u 0 = u 1 * (-(-(u 0/u 1)))
    field_simp
  · change u 1 = u 1 * 1
    ring
  · change u 2 = u 1 * 0
    simp [hu2]

/-- No projective point at infinity gives an additional preimage on the monic chart. -/
private theorem all_monic_preimages_affine (z : ↥(planeCoordinates {0,1} ×ˢ planeCoordinates {0,1}))
    (b c : ℂ) (h : quadraticMap z = monicQuadratic b c) : ∃ r s, z = orderedRoots r s := by
  obtain ⟨u,hu,eu,hU⟩ := z.property.1
  obtain ⟨v,hv,ev,hV⟩ := z.property.2
  have ez : (projPt u,projPt v) = z.val := Prod.ext eu ev
  let z' : ↥(planeCoordinates {0,1} ×ˢ planeCoordinates {0,1}) :=
    ⟨(projPt u,projPt v),ez.symm ▸ z.property⟩
  have ez' : z' = z := Subtype.ext ez
  have u₂ := hU 2 (by decide)
  have v₂ := hV 2 (by decide)
  have ee : projPt (coefficients b c) = projPt (binaryProduct u v) :=
    (congrArg Subtype.val ((congrArg quadraticMap ez').trans h)).symm.trans
      (quadraticMap_projectors hu hv z'.property)
  obtain ⟨k,hk⟩ := scalar_multiple_of_projPt_eq (binaryProduct_ne_zero hu hv u₂ v₂) ee
  have he : (1 : ℂ) = k * (u 1 * v 1) := congrFun hk 2
  have un : u 1 ≠ 0 := by intro e; simp [e] at he
  have vn : v 1 ≠ 0 := by intro e; simp [e] at he
  refine ⟨-(u 0/u 1),-(v 0/v 1), Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact eu.symm.trans ((congrArg (projPt (n := 2)) (normalize_linear u un u₂)).trans
      (OMA.ProjectorCells.projector_scale _ un _))
  · exact ev.symm.trans ((congrArg (projPt (n := 2)) (normalize_linear v vn v₂)).trans
      (OMA.ProjectorCells.projector_scale _ vn _))

theorem quadratic_fiber_roots (r s : ℂ) :
    quadraticMap ⁻¹' {monicQuadratic (-(r+s)) (r*s)} = {orderedRoots r s,orderedRoots s r} := by
  ext z
  change quadraticMap z = _ ↔ z = orderedRoots r s ∨ z = orderedRoots s r
  constructor
  · intro h
    obtain ⟨x,y,rfl⟩ := all_monic_preimages_affine z _ _ h
    rw [orderedRoots_image] at h
    obtain ⟨he,hp⟩ := monic_coefficients_injective h
    rcases roots_algebra x y r s (neg_injective he) hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact orderedRoots_image _ _
    · simpa [add_comm s r,mul_comm s r] using orderedRoots_image s r

theorem quadratic_fiber_distinct (r s : ℂ) (h : r ≠ s) :
    (quadraticMap ⁻¹' {monicQuadratic (-(r+s)) (r*s)}).ncard = 2 := by
  rw [quadratic_fiber_roots]
  apply Set.ncard_pair
  intro e
  apply h
  apply root_injective
  exact Subtype.ext (congrArg (fun z : ↥(planeCoordinates {0,1} ×ˢ planeCoordinates {0,1}) => z.val.1) e)

theorem quadratic_fiber_repeated (r : ℂ) :
    (quadraticMap ⁻¹' {monicQuadratic (-(r+r)) (r*r)}).ncard = 1 := by
  rw [quadratic_fiber_roots]
  simp

/-- The cardinality counts ordered preimages. The local orientation comparison
needed to infer a topological degree is separate. -/
theorem quadratic_fiber_discriminant (b c : ℂ) :
    (quadraticMap ⁻¹' {monicQuadratic b c}).ncard = if b^2 - 4*c = 0 then 1 else 2 := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*c) (by decide : 0 < 2)
  let r := (-b+d)/2
  let s := (-b-d)/2
  have hsum : -(r+s) = b := by dsimp [r,s]; ring
  have hprod : r*s = c := by dsimp [r,s]; linear_combination -hd/4
  by_cases h : b^2-4*c = 0
  · rw [if_pos h]
    have hd0 : d = 0 := by simpa using hd.trans h
    have he : s = r := by simp [s,r,hd0]
    rw [← hsum, ← hprod,he]
    exact quadratic_fiber_repeated r
  · rw [if_neg h, ← hsum, ← hprod]
    apply quadratic_fiber_distinct
    intro he
    have hd0 : d = 0 := by dsimp [r,s] at he; linear_combination he
    exact h (hd.symm.trans (by rw [hd0]; norm_num))

noncomputable def monicCoefficientMap (p : ℂ × ℂ) : ℂ × ℂ :=
  (-(p.1 + p.2), p.1 * p.2)

noncomputable def monicDerivative (p : ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (-((ContinuousLinearMap.fst ℂ ℂ ℂ) + ContinuousLinearMap.snd ℂ ℂ ℂ)).prod
    (p.1 • ContinuousLinearMap.snd ℂ ℂ ℂ + p.2 • ContinuousLinearMap.fst ℂ ℂ ℂ)

theorem monic_hasFDerivAt (p : ℂ × ℂ) :
    HasFDerivAt monicCoefficientMap (monicDerivative p) p := by
  have hf := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := p)
  have hg := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := p)
  exact ((hf.add hg).neg).prodMk (hf.mul hg)

/-- The complex determinant in coordinates does not vanish at distinct
roots. The real-orientation weight suggested by its squared norm is positive. -/
theorem monic_jacobian (r s : ℂ) :
    let D := monicDerivative (r,s)
    (D (1,0)).1 * (D (0,1)).2 - (D (0,1)).1 * (D (1,0)).2 = s-r := by
  change (-(1+0) : ℂ) * (r*1+s*0) - (-(0+1))*(r*0+s*1) = s-r
  ring

theorem monic_jacobian_normSq_pos {r s : ℂ} (h : r ≠ s) : 0 < Complex.normSq (s-r) :=
  Complex.normSq_pos.mpr (sub_ne_zero.mpr h.symm)

end OMA.SegreQuadratic
