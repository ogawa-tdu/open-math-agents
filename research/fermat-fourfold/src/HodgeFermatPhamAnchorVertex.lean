import HodgeFermatPhamAnchorIntersection

/-! Intersection of both ordered Pham chamber supports with every Yang–Yu plane. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains
noncomputable section

/-- The affine index of the homogeneous coordinate paired with coordinate zero. -/
def dsAnchorIndex (i : Fin 21) : Fin 5 :=
  ⟨(((yangYuCoordinates i).1 1).val - 1) % 5, Nat.mod_lt _ (by decide)⟩

def dsAnchorExponent (i : Fin 21) : Fin 3 := (yangYuCoordinates i).2 0

def dsRayExponent (s : Finset (Fin 5)) (j : Fin 5) : Fin 3 := if j ∈ s then 1 else 2

private theorem orders (i : Fin 21) :
    (yangYuPlane i).order (firstSlot 0) = 0 ∧
    (yangYuPlane i).order (secondSlot 0) = (dsAnchorIndex i).succ ∧
    (dsAnchorIndex i).succ ≠ 5 := by
  revert i
  decide

private theorem other_slots (i : Fin 21) (r : Fin 3) (hr : r ≠ 0) :
    (yangYuPlane i).order (firstSlot r) ≠ 0 ∧
    (yangYuPlane i).order (firstSlot r) ≠ (dsAnchorIndex i).succ ∧
    (yangYuPlane i).order (secondSlot r) ≠ 0 ∧
    (yangYuPlane i).order (secondSlot r) ≠ (dsAnchorIndex i).succ := by
  revert i r
  decide

private def vertexVector (i : Fin 21) (j : Fin 6) : ℂ :=
  if j = 0 then 1 else if j = (dsAnchorIndex i).succ then -cubicRoot ^ (dsAnchorExponent i).val else 0

/-- In the anchor chart only coordinates zero and its paired partner are nonzero. -/
def dsAnchorVertex (i : Fin 21) : HSpace 5 := projPt (vertexVector i)

theorem dsAnchorVertex_coordinates (i : Fin 21) : dsAnchorVertex i =
    projPt (Fin.cons 1 (fun j : Fin 5 =>
      if j = dsAnchorIndex i then -cubicRoot ^ (dsAnchorExponent i).val else 0)) := by
  apply congrArg projPt
  funext j
  cases j using Fin.cases with
  | zero => simp [vertexVector]
  | succ j => simp [vertexVector]

theorem dsAnchorVertex_mem_plane (i : Fin 21) : dsAnchorVertex i ∈ (yangYuPlane i).carrier := by
  have hn : vertexVector i ≠ 0 := by
    intro h
    simpa [vertexVector] using congrFun h 0
  rw [dsAnchorVertex,PlaneData.carrier,projPt_mem_projectivized_iff hn,PlaneData.mem_range_iff]
  intro r
  by_cases hr : r = 0
  · subst r
    rw [(orders i).1,(orders i).2.1]
    change cubicRoot ^ (dsAnchorExponent i).val * vertexVector i 0 +
      vertexVector i (dsAnchorIndex i).succ = 0
    simp [vertexVector]
  · obtain ⟨ha,hb,hc,hd⟩ := other_slots i r hr
    simp [vertexVector,ha,hb,hc,hd]

private def chamberVector (b : Bool) (s : Finset (Fin 5)) (t : BarySimplex 4) : Fin 6 → ℂ :=
  Fin.cons 1 fun j => (if b = true ∧ j.succ = 5 then cubicRoot else 1) *
    (-cubicRoot ^ (dsRayExponent s j).val) * (realCoordinates (affine t) j : ℂ)

private theorem chamber_rep (b : Bool) (s : Finset (Fin 5)) (t : BarySimplex 4) :
    dsOrderedChamber b s t = projPt (chamberVector b s t) := by
  rw [dsOrderedChamber_rep]
  apply congrArg projPt
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    by_cases h : j ∈ s <;> simp [chamberVector,dsRayExponent,h]

private theorem radii_nonnegative (t : BarySimplex 4) (j : Fin 5) :
    0 ≤ realCoordinates (affine t) j :=
  mul_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos (mass_pos _) _).le) (sq_nonneg _)

private theorem radius_one_vertex (t : BarySimplex 4) (k : Fin 5)
    (h : realCoordinates (affine t) k = 1) : t = _root_.stdSimplex.vertex k := by
  let r := realCoordinates (affine t)
  have hs := realCoordinates_cubic (affine t)
  have hz : ∑ j ∈ Finset.univ.erase k, r j ^ 3 = 0 := by
    have he := Finset.sum_erase_add Finset.univ (fun i => r i ^ 3) (Finset.mem_univ k)
    change ∑ i, r i ^ 3 = 1 at hs
    change r k = 1 at h
    rw [hs,h] at he
    linarith
  have hother (j : Fin 5) (hj : j ≠ k) : t.val j = 0 := by
    have hjz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pow_nonneg (radii_nonnegative t i) 3)).mp hz
      j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
    have hrj : r j = 0 := by simpa using hjz
    have hh : height (affine t) ≠ 0 := (Real.rpow_pos_of_pos (mass_pos _) _).ne'
    simpa [r,realCoordinates,numerators,bary_affine,hh] using hrj
  have hk : t.val k = 1 := by
    have he := t.property.2
    rw [Finset.sum_eq_single k (fun j _ hj => hother j hj) (by simp)] at he
    exact he
  apply Subtype.ext
  funext j
  by_cases hj : j = k
  · subst j
    simpa [_root_.stdSimplex.vertex,Pi.single_apply] using hk
  · simpa [_root_.stdSimplex.vertex,Pi.single_apply,Ne.symm hj,hj] using hother j hj

private theorem radii_at_vertex (k j : Fin 5) :
    realCoordinates (affine (_root_.stdSimplex.vertex k)) j = if j = k then 1 else 0 := by
  classical
  simp [realCoordinates,numerators,height,mass,bary_affine,_root_.stdSimplex.vertex,Pi.single_apply,eq_comm]

theorem dsOrderedChamber_at_anchor (b : Bool) (i : Fin 21) (s : Finset (Fin 5))
    (hs : dsRayExponent s (dsAnchorIndex i) = dsAnchorExponent i) :
    dsOrderedChamber b s (_root_.stdSimplex.vertex (dsAnchorIndex i)) = dsAnchorVertex i := by
  rw [chamber_rep,dsAnchorVertex]
  apply congrArg projPt
  funext j
  cases j using Fin.cases with
  | zero => simp [chamberVector,vertexVector]
  | succ j =>
    by_cases hj : j = dsAnchorIndex i
    · subst j
      simp [chamberVector,vertexVector,radii_at_vertex,hs,(orders i).2.2]
    · simp [chamberVector,vertexVector,radii_at_vertex,hj]

/-- This criterion also covers forbidden anchor phases, since ray exponents are one or two. -/
theorem dsOrderedChamber_mem_plane_iff (b : Bool) (i : Fin 21) (s : Finset (Fin 5)) (t : BarySimplex 4) :
    dsOrderedChamber b s t ∈ (yangYuPlane i).carrier ↔
      dsRayExponent s (dsAnchorIndex i) = dsAnchorExponent i ∧ t = _root_.stdSimplex.vertex (dsAnchorIndex i) := by
  constructor
  · intro h
    rw [chamber_rep] at h
    have hn : chamberVector b s t ≠ 0 := fun he => one_ne_zero (congrFun he 0)
    rw [PlaneData.carrier,projPt_mem_projectivized_iff hn,PlaneData.mem_range_iff] at h
    have he := h 0
    rw [(orders i).1,(orders i).2.1] at he
    change cubicRoot ^ (dsAnchorExponent i).val * 1 +
      (if b = true ∧ (dsAnchorIndex i).succ = 5 then cubicRoot else 1) *
      (-cubicRoot ^ (dsRayExponent s (dsAnchorIndex i)).val) *
      (realCoordinates (affine t) (dsAnchorIndex i) : ℂ) = 0 at he
    simp only [(orders i).2.2,and_false,if_false,one_mul,mul_one] at he
    have eqn : cubicRoot ^ (dsRayExponent s (dsAnchorIndex i)).val *
        (realCoordinates (affine t) (dsAnchorIndex i) : ℂ) = cubicRoot ^ (dsAnchorExponent i).val := by
      linear_combination -he
    have hr := congrArg norm eqn
    simp only [norm_mul,norm_pow,primitive_cubicRoot.norm'_eq_one (by decide),one_pow,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (radii_nonnegative t _)] at hr
    have hpow := eqn
    rw [hr] at hpow
    simp only [Complex.ofReal_one,mul_one] at hpow
    exact ⟨Fin.ext (primitive_cubicRoot.pow_inj (dsRayExponent s (dsAnchorIndex i)).isLt
      (dsAnchorExponent i).isLt hpow),radius_one_vertex t _ hr⟩
  · rintro ⟨hs,rfl⟩
    rw [dsOrderedChamber_at_anchor b i s hs]
    exact dsAnchorVertex_mem_plane i

/-- Each allowed anchor phase selects sixteen chambers in either ordered cycle. -/
theorem dsAnchor_incident_count (i : Fin 21) (h : dsAnchorExponent i ≠ 0) :
    ((Finset.univ : Finset (Finset (Fin 5))).filter
      (fun s => dsRayExponent s (dsAnchorIndex i) = dsAnchorExponent i)).card = 16 := by
  revert i
  decide

theorem dsOrderedChambers_inter_plane (b : Bool) (i : Fin 21) (h : dsAnchorExponent i ≠ 0) :
    (⋃ s : Finset (Fin 5), Set.range (dsOrderedChamber b s)) ∩ (yangYuPlane i).carrier =
      {dsAnchorVertex i} := by
  ext p
  constructor
  · rintro ⟨hp,hP⟩
    obtain ⟨s,t,rfl⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hs,rfl⟩ := (dsOrderedChamber_mem_plane_iff b i s t).mp hP
    exact dsOrderedChamber_at_anchor b i s hs
  · rintro rfl
    have hp : ((Finset.univ : Finset (Finset (Fin 5))).filter (fun s =>
        dsRayExponent s (dsAnchorIndex i) = dsAnchorExponent i)).Nonempty :=
      Finset.card_pos.mp (by rw [dsAnchor_incident_count i h]; decide)
    obtain ⟨s,hs⟩ := hp
    exact ⟨Set.mem_iUnion.mpr ⟨s,_,dsOrderedChamber_at_anchor b i s (Finset.mem_filter.mp hs).2⟩,
      dsAnchorVertex_mem_plane i⟩

/-- On either row, the anchor phase decides whether the supports are disjoint
or meet in the single explicitly calculated vertex. -/
theorem dsOrderedChambers_inter_plane_eq (b : Bool) (i : Fin 21) :
    (⋃ s : Finset (Fin 5), Set.range (dsOrderedChamber b s)) ∩ (yangYuPlane i).carrier =
      if dsAnchorExponent i = 0 then ∅ else {dsAnchorVertex i} := by
  by_cases he : dsAnchorExponent i = 0
  · rw [if_pos he, Set.eq_empty_iff_forall_notMem]
    rintro p ⟨hp,hP⟩
    obtain ⟨s,t,rfl⟩ := Set.mem_iUnion.mp hp
    have hs := ((dsOrderedChamber_mem_plane_iff b i s t).mp hP).1
    rw [he] at hs
    by_cases hm : dsAnchorIndex i ∈ s <;> simp [dsRayExponent,hm] at hs
  · rw [if_neg he]
    exact dsOrderedChambers_inter_plane b i he

/-- The numerical rows predict fifteen zero evaluations whose chamber support
does meet the plane. Their vanishing therefore requires a local degree calculation. -/
theorem ds_nonempty_zero_predictions_count :
    ((Finset.univ : Finset (Bool × Fin 21)).filter (fun p =>
      dsAnchorExponent p.2 ≠ 0 ∧ (if p.1 then dsRotatedRow p.2 else dsBaseRow p.2) = 0)).card = 15 := by
  decide

end
end OMA.FermatFourfold.Pham
