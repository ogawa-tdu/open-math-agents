import HodgeFermatPhamIntersectionSigns
import HodgeFermatPhamChamber
import HodgeFermatPlaneTransport

/-! Disjoint supports in the chart and ordering of Degtyarev–Shimada, §3. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains OMA.SegreProducts
noncomputable section

private def reindex : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective ![5,0,1,2,3,4] (by decide)

private def weight (rot : Bool) (j : Fin 6) : ℂ :=
  if j = 0 then 1 else if rot = true ∧ j = 5 then cubicRoot^2 else cubicRoot

private theorem unit_weight (b : Bool) (j : Fin 6) : ‖weight b j‖ = 1 := by
  simp only [weight]
  split <;> first | simp | split <;> simp [norm_pow,primitive_cubicRoot.norm'_eq_one (by decide)]

private theorem cube_weight (b : Bool) (j : Fin 6) : weight b j ^ 3 = 1 := by
  have hs : (cubicRoot^2)^3 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, primitive_cubicRoot.pow_eq_one, one_pow]
  by_cases h : j = 0 <;> by_cases k : b = true ∧ j = 5 <;>
    simp [weight,h,k,hs,primitive_cubicRoot.pow_eq_one]

private def orderedVector (b : Bool) (z : Fin 6 → ℂ) (j : Fin 6) :=
  weight b j * z (reindex j)

private def orderedMap (b : Bool) : C(HSpace 5, HSpace 5) :=
  ⟨fun x ij => (weight b ij.1 * star (weight b ij.2)) * x (reindex ij.1, reindex ij.2),
    continuous_pi fun _ => continuous_const.mul (continuous_apply _)⟩

private theorem ordered_rep (b : Bool) (z : Fin 6 → ℂ) :
    orderedMap b (projPt z) = projPt (orderedVector b z) := by
  have hu (j : Fin 6) : weight b j * star (weight b j) = 1 := by
    change weight b j * (starRingEnd ℂ) (weight b j) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unit_weight]; norm_num
  have h (j : Fin 6) : orderedVector b z j * star (orderedVector b z j) =
      z (reindex j) * star (z (reindex j)) := by
    calc
      _ = (weight b j * star (weight b j)) * (z (reindex j) * star (z (reindex j))) := by
        simp only [orderedVector,star_mul]; ring
      _ = _ := by rw [hu,one_mul]
  funext ij
  change _ * (_ / _) = _ / (∑ j, orderedVector b z j * star (orderedVector b z j))
  simp only [h, Equiv.sum_comp reindex (fun i => z i * star (z i))]
  simp only [orderedVector,star_mul,div_eq_mul_inv]
  ring

private theorem ordered_mem_cubic (b : Bool) : Set.MapsTo (orderedMap b) cubic cubic := by
  rintro _ ⟨z,hz,rfl,hF⟩
  refine ⟨orderedVector b z, ?_, (ordered_rep _ _).symm, ?_⟩
  · intro h
    apply hz
    funext i
    have hj : weight b (reindex.symm i) ≠ 0 := by
      intro he; simpa [he] using cube_weight b (reindex.symm i)
    exact (mul_eq_zero.mp (by simpa [orderedVector] using congrFun h (reindex.symm i) :
      weight b (reindex.symm i) * z i = 0)).resolve_left hj
  · simpa only [orderedVector,mul_pow,cube_weight,one_mul,
      Equiv.sum_comp reindex (fun i => z i ^ 3)] using hF

/-- The ordered affine Pham cycle in the chart anchored at coordinate zero.
The optional rotation multiplies coordinate five by one more cube root.
Complementing all five choices of phase changes the alternating sign. -/
def dsOrderedCycle (b : Bool) : fourCycles cubic :=
  -⟨pushAlong (orderedMap b) 4 chain,
    pushAlong_supported _ (ordered_mem_cubic b) _ cycle.property.1, by
      change boundary 3 (pushAlong (orderedMap b) 4 chain) = 0
      rw [pushAlong_boundary, boundary_chain,map_zero]⟩

def dsOrderedClass (b : Bool) := fourCycleClass cubic (dsOrderedCycle b)

def dsOrderedChamber (b : Bool) (s : Finset (Fin 5)) : Simplex 4 (HSpace 5) :=
  (orderedMap b).comp (chamber sᶜ)

/-- In the chart with anchor one, the unrotated rays have phases
`-ζ² = exp(πi/3)` outside the toggled set and `-ζ = exp(-πi/3)` inside. -/
theorem dsOrderedChamber_rep (b : Bool) (s : Finset (Fin 5)) (t : BarySimplex 4) :
    dsOrderedChamber b s t = projPt (Fin.cons 1 (fun j : Fin 5 =>
      (if b = true ∧ j.succ = 5 then cubicRoot else 1) *
      (if j ∈ s then -cubicRoot else -cubicRoot^2) * (realCoordinates (affine t) j : ℂ))) := by
  change orderedMap b (chamber sᶜ t) = _
  rw [chamber_coordinate_rep, ordered_rep, ← OMA.ProjectorCells.projector_scale (-1) (by norm_num)]
  congr 1
  funext k
  cases k using Fin.cases with
  | zero =>
    simp only [Pi.smul_apply,smul_eq_mul,Fin.cons_zero,orderedVector,
      show reindex 0 = Fin.last 5 from rfl, Fin.snoc_last, show weight b 0 = 1 by simp [weight]]
    norm_num
  | succ j =>
    have hj : reindex j.succ = j.castSucc := by fin_cases j <;> rfl
    simp only [Pi.smul_apply,smul_eq_mul,Fin.cons_succ,orderedVector,hj,Fin.snoc_castSucc]
    by_cases hm : j ∈ s <;> by_cases hb : b = true ∧ j.succ = 5 <;>
      simp [weight, phase, hm, hb, pow_two] <;> ring

theorem dsOrderedCycle_chain (b : Bool) : (dsOrderedCycle b).val =
    ∑ s : Finset (Fin 5), Finsupp.single (dsOrderedChamber b s) ((-1 : ℚ)^s.card) := by
  let e : Equiv.Perm (Finset (Fin 5)) := ⟨fun s => sᶜ, fun s => sᶜ, compl_compl, compl_compl⟩
  have hc : ∀ s : Finset (Fin 5), -((-1 : ℚ)^s.card) = (-1 : ℚ)^sᶜ.card := by decide
  change -(pushAlong _ 4 chain) = _
  rw [chain,map_sum,← Finset.sum_neg_distrib,← Equiv.sum_comp e (fun s : Finset (Fin 5) =>
    Finsupp.single (dsOrderedChamber b s) ((-1 : ℚ)^s.card))]
  apply Finset.sum_congr rfl
  intro s _
  rw [pushAlong_single, ← Finsupp.single_neg,hc]
  simp [e,dsOrderedChamber]

private theorem positive_ray_ne (r : ℝ) (hr : 0 ≤ r) (p : ℂ) (hp : ‖p‖ = 1) (hne : p ≠ 1) :
    p * (r : ℂ) ≠ 1 := by
  intro h
  have hu := congrArg norm h
  rw [norm_mul,hp,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,norm_one] at hu
  simp [hu,hne] at h

private theorem orders (i : Fin 21) :
    (yangYuCoordinates i).1 0 = 0 ∧ ∃ j : Fin 5, (yangYuCoordinates i).1 1 = j.succ ∧ j.succ ≠ 5 := by
  revert i; decide

theorem dsChamber_avoids_first_pair (b : Bool) (i : Fin 21) (h : (yangYuCoordinates i).2 0 = 0)
    (s : Finset (Fin 5)) (t : BarySimplex 4) : orderedMap b (chamber s t) ∉ (yangYuPlane i).carrier := by
  obtain ⟨ha,j,hj,h₅⟩ := orders i
  let r := realCoordinates (affine t)
  let v : Fin 6 → ℂ := Fin.snoc (fun k => phase s k * (r k : ℂ)) (-1)
  have hrep := chamber_coordinate_rep s t
  change chamber s t = projPt v at hrep
  rw [hrep,ordered_rep]
  have hzero : orderedVector b v 0 = -1 := by
    change weight b 0 * v (Fin.last 5) = -1
    rw [show weight b 0 = 1 by simp [weight],one_mul]
    exact Fin.snoc_last ..
  have hne : orderedVector b v ≠ 0 := fun hz => by simp [hz] at hzero
  rw [PlaneData.carrier,projPt_mem_projectivized_iff hne,PlaneData.mem_range_iff]
  intro he
  have eqn := he 0
  change cubicRoot ^ ((yangYuCoordinates i).2 0).val * orderedVector b v ((yangYuCoordinates i).1 0) +
    orderedVector b v ((yangYuCoordinates i).1 1) = 0 at eqn
  have hreindex : reindex j.succ = j.castSucc := by fin_cases j <;> rfl
  rw [h,ha,hj,hzero] at eqn
  simp only [Fin.val_zero,pow_zero,one_mul,orderedVector, weight,Fin.succ_ne_zero,
    h₅, and_false,if_false,hreindex,v,Fin.snoc_castSucc] at eqn
  have hr : 0 ≤ r j := mul_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos (mass_pos _) _).le) (sq_nonneg _)
  have hp : ‖cubicRoot * phase s j‖ = 1 := by
    by_cases hj : j ∈ s <;> simp [phase,hj,primitive_cubicRoot.norm'_eq_one (by decide)]
  have hphase : cubicRoot * phase s j ≠ 1 := by
    unfold phase
    split
    · simpa [pow_two] using StandardPlane.square_ne_one
    · simpa using primitive_cubicRoot.ne_one (by decide)
  apply positive_ray_ne (r j) hr _ hp hphase
  linear_combination eqn

private theorem intersection_away (P : PlaneData) (x : FourHomology (cubic \ P.carrier)) :
    P.intersectionFunctional (includeFourHomology Set.sdiff_subset x) = 0 := by
  let A := cubic \ P.carrier
  let B := cubic \ StandardPlane.standard.carrier
  let i : C(A,cubic) := ContinuousMap.inclusion Set.sdiff_subset
  let j : C(B,cubic) := ContinuousMap.inclusion Set.sdiff_subset
  let f : C(A,B) := ⟨fun z => ⟨(PlaneTransport.normalizeCubic P (i z)).val,
    (PlaneTransport.normalizeCubic P (i z)).property,
    fun h => z.property.2 ((PlaneTransport.normalize_mem_standard P _).mp h)⟩,
    (continuous_subtype_val.comp ((PlaneTransport.normalizeCubic P).continuous.comp i.continuous)).subtype_mk _⟩
  change StandardPlane.intersection (moveFourHomology _ _) = _
  rw [← moveFourHomology_inclusion, moveFourHomology_comp]
  change StandardPlane.intersection (moveFourHomology (j.comp f) x) = 0
  rw [← moveFourHomology_comp, show moveFourHomology j _ = _ from moveFourHomology_inclusion _ _]
  exact StandardPlane.intersection_disjoint Set.sdiff_subset Set.disjoint_sdiff_left _

/-- Genuine geometric zeros on the two ordered cycles for every forbidden anchor phase. -/
theorem dsOrdered_intersection_zero (b : Bool) (i : Fin 21) (h : (yangYuCoordinates i).2 0 = 0) :
    (yangYuPlane i).intersectionFunctional (dsOrderedClass b) = 0 := by
  let A := cubic \ (yangYuPlane i).carrier
  have hs : ChainIn A (dsOrderedCycle b).val := by
    change -(pushAlong _ 4 chain) ∈ chainsIn A 4
    apply Submodule.neg_mem
    rw [chain,map_sum]
    apply Submodule.sum_mem
    intro s _
    rw [pushAlong_single]
    have hu := unitChain_in ((orderedMap b).comp (chamber s)) (X := A) fun t =>
      ⟨ordered_mem_cubic b (chamber_mem_cubic _ _),dsChamber_avoids_first_pair b i h s t⟩
    simpa [unitChain,Finsupp.smul_single] using (chainsIn A 4).smul_mem ((-1 : ℚ)^s.card) hu
  let c : fourCycles A := ⟨(dsOrderedCycle b).val,hs,(dsOrderedCycle b).property.2⟩
  exact intersection_away _ (fourCycleClass A c)

theorem ds_anchor_zero_columns (i : Fin 21) :
    (yangYuCoordinates i).2 0 = 0 ↔ i ∈ ({7,9,12,17,18,19,20} : Finset (Fin 21)) := by
  revert i; decide

theorem ds_anchor_rows_agree (i : Fin 21) (hi : i ∈ ({7,9,12,17,18,19,20} : Finset (Fin 21))) :
    (yangYuPlane i).intersectionFunctional (dsOrderedClass false) = (dsBaseRow i : ℚ) ∧
    (yangYuPlane i).intersectionFunctional (dsOrderedClass true) = (dsRotatedRow i : ℚ) := by
  have hr : ∀ j : Fin 21, (yangYuCoordinates j).2 0 = 0 →
      dsBaseRow j = 0 ∧ dsRotatedRow j = 0 := by decide
  have he := (ds_anchor_zero_columns i).mpr hi
  obtain ⟨h₁,h₂⟩ := hr i he
  simp [dsOrdered_intersection_zero _ _ he,h₁,h₂]

end
end OMA.FermatFourfold.Pham
