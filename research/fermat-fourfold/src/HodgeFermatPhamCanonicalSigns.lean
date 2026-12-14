import HodgeFermatPhamCompleteRows

/-! Intersections of the ordered Pham cycle with all 27 phase choices
on the ordered coordinate pairs of the first Yang–Yu plane. -/
namespace OMA.FermatFourfold.Pham.CanonicalSigns

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains OMA.SegreProducts
open PlaneTransport StandardPlane

noncomputable section

def plane (e : Fin 3 → Fin 3) : PlaneData where
  order := (yangYuPlane 0).order
  phase r := cubicRoot ^ (e r).val
  cube_one r := by rw [← pow_mul,Nat.mul_comm,pow_mul,primitive_cubicRoot.pow_eq_one,one_pow]

def sign (a : Fin 3) : ℤ := if a = 2 then 1 else if a = 1 then -1 else 0

private def value (e : Fin 3 → Fin 3) := (plane e).intersectionFunctional (dsOrderedClass false)

private def axis : Fin 3 → Fin 5 := ![3,2,4]

private def step (e : Fin 3 → Fin 3) (r : Fin 3) := Function.update e r (e r - 1)

private abbrev slot := (yangYuCoordinates 0).1
private abbrev block := RowTransport.block
private def phaseExp (e : Fin 3 → Fin 3) (j : Fin 6) : ℕ :=
  if j.val % 2 = 0 then (e (block j)).val else 0
private def pairExp (r k : Fin 3) : ℕ := if k = r then 1 else 0
private def rotExp (r : Fin 3) (j : Fin 6) : ℕ := if j = (axis r).succ then 1 else 0

private theorem exponents (e : Fin 3 → Fin 3) (r : Fin 3) (j : Fin 6) :
    (phaseExp e j + rotExp r (slot j)) % 3 =
      (pairExp r (block j) + phaseExp (step e r) j) % 3 := by
  revert e r j
  decide

private theorem normalize_at (e : Fin 3 → Fin 3) (v : Vec) (j : Fin 6) :
    normalizeVector (plane e) v j = cubicRoot ^ phaseExp e j * v (slot j) := by
  fin_cases j <;> rfl

private theorem scaled_ne (a : Fin 6 → ℕ) {v : Vec} (hv : v ≠ 0) :
    (fun j => cubicRoot ^ a j * v j) ≠ 0 := by
  intro h
  apply hv
  funext j
  exact (mul_eq_zero.mp (congrFun h j)).resolve_left
    (pow_ne_zero _ (primitive_cubicRoot.ne_zero (by decide)))

private theorem normalize_ne (e : Fin 3 → Fin 3) {v : Vec} (hv : v ≠ 0) :
    normalizeVector (plane e) v ≠ 0 := by
  intro h
  apply hv
  funext j
  obtain ⟨j,rfl⟩ := (plane e).order.surjective j
  have hh := congrFun h j
  rw [normalize_at] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (primitive_cubicRoot.ne_zero (by decide)))

private theorem pow_mod (n : ℕ) : cubicRoot ^ (n % 3) = cubicRoot ^ n := by
  conv => rhs; rw [← Nat.mod_add_div n 3,pow_add,pow_mul,primitive_cubicRoot.pow_eq_one,one_pow,mul_one]

/-- Rotating the second coordinate of a pair decreases the exponent in its
plane equation when the intersection functional is evaluated on the source. -/
private theorem rotation (e : Fin 3 → Fin 3) (r : Fin 3) (x : FourHomology cubic) :
    (plane e).intersectionFunctional (moveFourHomology (AxisRotation.rotate (axis r)) x) =
      (plane (step e r)).intersectionFunctional x := by
  simp only [PlaneData.intersectionFunctional,LinearMap.comp_apply,moveFourHomology_comp]
  let w := fun k => cubicRoot ^ pairExp r k
  refine Covariance.compare w (fun k => ?_) (fun _ => false) _ _ ?_ x
  · change (cubicRoot ^ _) ^ 3 = 1
    rw [← pow_mul,Nat.mul_comm,pow_mul,primitive_cubicRoot.pow_eq_one,one_pow]
  intro y
  obtain ⟨v,hv,he,_⟩ := y.property
  let u := fun j => cubicRoot ^ rotExp r j * v j
  have hr : (AxisRotation.rotate (axis r) y).val = projPt u := by
    rw [AxisRotation.rotate_rep _ y he]
    apply congrArg projPt
    funext j
    by_cases h : j = (axis r).succ <;> simp [u,rotExp,h]
  refine ⟨_,normalize_ne _ hv,(normalize_rep _ _ hv he).symm,?_⟩
  rw [ContinuousMap.comp_apply,normalize_rep _ _ (scaled_ne _ hv) hr.symm]
  apply congrArg projPt
  funext j
  rw [show Covariance.withinPair (fun _ => false) j = j by fin_cases j <;> rfl,
    normalize_at,normalize_at]
  change cubicRoot ^ phaseExp e j * (cubicRoot ^ rotExp r (slot j) * v (slot j)) =
    cubicRoot ^ pairExp r (block j) * (cubicRoot ^ phaseExp (step e r) j * v (slot j))
  rw [← mul_assoc,← pow_add,← mul_assoc,← pow_add,← pow_mod (phaseExp e j + _),
    exponents,pow_mod]

private theorem anchor_away (e : Fin 3 → Fin 3) (he : e 0 = 0)
    (s : Finset (Fin 5)) (t : BarySimplex 4) : dsOrderedChamber false s t ∉ (plane e).carrier := by
  rw [dsOrderedChamber_false_rep,PlaneData.carrier,projPt_mem_projectivized_iff
    (show positiveVector s t ≠ 0 from fun h => one_ne_zero (congrFun h 0)),PlaneData.mem_range_iff]
  intro h
  have eqn := h 0
  let r := realCoordinates (affine t) 3
  change cubicRoot ^ (e 0).val * 1 + positivePhase s 3 * (r : ℂ) = 0 at eqn
  rw [he,Fin.val_zero,pow_zero,mul_one] at eqn
  have hr : 0 ≤ r := mul_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos (mass_pos _) _).le) (sq_nonneg _)
  have hn : ‖positivePhase s 3‖ = 1 := by
    by_cases hm : 3 ∈ s <;> simp [positivePhase,hm,norm_pow,primitive_cubicRoot.norm'_eq_one (by decide)]
  have hp : positivePhase s 3 * (r : ℂ) = -1 := by linear_combination eqn
  have hu := congrArg norm hp
  simp only [norm_mul,hn,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,norm_neg,norm_one] at hu
  by_cases hm : 3 ∈ s
  · exact (primitive_cubicRoot.ne_one (by decide)) (by simpa [positivePhase,hm,hu] using hp)
  · exact StandardPlane.square_ne_one (by simpa [positivePhase,hm,hu] using hp)

private theorem zero_anchor (e : Fin 3 → Fin 3) (h : e 0 = 0) : value e = 0 := by
  let A := cubic \ (plane e).carrier
  have hc : ChainIn A (dsOrderedCycle false).val := by
    change (dsOrderedCycle false).val ∈ chainsIn A 4
    rw [dsOrderedCycle_chain]
    apply Submodule.sum_mem
    intro s _
    have hs := unitChain_in (dsOrderedChamber false s) (X := A) fun t =>
      ⟨positiveChamber_mem_cubic s t,anchor_away e h s t⟩
    simpa [OMA.SegreProducts.unitChain,Finsupp.smul_single] using
      (chainsIn A 4).smul_mem ((-1 : ℚ)^s.card) hs
  let c : fourCycles A := ⟨(dsOrderedCycle false).val,hc,(dsOrderedCycle false).property.2⟩
  exact (plane e).intersectionFunctional_away (fourCycleClass A c)

private theorem zero_at (e : Fin 3 → Fin 3) (r : Fin 3) (h : e r = 0) : value e = 0 := by
  by_cases hr : r = 0
  · exact zero_anchor e (hr ▸ h)
  have slots : ∀ k : Fin 3, k ≠ 0 → ∃ s t : Fin 5,
      slot (firstSlot k) = s.succ ∧ slot (secondSlot k) = t.succ ∧ s ≠ t := by decide
  obtain ⟨s,t,hs,ht,hst⟩ := slots r hr
  have hz := RowSwap.compatible_swap_neg false (plane e) r s t hs ht hst
    (by simp [plane,h,RowRotation.weight])
  have eqn := SwapPlane.intersection_invariant (plane e) r (dsOrderedClass false)
  rw [hz,map_neg] at eqn
  unfold value
  linarith

private theorem phase_coordinate (e : Fin 3 → Fin 3) (r : Fin 3) :
    value e = (sign (e r) : ℚ) * value (Function.update e r 2) := by
  let u := fun a : Fin 3 => Function.update e r a
  have hs (a : Fin 3) : step (u a) r = u (a-1) := by
    funext j
    by_cases h : j = r <;> simp [step,u,h]
  have hz : value (u 0) = 0 := zero_at _ r (by simp [u])
  have hn := congrArg (plane (u 0)).intersectionFunctional (AxisRotation.norm_base (axis r))
  simp only [map_add,map_zero,rotation,hs] at hn
  change value (u 0) + value (u 2) + value (u 1) = 0 at hn
  rw [hz,zero_add] at hn
  have each : ∀ a : Fin 3, value (u a) = (sign a : ℚ) * value (u 2) := by
    intro a
    fin_cases a
    · exact hz.trans (zero_mul _).symm
    · change value (u 1) = (-1 : ℚ) * value (u 2)
      linarith
    · exact (one_mul _).symm
  have self : u (e r) = e := Function.update_eq_self r e
  simpa only [self] using each (e r)

/-- The three independent phase factors give all 27 intersection numbers. -/
theorem evaluation (e : Fin 3 → Fin 3) :
    (plane e).intersectionFunctional (dsOrderedClass false) =
      ((sign (e 0) * sign (e 1) * sign (e 2) : ℤ) : ℚ) := by
  let u := Function.update e 0 2
  let v := Function.update u 1 2
  have all_two : Function.update v 2 2 = fun _ => 2 := by
    funext j
    fin_cases j <;> simp [u,v]
  have base : value (fun _ => 2) = 1 := by
    exact PlaneCalibration.ds_first_intersection_one
  have h₁ := phase_coordinate e 0
  have h₂ := phase_coordinate u 1
  have h₃ := phase_coordinate v 2
  rw [all_two,base,mul_one] at h₃
  change value v = (sign (e 2) : ℚ) at h₃
  change value u = (sign (e 1) : ℚ) * value v at h₂
  change value e = (sign (e 0) : ℚ) * value u at h₁
  change value e = _
  rw [h₁,h₂,h₃,Int.cast_mul,Int.cast_mul,mul_assoc]

end
end OMA.FermatFourfold.Pham.CanonicalSigns
