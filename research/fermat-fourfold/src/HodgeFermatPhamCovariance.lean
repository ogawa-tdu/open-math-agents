import HodgeFermatPlaneFunctionalSupport

/-! Covariance of the normalized plane intersection under pairwise coordinate
permutations and common rotations of each of the three pairs. -/
namespace OMA.FermatFourfold.Pham.Covariance
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles PlaneTransport StandardPlane
noncomputable section

private def block : Fin 6 → Fin 3 := ![0,0,1,1,2,2]
private def mate : Fin 6 → Fin 6 := ![1,0,3,2,5,4]
private def exchange (flip : Fin 3 → Bool) (i : Fin 6) := if flip (block i) then mate i else i

private theorem exchange_twice (flip : Fin 3 → Bool) (i : Fin 6) :
    exchange flip (exchange flip i) = i := by
  have hb : ∀ j, block (mate j) = block j := by decide
  have hm : ∀ j, mate (mate j) = j := by decide
  cases hf : flip (block i) <;> simp [exchange,hf,hb,hm]

def withinPair (flip : Fin 3 → Bool) : Equiv.Perm (Fin 6) :=
  ⟨exchange flip,exchange flip,exchange_twice flip,exchange_twice flip⟩

def commonWeight (w : Fin 3 → ℂ) (j : Fin 6) : ℂ := w (block j)

@[simp] theorem commonWeight_first (w : Fin 3 → ℂ) (r : Fin 3) :
    commonWeight w (firstSlot r) = w r := by fin_cases r <;> rfl
@[simp] theorem commonWeight_second (w : Fin 3 → ℂ) (r : Fin 3) :
    commonWeight w (secondSlot r) = w r := by fin_cases r <;> rfl

@[simp] theorem withinPair_first (flip : Fin 3 → Bool) (r : Fin 3) :
    withinPair flip (firstSlot r) = if flip r then secondSlot r else firstSlot r := by
  fin_cases r <;> rfl
@[simp] theorem withinPair_second (flip : Fin 3 → Bool) (r : Fin 3) :
    withinPair flip (secondSlot r) = if flip r then firstSlot r else secondSlot r := by
  fin_cases r <;> rfl

private def presentation (flip : Fin 3 → Bool) : PlaneData where
  order := withinPair flip
  phase _ := 1
  cube_one _ := one_pow _

private theorem presentation_carrier (flip : Fin 3 → Bool) : (presentation flip).carrier = standard.carrier := by
  apply congrArg projectivized
  ext v
  rw [PlaneData.mem_range_iff,PlaneData.mem_range_iff]
  apply forall_congr'
  intro r
  change 1 * v (withinPair flip (firstSlot r)) + v (withinPair flip (secondSlot r)) = 0 ↔
    1 * v (firstSlot r) + v (secondSlot r) = 0
  cases h : flip r <;> simp [h,add_comm]

private theorem perm_ne (flip : Fin 3 → Bool) {v : Vec} (hv : v ≠ 0) :
    (fun j => v (withinPair flip j)) ≠ 0 := by
  intro h
  apply hv
  funext j
  obtain ⟨k,rfl⟩ := (withinPair flip).surjective j
  exact congrFun h k

private theorem perm_rep (flip : Fin 3 → Bool) (x : cubic) {v : Vec} (hv : v ≠ 0) (he : projPt v = x.val) :
    (normalizeCubic (presentation flip) x).val = projPt (fun j => v (withinPair flip j)) := by
  rw [normalize_rep _ _ hv he]
  apply congrArg projPt
  funext j
  fin_cases j <;> exact one_mul _

private theorem weight_nonzero (w : Fin 3 → ℂ) (hw : ∀ r, w r ^ 3 = 1) (r : Fin 3) : w r ≠ 0 := by
  intro e
  simpa [e] using hw r

private theorem weight_unit (w : Fin 3 → ℂ) (hw : ∀ r, w r ^ 3 = 1) (r : Fin 3) : w r * star (w r) = 1 := by
  have hn := congrArg norm (hw r)
  simp only [norm_pow,norm_one] at hn
  have eqn : (‖w r‖-1)*(‖w r‖^2+‖w r‖+1) = 0 := by nlinarith
  have hm := sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_right (by positivity))
  change w r * (starRingEnd ℂ) (w r) = 1
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,hm]

private def diagonalAmbient (w : Fin 3 → ℂ) : C(HSpace 5,HSpace 5) :=
  ⟨fun x p => (commonWeight w p.1 * star (commonWeight w p.2)) * x p,
    continuous_pi fun j => continuous_const.mul (continuous_apply j)⟩

private def scale (w : Fin 3 → ℂ) (v : Vec) (j : Fin 6) := commonWeight w j * v j

private theorem diagonal_rep (w : Fin 3 → ℂ) (hw : ∀ r, w r ^ 3 = 1) (v : Vec) :
    diagonalAmbient w (projPt v) = projPt (scale w v) := by
  have hs : ∑ j, scale w v j * star (scale w v j) = ∑ j, v j * star (v j) := by
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = (w (block j) * star (w (block j))) * (v j * star (v j)) := by
        simp only [scale,commonWeight,star_mul]; ring
      _ = _ := by rw [weight_unit w hw,one_mul]
  funext p
  change _ * (v p.1 * star (v p.2) / _) = _ / _
  rw [hs]
  simp only [scale,star_mul,div_eq_mul_inv]
  ring

private theorem scale_ne (w : Fin 3 → ℂ) (hw : ∀ r, w r ^ 3 = 1) {v : Vec} (hv : v ≠ 0) :
    scale w v ≠ 0 := by
  intro h
  apply hv
  funext j
  exact (mul_eq_zero.mp (congrFun h j)).resolve_left (weight_nonzero w hw (block j))

private def diagonal (w : Fin 3 → ℂ) (hw : ∀ r, w r ^ 3 = 1) : C(cubic,cubic) where
  toFun x := ⟨diagonalAmbient w x.val, by
    obtain ⟨v,hv,he,hc⟩ := x.property
    refine ⟨scale w v,scale_ne w hw hv,by rw [← he,diagonal_rep w hw],?_⟩
    simpa only [scale,mul_pow,commonWeight,hw,one_mul] using hc⟩
  continuous_toFun := ((diagonalAmbient w).continuous.comp continuous_subtype_val).subtype_mk _

private theorem diagonal_three (w : Fin 3 → ℂ) (hw : ∀ r, w r ^ 3 = 1) :
    (diagonal w hw).comp ((diagonal w hw).comp (diagonal w hw)) = ContinuousMap.id _ := by
  ext x : 1
  apply Subtype.ext
  funext p
  let a := commonWeight w p.1
  let b := commonWeight w p.2
  have hs : (star b) ^ 3 = 1 := by
    change (star (w (block p.2))) ^ 3 = (1 : ℂ)
    simpa only [star_pow,star_one] using congrArg star (hw (block p.2))
  change (a * star b) * ((a * star b) * ((a * star b) * x.val p)) = x.val p
  calc
    _ = a^3 * (star b)^3 * x.val p := by ring
    _ = _ := by rw [show a ^ 3 = 1 from hw _,hs,one_mul,one_mul]

private theorem scale_mem (w : Fin 3 → ℂ) (hw : ∀ r, w r ^ 3 = 1) (v : Vec) :
    scale w v ∈ standard.embedding.toLinearMap.range ↔ v ∈ standard.embedding.toLinearMap.range := by
  rw [PlaneData.mem_range_iff,PlaneData.mem_range_iff]
  apply forall_congr'
  intro r
  change 1 * scale w v (firstSlot r) + scale w v (secondSlot r) = 0 ↔
    1 * v (firstSlot r) + v (secondSlot r) = 0
  simp [scale,← mul_add,weight_nonzero w hw]

private theorem diagonal_plane (w : Fin 3 → ℂ) (hw : ∀ r, w r ^ 3 = 1) (x : cubic) :
    (diagonal w hw x).val ∈ standard.carrier ↔ x.val ∈ standard.carrier := by
  obtain ⟨v,hv,he,_⟩ := x.property
  change diagonalAmbient w x.val ∈ standard.carrier ↔ _
  rw [← he,diagonal_rep w hw,PlaneData.carrier,projPt_mem_projectivized_iff (scale_ne w hw hv),
    projPt_mem_projectivized_iff hv,scale_mem w hw]

private theorem diagonal_invariant (w : Fin 3 → ℂ) (hw : ∀ r, w r ^ 3 = 1) (x : FourHomology cubic) :
    intersection (moveFourHomology (diagonal w hw) x) = intersection x := by
  let f := diagonal w hw
  let G := moveFourHomology f
  let A := cubic \ standard.carrier
  let i := ContinuousMap.inclusion (Set.sdiff_subset : A ⊆ cubic)
  let off : C(A,A) := ⟨fun z => ⟨(f (i z)).val,(f (i z)).property, fun h =>
    z.property.2 ((diagonal_plane w hw _).mp h)⟩,
    (continuous_subtype_val.comp (f.continuous.comp i.continuous)).subtype_mk _⟩
  have hI (a : FourHomology A) : intersection (includeFourHomology Set.sdiff_subset a) = 0 :=
    intersection_disjoint Set.sdiff_subset Set.disjoint_sdiff_left a
  have hJ (a : FourHomology A) : (intersection.comp G) (includeFourHomology Set.sdiff_subset a) = 0 := by
    change intersection (moveFourHomology f _) = 0
    rw [← moveFourHomology_inclusion,moveFourHomology_comp]
    change intersection (moveFourHomology (i.comp off) a) = 0
    rw [← moveFourHomology_comp,show moveFourHomology i _ = _ from moveFourHomology_inclusion _ _]
    exact hI _
  let c := intersection (G (yangYuClass 20))
  have h (z : FourHomology cubic) : intersection (G z) = c * intersection z :=
    StandardPlaneNormal.supportedEvaluation_proportional intersection (intersection.comp G)
      (yangYuClass 20) hI hJ intersection_last z
  have hthree (z : FourHomology cubic) : G (G (G z)) = z := by
    change moveFourHomology f (moveFourHomology f (moveFourHomology f z)) = z
    rw [moveFourHomology_comp,moveFourHomology_comp]
    change moveFourHomology ((diagonal w hw).comp ((diagonal w hw).comp (diagonal w hw))) z = z
    rw [diagonal_three,moveFourHomology_id]
  have hc : c ^ 3 = 1 := calc
    c ^ 3 = c * (c * (c * intersection (yangYuClass 20))) := by rw [intersection_last]; ring
    _ = intersection (G (G (G (yangYuClass 20)))) := by rw [h,h,h]
    _ = 1 := by rw [hthree,intersection_last]
  have hprod : (c-1)*(c^2+c+1) = 0 := by linear_combination hc
  have hpos : 0 < c^2+c+1 := by nlinarith [sq_nonneg (c+(1:ℚ)/2)]
  have h1 : c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpos.ne')
  simpa [h1] using h x

/-- If the two maps differ on representatives by a swap in any subset of
the pairs and a common cube-root weight on each pair, they induce the same
standard plane intersection on the entire official fourth homology. -/
theorem compare (w : Fin 3 → ℂ) (hw : ∀ r, w r ^ 3 = 1) (flip : Fin 3 → Bool) (f g : C(cubic,cubic))
    (hfg : ∀ x : cubic, ∃ v : Vec, v ≠ 0 ∧ projPt v = (g x).val ∧
      (f x).val = projPt (fun j => commonWeight w j * v (withinPair flip j))) (x : FourHomology cubic) :
    intersection (moveFourHomology f x) = intersection (moveFourHomology g x) := by
  let p := normalizeCubic (presentation flip)
  have he : f = (diagonal w hw).comp (p.comp g) := by
    ext y : 1
    apply Subtype.ext
    obtain ⟨v,hv,hr,hf⟩ := hfg y
    change (f y).val = diagonalAmbient w (p (g y)).val
    rw [perm_rep flip (g y) hv hr,diagonal_rep w hw]
    exact hf
  rw [he,← moveFourHomology_comp,diagonal_invariant,← moveFourHomology_comp]
  exact LinearMap.congr_fun ((presentation flip).intersectionFunctional_eq_standard_of_carrier
    (presentation_carrier flip)) _

end
end OMA.FermatFourfold.Pham.Covariance
