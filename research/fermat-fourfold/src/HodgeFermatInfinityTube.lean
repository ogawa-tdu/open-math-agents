import HodgeFermatInfinityAction

/-! A rotation of the last coordinate extends along a neighborhood of the
divisor at infinity by adjusting the other five coordinates by continuous
cube roots. The correction factors are functions of projector entries. -/
namespace OMA.FermatFourfold.Pham.Infinity.Tube

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.ProjectorCells
open Topology
noncomputable section

private abbrev L := Fin.last 5
private def den (x : HSpace 5) := ∑ i : Fin 5, x (i.castSucc,i.castSucc)^3
private def num (i : Fin 5) (x : HSpace 5) := x (L,i.castSucc)^3

private theorem den_cont : Continuous den :=
  continuous_finsetSum _ fun i _ => (continuous_apply (i.castSucc,i.castSucc)).pow 3
private theorem num_cont (i : Fin 5) : Continuous (num i) :=
  (continuous_apply (L,i.castSucc)).pow 3

def neighborhood : Set (HSpace 5) := {x | x ∈ cubic ∧ ∀ i, 2*‖num i x‖ < ‖den x‖}

theorem subset_cubic : neighborhood ⊆ cubic := fun _ hx => hx.1

theorem open_in_cubic : IsOpen ((Subtype.val : cubic → HSpace 5) ⁻¹' neighborhood) := by
  have he : (Subtype.val : cubic → HSpace 5) ⁻¹' neighborhood =
      ⋂ i : Fin 5, {x : cubic | 2*‖num i x.val‖ < ‖den x.val‖} := by
    ext x
    simp only [Set.mem_preimage,neighborhood,Set.mem_ofPred_eq,x.property,true_and,Set.mem_iInter]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt (continuous_const.mul (((num_cont i).comp continuous_subtype_val).norm))
    ((den_cont.comp continuous_subtype_val).norm)

private theorem proj_den_ne (u : Fin 6 → ℂ) (hu : u ≠ 0) (hx : projPt u ∈ cubic) :
    den (projPt u) ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 5, u i.castSucc ≠ 0 := by
    by_contra! h
    exact firstFive_ne u hu hx (funext h)
  have pos : 0 < ∑ j : Fin 5, Complex.normSq (u j.castSucc)^3 :=
    Finset.sum_pos' (fun j _ => pow_nonneg (Complex.normSq_nonneg _) 3)
      ⟨i,Finset.mem_univ _,pow_pos (Complex.normSq_pos.mpr hi) _⟩
  have pos' : 0 < ∑ j, Complex.normSq (u j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
      ⟨i.castSucc,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩
  simp only [den,projPt,div_pow,← Finset.sum_div,Complex.star_def,Complex.mul_conj,
    ← Complex.ofReal_pow,← Complex.ofReal_sum]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne') (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ pos'.ne'))

private theorem rep_affine (u : Fin 6 → ℂ) (hu : u ≠ 0) (hx : projPt u ∈ cubic) (hl : u L ≠ 0) :
    projPt u ∈ lastChart := by
  refine ⟨hx,⟨u,hu,rfl⟩,?_⟩
  rintro ⟨w,hw,he,hzero⟩
  obtain ⟨c,hc⟩ := scalar_multiple_of_projPt_eq hw he.symm
  exact hl (by rw [hc,Pi.smul_apply,hzero,smul_zero])

theorem contains_infinity {x : HSpace 5} (hx : x ∈ cubic) (ho : x ∉ lastChart) : x ∈ neighborhood := by
  obtain ⟨u,hu,he,hF⟩ := hx
  obtain rfl := he
  have hc : projPt u ∈ cubic := ⟨u,hu,rfl,hF⟩
  have hl : u L = 0 := by by_contra hn; exact ho (rep_affine u hu hc hn)
  refine ⟨hc,fun i => ?_⟩
  simpa [num,projPt,hl] using (norm_pos_iff.mpr (proj_den_ne u hu hc))

private def angle (t : unitInterval) : ℂ := Complex.exp (((t.val* (4*Real.pi/3) : ℝ) : ℂ)*Complex.I)

private theorem angle_norm (t : unitInterval) : ‖angle t‖ = 1 := by
  simp [angle,Complex.norm_exp]

private theorem angle_zero : angle 0 = 1 := by simp [angle]

private theorem angle_one : angle 1 = cubicRoot^2 := by
  rw [angle,cubicRoot,show (2:ℕ) = 1+1 by decide,pow_succ,pow_one,← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem angle_one_cube : angle 1 ^ 3 = 1 := by
  rw [angle_one,show (cubicRoot^2)^3 = (cubicRoot^3)^2 by ring,primitive_cubicRoot.pow_eq_one,one_pow]

private theorem den_ne (x : neighborhood) : den x.val ≠ 0 := by
  have h := x.property.2 0
  exact norm_pos_iff.mp (lt_of_le_of_lt (mul_nonneg (by norm_num) (norm_nonneg _)) h)

private def q (x : neighborhood) (i : Fin 5) := num i x.val / den x.val
private def factor (t : unitInterval) (x : neighborhood) (i : Fin 5) :=
  1 + (1-angle t^3)*q x i

private theorem factor_re (t : unitInterval) (x : neighborhood) (i : Fin 5) : 0 < (factor t x i).re := by
  have hq : ‖q x i‖ < 1/2 := by
    rw [q,norm_div,div_lt_iff₀ (norm_pos_iff.mpr (den_ne x))]
    linarith [x.property.2 i]
  have ha : ‖1 - angle t^3‖ ≤ 2 := by
    calc
      _ ≤ ‖(1:ℂ)‖ + ‖angle t^3‖ := norm_sub_le _ _
      _ = _ := by rw [norm_one,norm_pow,angle_norm,one_pow]; norm_num
  have hm : ‖(1-angle t^3)*q x i‖ < 1 := by
    rw [norm_mul]
    nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (q x i))]
  have hr := Complex.abs_re_le_norm ((1-angle t^3)*q x i)
  simp only [factor,Complex.add_re,Complex.one_re]
  linarith [neg_le_abs ((1-angle t^3)*q x i).re]

private def multiplier (t : unitInterval) (x : neighborhood) : Fin 6 → ℂ :=
  Fin.snoc (fun i => (factor t x i) ^ ((3:ℂ)⁻¹)) (angle t)

private theorem multiplier_cube (t : unitInterval) (x : neighborhood) (i : Fin 5) :
    multiplier t x i.castSucc ^ 3 = factor t x i := by
  simp only [multiplier,Fin.snoc_castSucc]
  exact Complex.cpow_nat_inv_pow _ (by decide : (3:ℕ) ≠ 0)

private theorem multiplier_ne (t : unitInterval) (x : neighborhood) (i : Fin 6) : multiplier t x i ≠ 0 := by
  induction i using Fin.lastCases with
  | last => simp only [multiplier,Fin.snoc_last]; exact Complex.exp_ne_zero _
  | cast i =>
    intro hz
    have h := multiplier_cube t x i
    simp only [hz,zero_pow (by decide : 3 ≠ 0)] at h
    have hr := factor_re t x i
    simp [← h] at hr

private theorem multiplier_cont (i : Fin 6) :
    Continuous fun p : unitInterval × neighborhood => multiplier p.1 p.2 i := by
  induction i using Fin.lastCases with
  | last => simp only [multiplier,Fin.snoc_last,angle]; fun_prop
  | cast i =>
    simp only [multiplier,Fin.snoc_castSucc]
    have hq : Continuous fun p : unitInterval × neighborhood => q p.2 i := by
      apply Continuous.div
      · exact (num_cont i).comp (continuous_subtype_val.comp continuous_snd)
      · exact den_cont.comp (continuous_subtype_val.comp continuous_snd)
      · exact fun p => den_ne p.2
    have hf : Continuous fun p : unitInterval × neighborhood => factor p.1 p.2 i := by
      unfold factor angle
      fun_prop
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (factor_re p.1 p.2 i).le)
      (by norm_num : 0 < ((3:ℂ)⁻¹).re)).comp (f := fun y : unitInterval × neighborhood => factor y.1 y.2 i)
        hf.continuousAt

private def modified (p : unitInterval × neighborhood) (u : Fin 6 → ℂ) (i : Fin 6) :=
  multiplier p.1 p.2 i * u i

private theorem modified_ne (p : unitInterval × neighborhood) (u : Fin 6 → ℂ) (hu : u ≠ 0) :
    modified p u ≠ 0 := by
  intro h
  exact hu (funext fun i => (mul_eq_zero.mp (congrFun h i)).resolve_left (multiplier_ne _ _ i))

private def projectFamily := PlaneLocalClass.induced (m := 5) (n := 5)
  (subset_cubic.trans cubic_subset_projective) modified
  (continuous_pi fun i => ((multiplier_cont i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd))
  (by intro p c u; funext i; simp only [modified,Pi.smul_apply,smul_eq_mul]; ring)
  (fun p u hu _ => modified_ne p u hu)

private def proj : C(unitInterval × neighborhood, points 5) :=
  projectFamily.comp ((ContinuousMap.id _).prodMk ContinuousMap.snd)

private theorem proj_rep (p : unitInterval × neighborhood) (u : Fin 6 → ℂ) (hu : u ≠ 0)
    (he : projPt u = p.2.val) : (proj p).val = projPt (modified p u) := by
  change (projectFamily (p,p.2)).val = _
  unfold projectFamily
  apply PlaneLocalClass.induced_rep <;> assumption

private theorem correction_sum (x : neighborhood) (u : Fin 6 → ℂ) (he : projPt u = x.val) :
    ∑ i : Fin 5, u i.castSucc ^ 3 * q x i = u L ^ 3 := by
  have term (i : Fin 5) : u i.castSucc ^ 3 * num i x.val = u L^3 * x.val (i.castSucc,i.castSucc)^3 := by
    rw [← he]
    unfold num projPt
    ring
  simp only [q,← mul_div_assoc,← Finset.sum_div,term,← Finset.mul_sum]
  exact mul_div_cancel_right₀ _ (den_ne x)

private theorem modified_cubic (p : unitInterval × neighborhood) (u : Fin 6 → ℂ) (he : projPt u = p.2.val)
    (hF : ∑ i, u i^3 = 0) : ∑ i, modified p u i ^ 3 = 0 := by
  rw [Fin.sum_univ_castSucc] at hF ⊢
  simp only [modified,mul_pow,multiplier_cube]
  have ht (i : Fin 5) : factor p.1 p.2 i * u i.castSucc^3 =
      u i.castSucc^3 + (1-angle p.1^3)*(u i.castSucc^3*q p.2 i) := by unfold factor; ring
  simp only [ht,Finset.sum_add_distrib,← Finset.mul_sum,correction_sum p.2 u he]
  change (∑ i : Fin 5, u i.castSucc^3) + (1-angle p.1^3)*u L^3 + angle p.1^3*u L^3 = 0
  linear_combination hF

private def deformation : C(unitInterval × neighborhood,cubic) where
  toFun p := ⟨(proj p).val,by
    obtain ⟨u,hu,he,hF⟩ := p.2.property.1
    exact ⟨modified p u,modified_ne p u hu,(proj_rep p u hu he).symm,modified_cubic p u he hF⟩⟩
  continuous_toFun := by apply Continuous.subtype_mk; exact continuous_subtype_val.comp proj.continuous

private theorem start (x : neighborhood) (u : Fin 6 → ℂ) : modified (0,x) u = u := by
  funext i
  induction i using Fin.lastCases with
  | last => simp only [modified,multiplier,Fin.snoc_last,angle_zero,one_mul]
  | cast i => simp [modified,multiplier,factor,angle_zero]

private theorem finish (x : neighborhood) (u : Fin 6 → ℂ) :
    cubicRoot • modified (1,x) u = scaled diagonal u := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp only [modified,multiplier,Fin.snoc_last,angle_one,Pi.smul_apply,smul_eq_mul]
    change cubicRoot*(cubicRoot^2*u L) = 1*u L
    linear_combination u L * primitive_cubicRoot.pow_eq_one
  | cast i =>
    have hw : unitWeight diagonal i.castSucc = cubicRoot := by fin_cases i <;> simp [unitWeight,binaryExponent]
    simp only [modified,multiplier,Fin.snoc_castSucc,Pi.smul_apply,smul_eq_mul,scaled,hw,factor,angle_one_cube]
    simp

def homotopy : (ContinuousMap.inclusion subset_cubic).Homotopy
    (deck.comp (ContinuousMap.inclusion subset_cubic)) where
  toFun := deformation
  continuous_toFun := deformation.continuous
  map_zero_left x := by
    obtain ⟨u,hu,he,_⟩ := x.property.1
    exact Subtype.ext ((proj_rep (0,x) u hu he).trans ((congrArg projPt (start x u)).trans he))
  map_one_left x := by
    obtain ⟨u,hu,he,_⟩ := x.property.1
    have hr : cubicRoot ≠ 0 := fun hz => by simpa [hz] using primitive_cubicRoot.pow_eq_one
    apply Subtype.ext
    change (proj (1,x)).val = translate diagonal x.val
    rw [proj_rep (1,x) u hu he,← he,translate_rep,← finish x u,projector_scale _ hr]

theorem stays_affine (t : unitInterval) (x : neighborhood) (hx : x.val ∈ lastChart) :
    (homotopy (t,x)).val ∈ lastChart := by
  obtain ⟨u,hu,he,_⟩ := x.property.1
  have hl : u L ≠ 0 := fun hz => hx.2.2 ⟨u,hu,he,hz⟩
  have hc := (homotopy (t,x)).property
  have hp : (homotopy (t,x)).val = projPt (modified (t,x) u) := proj_rep (t,x) u hu he
  rw [hp] at hc ⊢
  apply rep_affine _ (modified_ne _ _ hu) hc
  exact mul_ne_zero (multiplier_ne t x L) hl

end
end OMA.FermatFourfold.Pham.Infinity.Tube
