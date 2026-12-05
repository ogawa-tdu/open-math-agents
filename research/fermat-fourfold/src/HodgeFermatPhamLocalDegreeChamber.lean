import HodgeFermatPhamPositiveOrientation

/-! The signed chamber chain at the fourth vertex.  The four real coordinates
are ordered as the real and imaginary axes of the two complex normal coordinates. -/
namespace OMA.FermatFourfold.Pham.LocalChamber
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains OMA.SegreProducts
noncomputable section

def upper : Finset (Finset (Fin 5)) := Finset.univ.filter fun s => (3 : Fin 5) ∉ s

theorem card_upper : upper.card = 16 := by decide

private abbrev axes := positiveAxes
private abbrev sign := axisSign

def simplex (s : Finset (Fin 5)) : Simplex 4 (Fin 4 → ℝ) :=
  ⟨fun t i => (sign s (axes i) : ℝ) * t.val (axes i),
   continuous_pi fun i => continuous_const.mul ((continuous_apply (axes i)).comp continuous_subtype_val)⟩

theorem simplex_eq_paired (s : Finset (Fin 5)) (t : BarySimplex 4) :
    simplex s t = pairedParameters s (affine t) := by
  funext i
  simp [simplex,pairedParameters,bary_affine]

def starChain : Chain 4 (Fin 4 → ℝ) :=
  ∑ s ∈ upper, Finsupp.single (simplex s) ((-1 : ℚ)^s.card)

def rim : Set (Fin 4 → ℝ) := {x | ∑ i, |x i| = 1}

private def toggle (j : Fin 5) (s : Finset (Fin 5)) :=
  if j ∈ s then s.erase j else insert j s

private theorem face_coordinate_zero (i : Fin 5) (t : BarySimplex 3) :
    (_root_.stdSimplex.map i.succAbove t).val i = 0 := by
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove t.val) i = 0
  simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]

private theorem face_toggle (i : Fin 5) (s : Finset (Fin 5)) :
    simplexFace (simplex (toggle i s)) i = simplexFace (simplex s) i := by
  ext t j
  let u := _root_.stdSimplex.map i.succAbove t
  change (sign (toggle i s) (axes j) : ℝ) * u.val (axes j) =
    (sign s (axes j) : ℝ) * u.val (axes j)
  by_cases h : axes j = i
  · rw [h, face_coordinate_zero]
    simp
  · by_cases hi : i ∈ s <;> simp [sign,axisSign,toggle,hi,h]

theorem boundary_starChain :
    boundary 3 starChain =
      ∑ s ∈ upper, Finsupp.single (simplexFace (simplex s) 3) (((-1 : ℚ)^s.card) * (-1)^3) := by
  classical
  rw [starChain,map_sum]
  simp_rw [boundary_single]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_single (3 : Fin 5)
  · intro i _ hi
    refine Finset.sum_involution (fun s _ => toggle i s) ?_ ?_ ?_ ?_
    · intro s _
      rw [face_toggle, ← Finsupp.single_add, ← add_mul]
      have h : (-1 : ℚ)^s.card + (-1 : ℚ)^(toggle i s).card = 0 := by
        by_cases hs : i ∈ s
        · have hc := Finset.card_erase_add_one hs
          simp only [toggle, if_pos hs]
          nth_rw 1 [← hc]
          rw [pow_succ]; ring
        · simp [toggle,hs,pow_succ]
      rw [h,zero_mul,Finsupp.single_zero]
    · intro s _ _ he
      by_cases hs : i ∈ s <;> simpa [toggle,hs] using congrArg (i ∈ ·) he
    · intro s hs
      have h3 := (Finset.mem_filter.mp hs).2
      by_cases hm : i ∈ s <;> simp [upper,toggle,hm,h3,Ne.symm hi]
    · intro s _
      by_cases hs : i ∈ s <;> simp [toggle,hs]
  · simp

theorem boundary_starChain_supported : ChainIn rim (boundary 3 starChain) := by
  rw [boundary_starChain]
  apply (chainsIn _ 3).sum_mem
  intro s _
  have hu := unitChain_in (simplexFace (simplex s) 3) (X := rim) (by
    intro t
    let u := _root_.stdSimplex.map (3 : Fin 5).succAbove t
    change ∑ i, |(sign s (axes i) : ℝ) * u.val (axes i)| = 1
    have ha (j : Fin 5) : |(sign s j : ℝ)| = 1 := by
      by_cases h : j ∈ s <;> simp [sign,axisSign,h]
    simp only [abs_mul,ha,one_mul,abs_of_nonneg (u.property.1 _)]
    have he := u.property.2
    have hz : u.val 3 = 0 := face_coordinate_zero _ _
    simp [Fin.sum_univ_succ,axes,positiveAxes] at he ⊢
    linarith)
  simpa [unitChain,Finsupp.smul_single] using (chainsIn rim 3).smul_mem (((-1 : ℚ)^s.card) * (-1)^3) hu

def calibrationPoint : Fin 4 → ℝ := fun _ => 1/5

def calibrationParameter : BarySimplex 4 :=
  ⟨fun _ => 1/5, by intro i; norm_num, by norm_num [Fin.sum_univ_succ]⟩

theorem simplex_at_calibration (s : Finset (Fin 5)) (hs : s ∈ upper) (t : BarySimplex 4) :
    simplex s t = calibrationPoint ↔ s = ∅ ∧ t = calibrationParameter := by
  constructor
  · intro h
    have hx (i : Fin 4) : (sign s (axes i) : ℝ) * t.val (axes i) = 1/5 := congrFun h i
    have hpos (i : Fin 4) : axes i ∉ s := by
      intro hin
      have he := hx i
      simp [sign,axisSign,hin] at he
      linarith [t.property.1 (axes i)]
    have he : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i
      fin_cases i
      exacts [hpos 0,hpos 2,hpos 1,(Finset.mem_filter.mp hs).2,hpos 3]
    refine ⟨he, ?_⟩
    subst s
    have ht (i : Fin 4) : t.val (axes i) = 1/5 := by simpa [sign,axisSign] using hx i
    apply Subtype.ext
    funext i
    fin_cases i
    · exact ht 0
    · exact ht 2
    · exact ht 1
    · have hsum := t.property.2
      simp [Fin.sum_univ_succ] at hsum
      have hs0 : t.val 0 = 1/5 := ht 0
      have hs1 : t.val 1 = 1/5 := ht 2
      have hs2 : t.val 2 = 1/5 := ht 1
      have hs3 : t.val 4 = 1/5 := ht 3
      change t.val 3 = 1/5
      linarith
    · exact ht 3
  · rintro ⟨rfl,rfl⟩
    ext i
    simp [simplex,sign,axisSign,calibrationPoint,calibrationParameter]

/-- Near a regular interior point the signed star has exactly the single
positively oriented affine simplex, with coefficient one. -/
theorem calibration_difference :
    ChainIn ({calibrationPoint}ᶜ : Set (Fin 4 → ℝ))
      (starChain - unitChain (simplex ∅)) := by
  have hm : (∅ : Finset (Fin 5)) ∈ upper := by decide
  have he := Finset.sum_erase_add upper
    (fun s : Finset (Fin 5) => Finsupp.single (simplex s) ((-1 : ℚ)^s.card)) hm
  rw [starChain, ← he]
  simp only [Finset.card_empty,pow_zero,unitChain,add_sub_cancel_right]
  apply (chainsIn _ 4).sum_mem
  intro s hs
  obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hs
  have hv := unitChain_in (simplex s) (X := ({calibrationPoint}ᶜ : Set (Fin 4 → ℝ)))
    fun t h => hne ((simplex_at_calibration s hu t).mp h).1
  simpa [unitChain,Finsupp.smul_single] using
    (chainsIn ({calibrationPoint}ᶜ : Set (Fin 4 → ℝ)) 4).smul_mem ((-1 : ℚ)^s.card) hv

open OMA.SegreSkeleton

private theorem calibration_off_rim : calibrationPoint ∉ rim := by
  norm_num [rim,calibrationPoint,Fin.sum_univ_succ]

/-- The oriented star defines a relative cycle at every point away from its rim. -/
def starAt (p : Fin 4 → ℝ) (hp : p ∉ rim) :
    relCycles Set.univ ({p}ᶜ : Set (Fin 4 → ℝ)) :=
  ⟨starChain, fun _ _ _ => Set.mem_univ _, fun σ hσ t h => hp
    (by simpa only [show σ t = p from h] using boundary_starChain_supported σ hσ t)⟩

def calibrationSimplex :
    relCycles Set.univ ({calibrationPoint}ᶜ : Set (Fin 4 → ℝ)) := by
  refine ⟨unitChain (simplex ∅), fun _ _ _ => Set.mem_univ _, ?_⟩
  have hs := (starAt calibrationPoint calibration_off_rim).property.2
  have hd := chainIn_boundary calibration_difference
  rw [map_sub] at hd
  change boundary 3 starChain ∈ chainsIn _ 3 at hs
  have he := (chainsIn _ 3).sub_mem hs hd
  rwa [sub_sub_cancel] at he

/-- The actual relative singular homology class at the regular point is
represented by the identity-oriented affine simplex with coefficient one. -/
theorem star_class_at_calibration :
    (LinearMap.range (relBoundaryMap (Set.subset_univ ({calibrationPoint}ᶜ : Set (Fin 4 → ℝ))))).mkQ
      (starAt calibrationPoint calibration_off_rim) =
    (LinearMap.range (relBoundaryMap (Set.subset_univ ({calibrationPoint}ᶜ : Set (Fin 4 → ℝ))))).mkQ
      calibrationSimplex := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨(0,⟨starChain - unitChain (simplex ∅),calibration_difference⟩), Subtype.ext ?_⟩
  change boundary 4 0 + _ = _
  rw [map_zero,zero_add]
  rfl

end
end OMA.FermatFourfold.Pham.LocalChamber
