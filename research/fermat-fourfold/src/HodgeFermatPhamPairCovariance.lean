import HodgeFermatPhamCovariance

/-! Reordering the three coordinate pairs as well as interchanging their
members preserves the normalized plane intersection. -/
namespace OMA.FermatFourfold.Pham.Covariance
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles PlaneTransport StandardPlane
noncomputable section

private def permPresentation (τ : Equiv.Perm (Fin 6)) : PlaneData where
  order := τ
  phase _ := 1
  cube_one _ := one_pow _

private theorem permPresentation_carrier (τ : Equiv.Perm (Fin 6))
    (hτ : ∀ r : Fin 3, ∃ s : Fin 3,
      (τ (firstSlot r) = firstSlot s ∧ τ (secondSlot r) = secondSlot s) ∨
      (τ (firstSlot r) = secondSlot s ∧ τ (secondSlot r) = firstSlot s)) :
    (permPresentation τ).carrier = standard.carrier := by
  apply congrArg projectivized
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro v hv
    rw [PlaneData.mem_range_iff] at hv ⊢
    intro r
    obtain ⟨s,h⟩ := hτ r
    have hs : v (firstSlot s) + v (secondSlot s) = 0 := by
      simpa only [one_mul] using (show 1 * v (firstSlot s) + v (secondSlot s) = 0 from hv s)
    change 1 * v (τ (firstSlot r)) + v (τ (secondSlot r)) = 0
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simpa only [one_mul,ha,hb] using hs
    · simpa only [one_mul,ha,hb,add_comm (v (secondSlot s))] using hs
  · rw [LinearMap.finrank_range_of_inj standard.embedding_injective,
      LinearMap.finrank_range_of_inj (permPresentation τ).embedding_injective]

private theorem permPresentation_rep (τ : Equiv.Perm (Fin 6)) (x : cubic) {v : Vec}
    (hv : v ≠ 0) (he : projPt v = x.val) :
    (normalizeCubic (permPresentation τ) x).val = projPt (fun j => v (τ j)) := by
  rw [normalize_rep _ _ hv he]
  apply congrArg projPt
  funext j
  fin_cases j <;> exact one_mul _

/-- Two maps with the displayed pair-preserving monomial relation on their
projective representatives have identical oriented plane evaluations. -/
theorem compare_perm (w : Fin 3 → ℂ) (hw : ∀ r, w r ^ 3 = 1)
    (τ : Equiv.Perm (Fin 6))
    (hτ : ∀ r : Fin 3, ∃ s : Fin 3,
      (τ (firstSlot r) = firstSlot s ∧ τ (secondSlot r) = secondSlot s) ∨
      (τ (firstSlot r) = secondSlot s ∧ τ (secondSlot r) = firstSlot s))
    (f g : C(cubic,cubic)) (hfg : ∀ x : cubic, ∃ v : Vec, v ≠ 0 ∧ projPt v = (g x).val ∧
      (f x).val = projPt (fun j => commonWeight w j * v (τ j))) (x : FourHomology cubic) :
    intersection (moveFourHomology f x) = intersection (moveFourHomology g x) := by
  let p := normalizeCubic (permPresentation τ)
  let noFlip : Fin 3 → Bool := fun _ => false
  have noFlip_apply (j : Fin 6) : withinPair noFlip j = j := by fin_cases j <;> rfl
  have he : intersection (moveFourHomology f x) = intersection (moveFourHomology (p.comp g) x) := by
    apply compare w hw noFlip f (p.comp g) _ x
    intro y
    obtain ⟨v,hv,hr,hf⟩ := hfg y
    have hne : (fun j => v (τ j)) ≠ 0 := by
      intro h
      apply hv
      funext j
      obtain ⟨u,rfl⟩ := τ.surjective j
      exact congrFun h u
    refine ⟨_,hne,(permPresentation_rep τ (g y) hv hr).symm,?_⟩
    simpa only [noFlip_apply] using hf
  rw [he,← moveFourHomology_comp]
  exact LinearMap.congr_fun ((permPresentation τ).intersectionFunctional_eq_standard_of_carrier
    (permPresentation_carrier τ hτ)) _

end
end OMA.FermatFourfold.Pham.Covariance
