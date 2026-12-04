import HodgeFermatInfinityAction
import HodgeFermatInfinityFibres

/-! The fibres of the quotient map are exactly the orbits of the same
generator that acts by the fivefold tensor matrix on Pham classes. -/
namespace OMA.FermatFourfold.Pham.Infinity

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.ProjectorCells
noncomputable section

private def nextRoot {v : Fin 5 → ℂ} (a : {a : ℂ // a^3 = radicand v}) :
    {a : ℂ // a^3 = radicand v} := ⟨cubicRoot^2 * a.val,by
  rw [mul_pow,show (cubicRoot^2)^3 = (cubicRoot^3)^2 by ring,
    primitive_cubicRoot.pow_eq_one,one_pow,one_mul,a.property]⟩

private theorem deck_lift (v : Fin 5 → ℂ) (hv : v ≠ 0) (a : {a : ℂ // a^3 = radicand v}) :
    deck (rootLift v hv a).val = (rootLift v hv (nextRoot a)).val := by
  apply Subtype.ext
  change translate diagonal (projPt (Fin.snoc v a.val)) = projPt (Fin.snoc v (cubicRoot^2 * a.val))
  rw [translate_rep]
  have hr : cubicRoot ≠ 0 := fun hz => by simpa [hz] using primitive_cubicRoot.pow_eq_one
  have h : scaled diagonal (Fin.snoc v a.val) = cubicRoot • (Fin.snoc v (cubicRoot^2 * a.val) : Fin 6 → ℂ) := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [scaled,Pi.smul_apply,smul_eq_mul,Fin.snoc_last]
      change 1 * a.val = cubicRoot * (cubicRoot^2 * a.val)
      linear_combination -a.val * primitive_cubicRoot.pow_eq_one
    | cast i =>
      have hw : unitWeight diagonal i.castSucc = cubicRoot := by fin_cases i <;> simp [unitWeight,binaryExponent]
      simp only [scaled,Pi.smul_apply,smul_eq_mul,Fin.snoc_castSucc,hw]
  rw [h,projector_scale _ hr]

private theorem root_orbit {v : Fin 5 → ℂ} (a b : {a : ℂ // a^3 = radicand v}) :
    b = a ∨ b = nextRoot a ∨ b = nextRoot (nextRoot a) := by
  by_cases hz : a.val = 0
  · have h : b.val ^ 3 = 0 := b.property.trans (by simpa [hz] using a.property.symm)
    exact Or.inl (Subtype.ext (((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp h).trans hz.symm))
  have e : (b.val/a.val)^3 = 1 := by rw [div_pow,b.property.trans a.property.symm,div_self (pow_ne_zero _ hz)]
  obtain ⟨k,hk,he⟩ := primitive_cubicRoot.eq_pow_of_pow_eq_one e
  have h : cubicRoot^k*a.val = b.val := (eq_div_iff hz).mp he
  interval_cases k
  · exact Or.inl (Subtype.ext (by simpa using h.symm))
  · right; right; apply Subtype.ext
    change b.val = cubicRoot^2*(cubicRoot^2*a.val)
    rw [← h]
    linear_combination -cubicRoot * a.val * primitive_cubicRoot.pow_eq_one
  · exact Or.inr (Or.inl (Subtype.ext h.symm))

/-- The projection is the topological orbit map (the quotient-map property
is `projection_isQuotientMap`). -/
theorem projection_eq_iff_orbit (x y : cubic) :
    projection y = projection x ↔ y = x ∨ y = deck x ∨ y = deck (deck x) := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := (projection x).property
    have hx : projection x = basePoint v hv := Subtype.ext he.symm
    obtain ⟨a,ha⟩ := (rootLift_bijective v hv).2 ⟨x,hx⟩
    obtain ⟨b,hb⟩ := (rootLift_bijective v hv).2 ⟨y,h.trans hx⟩
    have ex : (rootLift v hv a).val = x := congrArg Subtype.val ha
    have ey : (rootLift v hv b).val = y := congrArg Subtype.val hb
    rw [← ex,← ey,deck_lift,deck_lift]
    obtain h | h | h := root_orbit a b <;> simp [h]
  · rintro (rfl|rfl|rfl)
    · rfl
    · exact DFunLike.congr_fun projection_deck x
    · exact (DFunLike.congr_fun projection_deck (deck x)).trans (DFunLike.congr_fun projection_deck x)

end
end OMA.FermatFourfold.Pham.Infinity
