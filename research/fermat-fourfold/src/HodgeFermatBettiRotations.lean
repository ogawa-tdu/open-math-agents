import HodgeFermatBettiCycles

/-! # The individual cubic norm relations on the actual Pham translates

Each chamber missing coordinate phase `k` is paired with its rotation in
that coordinate. The two coefficients have opposite signs. Summing the
three rotations cancels the pair already as rational singular chains.
-/

namespace OMA.FermatFourfold.Pham

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains

noncomputable section

def unitMonomial : Fin 5 → Monomial :=
  ![(1,0,0,0,0), (0,1,0,0,0), (0,0,1,0,0), (0,0,0,1,0), (0,0,0,0,1)]

private theorem unitWeight_single (k : Fin 5) (i : Fin 6) :
    unitWeight (unitMonomial k) i = if i = k.castSucc then cubicRoot else 1 := by
  fin_cases k <;> fin_cases i <;> norm_num [unitWeight, unitMonomial, binaryExponent]

private theorem translate_chamber (k : Fin 5) (s : Finset (Fin 5)) (hk : k ∉ s) :
    (ambientTranslate (unitMonomial k)).comp (chamber s) = chamber (insert k s) := by
  ext t : 1
  change translate _ (projPt (lift s (affine t))) = projPt (lift (insert k s) (affine t))
  rw [translate_rep]
  apply congrArg projPt
  funext i
  induction i using Fin.lastCases with
  | last =>
    have hne : Fin.last 5 ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
    simp only [scaled, unitWeight_single, if_neg hne, one_mul, lift, Fin.snoc_last]
  | cast i =>
    by_cases hi : i = k
    · subst i
      simp [scaled, unitWeight_single, lift, phase, hk]
    · simp [scaled, unitWeight_single, lift, phase, hi]

abbrev FourChains := Chain 4 (HSpace 5)

/-- Sum of the three images under rotation of affine coordinate `k`. -/
def coordinateNorm (k : Fin 5) : FourChains →ₗ[ℚ] FourChains :=
  let D := pushAlong (ambientTranslate (unitMonomial k)) 4
  LinearMap.id + D + D.comp D

private theorem norm_single_invariant (k : Fin 5) (s : Simplex 4 (HSpace 5)) :
    coordinateNorm k (Finsupp.single ((ambientTranslate (unitMonomial k)).comp s) 1) =
      coordinateNorm k (Finsupp.single s 1) := by
  let f := ambientTranslate (unitMonomial k)
  have h : f.comp (f.comp (f.comp s)) = s := by ext t : 1; exact translate_three _ _
  simp only [coordinateNorm, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    pushAlong_single]
  change _ + _ + Finsupp.single (f.comp (f.comp (f.comp s))) _ = _
  rw [h]
  abel

private def toggleAt (k : Fin 5) (s : Finset (Fin 5)) := if k ∈ s then s.erase k else insert k s

private theorem norm_toggle (k : Fin 5) (s : Finset (Fin 5)) :
    coordinateNorm k (Finsupp.single (chamber (toggleAt k s)) 1) =
      coordinateNorm k (Finsupp.single (chamber s) 1) := by
  by_cases hk : k ∈ s
  · have h := translate_chamber k (s.erase k) (by simp)
    rw [Finset.insert_erase hk] at h
    rw [toggleAt, if_pos hk, ← h, norm_single_invariant]
  · rw [toggleAt, if_neg hk, ← translate_chamber k s hk, norm_single_invariant]

/-- Every coordinate norm annihilates the original 32-term chain. -/
theorem coordinateNorm_chain (k : Fin 5) : coordinateNorm k chain = 0 := by
  classical
  rw [chain, map_sum]
  have single_eq (s : Finset (Fin 5)) : Finsupp.single (chamber s) ((-1 : ℚ)^s.card) =
      (-1 : ℚ)^s.card • Finsupp.single (chamber s) 1 := by simp [Finsupp.smul_single]
  simp_rw [single_eq, map_smul]
  refine Finset.sum_involution (fun s _ => toggleAt k s) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro s _
    rw [norm_toggle, ← add_smul]
    have h : (-1 : ℚ)^s.card + (-1 : ℚ)^(toggleAt k s).card = 0 := by
      by_cases hs : k ∈ s
      · have hc := Finset.card_erase_add_one hs
        simp only [toggleAt, if_pos hs]
        nth_rw 1 [← hc]
        rw [pow_succ]; ring
      · simp [toggleAt, hs, pow_succ]
    rw [h, zero_smul]
  · intro s _ _ he
    by_cases hk : k ∈ s <;> simpa [toggleAt, hk] using congrArg (k ∈ ·) he
  · intro s _
    by_cases hk : k ∈ s <;> simp [toggleAt, hk]

private theorem push_commute (i j : Monomial) (c : FourChains) :
    pushAlong (ambientTranslate i) 4 (pushAlong (ambientTranslate j) 4 c) =
      pushAlong (ambientTranslate j) 4 (pushAlong (ambientTranslate i) 4 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [pushAlong_single]
    congr 1
    ext t : 1
    exact translate_commute _ _ _

/-- All 32 actual projective translates satisfy each of the five affine norm relations. -/
theorem coordinateNorm_translatedCycle (k : Fin 5) (j : Monomial) :
    coordinateNorm k (translatedCycle j).val = 0 := by
  let D := pushAlong (ambientTranslate (unitMonomial k)) 4
  let T := pushAlong (ambientTranslate j) 4
  have h (c) : D (T c) = T (D c) := push_commute _ _ _
  rw [translatedCycle_val]
  change T chain + D (T chain) + D (D (T chain)) = 0
  rw [h, h, ← map_add, ← map_add]
  change T (coordinateNorm k chain) = 0
  rw [coordinateNorm_chain, map_zero]

end
end OMA.FermatFourfold.Pham
