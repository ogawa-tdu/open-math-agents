import PhaseLinking.CompleteNoiseFloor
import PhaseLinking.FourthMoment
import PhaseLinking.FourthMomentMean

/-! Fourth-moment bound for the optimized Gaussian complete-graph score per edge. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section

/-- A four-edge closure controls the optimized score, uniformly in the two dimensions. -/
theorem meanEdgeScore_fourth_le {n m : ℕ} (hn : 2 ≤ n) :
    meanEdgeScore n m ^ 4 ≤ 32/(n:ℝ) + 16 * |fourCycleMean m| := by
  let μ := noiseLaw n m
  let S := optimizedScore (m := m) (fun _ : Edge n => (1:ℝ))
  let M := 2 * completeGraphExpectedScore n m
  let F := fun z : Observations n m => ∑ i, ∑ j, ∑ k, ∑ l, fourWalk z i j k l
  have hi : Integrable S μ := integrable_optimizedScore _
  have hF : Integrable F μ := by
    apply integrable_finsetSum; intro i _
    apply integrable_finsetSum; intro j _
    apply integrable_finsetSum; intro k _
    apply integrable_finsetSum; intro l _
    exact integrable_fourWalk i j k l
  have hpoint (z) : 4*M^3*(2*S z) - 3*M^4 ≤ (n:ℝ)^4 * F z := by
    apply le_trans _ (optimizedScore_fourth_bound z)
    have h := mul_nonneg (sq_nonneg (2*S z-M))
      (add_nonneg (sq_nonneg (2*S z + M)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg M)))
    nlinarith only [h]
  have hlin := integral_mono (((hi.const_mul 2).const_mul (4*M^3)).sub (integrable_const (3*M^4)))
    (hF.const_mul ((n:ℝ)^4)) hpoint
  change (∫ z, 4*M^3*(2*S z)-3*M^4 ∂μ) ≤ ∫ z, (n:ℝ)^4 * F z ∂μ at hlin
  rw [integral_sub ((hi.const_mul 2).const_mul _) (integrable_const _), integral_const,
    integral_const_mul, integral_const_mul, integral_const_mul] at hlin
  simp only [probReal_univ, one_smul] at hlin
  have hM : M^4 ≤ (n:ℝ)^4 * (2*(n:ℝ)^3 + (n:ℝ)^4 * |fourCycleMean m|) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (fourthWalkMean_le_two n m) (by positivity))
    change M^4 ≤ (n:ℝ)^4 * ∫ z, F z ∂μ
    change 4*M^3*M - 3*M^4 ≤ _ at hlin
    linarith only [hlin, show 4*M^3*M - 3*M^4 = M^4 by ring]
  let q := meanEdgeScore n m
  have hc := twice_edgeCount (n := n) (by omega)
  have hd : ((n.choose 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have hMq : M = q * ((n:ℝ)*((n:ℝ)-1)) := by
    rw [← hc]
    dsimp [q, meanEdgeScore, M]
    field_simp
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnx : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [hMq, mul_pow, mul_pow] at hM
  have hsmall : (n:ℝ)^4 ≤ 16*((n:ℝ)-1)^4 := by
    have h := pow_le_pow_left₀ hp.le (show (n:ℝ) ≤ 2*((n:ℝ)-1) by linarith) 4
    linarith only [h, show (2*((n:ℝ)-1))^4 = 16*((n:ℝ)-1)^4 by ring]
  have hcancel : q^4 * ((n:ℝ)-1)^4 ≤ 2*(n:ℝ)^3 + (n:ℝ)^4 * |fourCycleMean m| := by
    apply (mul_le_mul_iff_right₀ (pow_pos hp 4)).mp
    nlinarith only [hM]
  change q^4 ≤ _
  apply (mul_le_mul_iff_left₀ (pow_pos hp 4)).mp
  have h := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ q^4)
  calc
    _ ≤ 16 * (q^4 * ((n:ℝ)-1)^4) := by linarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcancel (by norm_num : (0:ℝ) ≤ 16)
    _ = _ := by field_simp; ring

end
end PhaseLinking
