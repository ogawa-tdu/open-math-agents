import HodgeFermatResidueComparisonHermitian
import HodgeFermatResidueComparisonDensity

/-! # The holomorphic-degree-four component on the positive Pham chamber -/
namespace OMA.FermatFourfold.Pham.CorrectionDensity
open OMA.S_wp_hodge_conjecture AffineTransgression
noncomputable section
set_option maxRecDepth 4096

theorem baseFour_on_fibre (y : V) (v : Tangents) (hy : ∑ i, y i^3 = 1)
    (hv : ∀ k, ∑ i, y i^2 * v k i = 0) :
    GlobalResidue.baseFour (chartLift y) (fun j => tangentLift (v j)) =
      (GlobalResidue.mass (chartLift y) : ℂ) * frameDet y v := by
  let u : V := fun i => star (y i)^2 + y i
  have hg : GlobalResidue.normal (chartLift y) + (1 : ℂ) • chartLift y = tangentLift u := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [one_smul,Pi.add_apply,GlobalResidue.normal,chartLift,tangentLift,Fin.snoc_last,star_neg,star_one]
      norm_num
    | cast j => simp [GlobalResidue.normal,chartLift,tangentLift,u]
  have hy' : pair (fun i => y i^2) y = 1 := by
    simpa only [pair,← pow_succ] using hy
  have hm : pair (fun i => y i^2) u = (GlobalResidue.mass (chartLift y) : ℂ) := by
    conv_rhs => rw [GlobalResidue.mass,Fin.sum_univ_castSucc]
    simp only [pair,u,mul_add,Finset.sum_add_distrib,← pow_succ,hy,
      chartLift,Fin.snoc_castSucc,Fin.snoc_last,Complex.normSq_neg,Complex.normSq_one,
      one_pow,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_sum,Complex.ofReal_pow]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.normSq_eq_conj_mul_self]
    change _ = (star (y i) * y i)^2
    ring
  rw [GlobalResidue.baseFour_apply,← MovingResidue.contraction_apply,
    ← MovingResidue.radial_normal _ (GlobalResidue.normal (chartLift y)) (1 : ℂ),hg,
    MovingResidue.contraction_chart,frame_normal _ y u v hy' hv,hm]

private theorem phase_sq (s : Finset (Fin 5)) (i : Fin 5) : Complex.normSq (phase s i) = 1 := by
  unfold phase
  split <;> simp [Complex.normSq_eq_norm_sq,primitive_cubicRoot.norm'_eq_one (by decide)]

private theorem phase_star_four (s : Finset (Fin 5)) (i : Fin 5) :
    phase s i * star (phase s i)^4 = 1 := by
  have h₁ : phase s i * star (phase s i) = 1 := by
    change phase s i * (starRingEnd ℂ) (phase s i) = 1
    rw [Complex.mul_conj,phase_sq,Complex.ofReal_one]
  have h₃ : phase s i ^ 3 = 1 := by
    unfold phase
    split <;> simp [primitive_cubicRoot.pow_eq_one]
  have hs := congrArg star h₃
  simp only [star_pow,star_one] at hs
  calc
    _ = (phase s i * star (phase s i)) * star (phase s i)^3 := by ring
    _ = _ := by rw [h₁,hs,one_mul]

def phased (s : Finset (Fin 5)) (r : Fin 5 → ℝ) : V := fun i => phase s i * (r i : ℂ)

private theorem mass_chamber (s : Finset (Fin 5)) (r : Fin 5 → ℝ) :
    GlobalResidue.mass (chartLift (phased s r)) = 1 + ∑ i, r i^4 := by
  rw [GlobalResidue.mass, Fin.sum_univ_castSucc]
  simp only [chartLift,Fin.snoc_castSucc,Fin.snoc_last,Complex.normSq_neg,Complex.normSq_one,one_pow,
    phased,map_mul,phase_sq,one_mul,Complex.normSq_ofReal]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem contraction_chamber (s : Finset (Fin 5)) (r : Fin 5 → ℝ) :
    GlobalResidue.contraction (chartLift (phased s r)) = ((∑ i, r i^5 : ℝ) : ℂ) - 1 := by
  rw [GlobalResidue.contraction,Fin.sum_univ_castSucc]
  simp only [chartLift,Fin.snoc_castSucc,Fin.snoc_last,star_neg,star_one,
    phased,star_mul',Complex.star_def,Complex.conj_ofReal,mul_pow,Complex.ofReal_sum,Complex.ofReal_pow]
  have he (i : Fin 5) : phase s i * (r i : ℂ) *
      ((starRingEnd ℂ) (phase s i)^4 * (r i : ℂ)^4) = (r i : ℂ)^5 := by
    change phase s i * _ * (star (phase s i)^4 * _) = _
    linear_combination (r i : ℂ)^5 * phase_star_four s i
  simp only [he]
  ring

theorem chart_correction_chamber (s : Finset (Fin 5)) (r : Fin 5 → ℝ) (v : Tangents) (hy : ∑ i, phased s r i^3 = 1)
    (hv : ∀ k, ∑ i, phased s r i^2 * v k i = 0) :
    GlobalResidue.holomorphicComponent (chartLift (phased s r)) (fun j => tangentLift (v j)) =
      (2/9 : ℂ) * (weight r : ℂ) * frameDet (phased s r) v := by
  simp only [GlobalResidue.holomorphicComponent,GlobalResidue.correctionNumerator,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    baseFour_on_fibre _ v hy hv,contraction_chamber,mass_chamber,weight]
  have hpos : 0 < 1 + ∑ i, r i^4 := by positivity
  have hn : ((1 + ∑ i, r i^4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast at hn ⊢
  field_simp
  ring

end
end OMA.FermatFourfold.Pham.CorrectionDensity
