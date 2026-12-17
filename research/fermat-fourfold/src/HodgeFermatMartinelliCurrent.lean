import HodgeFermatMartinelliByParts
import HodgeFermatMartinelliCoefficientLimit
import HodgeFermatMartinelliDiagonal

/-! The distributional divergence of the locally integrable, singular
Bochner–Martinelli coefficients in four complex variables. -/
namespace OMA.FermatFourfold.Pham.Martinelli
open Filter MeasureTheory
open scoped Topology
noncomputable section

/-- The normalized singular kernel differentiates to the Dirac mass. The pairing
with the test is complex bilinear; the minus sign comes from integration by parts. -/
theorem distributional_divergence {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    -(6 / (Real.pi : ℂ)^4) * (∑ i, ∫ z, coefficient i z * wirtinger φ z i) = φ 0 := by
  let c : ℂ := 6 / (Real.pi : ℂ)^4
  have hpair (i : Fin 4) := tendsto_integral_regularizedCoefficient i
    (wirtinger_continuous hφ i) (wirtinger_hasCompactSupport hs i)
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hpair i)
  have hlim := hsum.const_mul (-c)
  apply tendsto_nhds_unique hlim
  apply (tendsto_integral_wirtinger hφ.continuous hs).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hint (i : Fin 4) : Integrable (fun z => wirtinger (regularizedCoefficient ε i) z i * φ z) := by
    have hc := wirtinger_continuous (regularizedCoefficient_smooth ε hε i 1) i
    exact (hc.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left
  simp only [Finset.sum_mul, integral_finsetSum _ fun i _ => hint i,
    integral_regularizedCoefficient_wirtinger ε hε _ hφ hs, Finset.sum_neg_distrib, neg_mul_neg, c]

end
end OMA.FermatFourfold.Pham.Martinelli
