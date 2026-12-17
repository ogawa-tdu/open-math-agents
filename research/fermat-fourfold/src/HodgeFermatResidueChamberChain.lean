import HodgeFermatResidueReduction
import HodgeFermatResidueComparisonHermitian
import HodgeSmoothStokesIntegral
import HodgeFermatBettiCycles

/-! # A closed affine singular chain for the explicit smooth projective Pham cycle -/
namespace OMA.FermatFourfold.Pham.ResidueChart
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.HolomorphicSurface
open OMA.SmoothStokes MeasureTheory
noncomputable section
set_option maxRecDepth 4096

def parametrization (s : Finset (Fin 5)) (x : Param 4) : ChartVector :=
  fun i => phase s i * (realCoordinates x i : ℂ)

theorem parametrization_smooth (s : Finset (Fin 5)) (r : ℕ) : ContDiff ℝ r (parametrization s) := by
  apply contDiff_pi.mpr
  intro i
  have h : ContDiff ℝ r (fun x => realCoordinates x i) :=
    ((height_smooth r).inv (fun x => (Real.rpow_pos_of_pos (mass_pos x) _).ne')).mul ((bary_smooth r i).pow 2)
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)

theorem parametrization_level (s : Finset (Fin 5)) (x : Param 4) :
    ∑ i, parametrization s x i ^ 3 = 1 := by
  have hp (i : Fin 5) : phase s i ^ 3 = 1 := by
    unfold phase
    split <;> simp [primitive_cubicRoot.pow_eq_one]
  simp only [parametrization,mul_pow,hp,one_mul,← Complex.ofReal_pow,← Complex.ofReal_sum,
    realCoordinates_cubic,Complex.ofReal_one]

theorem parametrization_tangent (s : Finset (Fin 5)) (x : Param 4) (v : Param 4) :
    ∑ i, parametrization s x i ^ 2 * fderiv ℝ (parametrization s) x v i = 0 := by
  apply PoleReduction.tangent_of_level ((parametrization_smooth s 1).differentiable (by simp) x)
  exact fun t => sub_eq_zero.mpr (parametrization_level s t)

def simplex (s : Finset (Fin 5)) : Simplex 4 ChartVector :=
  ⟨parametrization s ∘ affine,(parametrization_smooth s 1).continuous.comp
    (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val)⟩

theorem simplex_smooth (s : Finset (Fin 5)) : IsSmoothSimplex (simplex s) :=
  ⟨parametrization s,parametrization_smooth s,fun _ => rfl⟩

def embedding (y : ChartVector) := projPt (chartLift y)

theorem chartLift_ne (y : ChartVector) : chartLift y ≠ 0 :=
  AffineTransgression.chartLift_ne_zero y

theorem chartLift_smooth (r : ℕ) : ContDiff ℝ r chartLift := by
  apply contDiff_pi.mpr
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [chartLift,Fin.snoc_last] using (contDiff_const (c := (-1 : ℂ)))
  | cast i => simpa only [chartLift,Fin.snoc_castSucc] using (contDiff_apply ℝ ℂ i)

theorem embedding_smooth (r : ℕ) : ContDiff ℝ r embedding := by
  have hc := contDiff_pi.mp (chartLift_smooth r)
  have hstar (i : Fin 6) : ContDiff ℝ r (fun x => star (chartLift x i)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp (hc i)
  have hd := ContDiff.sum (s := Finset.univ) (fun i _ => (hc i).mul (hstar i))
  apply contDiff_pi.mpr
  intro ij
  simp only [embedding,projPt,div_eq_mul_inv]
  exact ((hc ij.1).mul (hstar ij.2)).mul (hd.fun_inv (fun x => projPt_den_ne_zero (chartLift_ne x)))

theorem coordinates_embedding (y : ChartVector) : chartCoordinates (embedding y) = y := by
  funext i
  let z := chartLift y
  have h := projPt_den_ne_zero (chartLift_ne y)
  change -(z i.castSucc * star (z (Fin.last 5)) / _) / (z (Fin.last 5) * star (z (Fin.last 5)) / _) = _
  simp only [z,chartLift,Fin.snoc_castSucc,Fin.snoc_last,star_neg,star_one,mul_neg,mul_one,neg_neg,
    neg_div]
  field_simp
  exact mul_div_cancel_right₀ _ h

private def leave : C(lastChart, (Set.univ : Set ChartVector)) :=
  ⟨fun p => ⟨(lastChartEquiv p).val,Set.mem_univ _⟩,
    (continuous_subtype_val.comp lastChartEquiv.continuous).subtype_mk _⟩

private def inChart : fourCycles lastChart :=
  ⟨cycle.val,fun σ h t => ⟨cycle.property.1 σ h t,cycle_affine σ h t⟩,cycle.property.2⟩

def affineCycle := moveFourCycles leave inChart

theorem affineCycle_sum : affineCycle.val =
    ∑ s : Finset (Fin 5), Finsupp.single (simplex s) ((-1 : ℚ)^s.card) := by
  change moveChain leave 4 chain = _
  rw [chain,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hc (t) : chamber s t ∈ lastChart := ⟨chamber_mem_cubic s t,chamber_affine s t⟩
  rw [moveChain_single_on _ _ hc]
  congr 1
  apply ContinuousMap.ext
  intro t
  change (lastChartEquiv ⟨chamber s t,hc t⟩).val = parametrization s (affine t)
  rw [← chartCoordinates_eq]
  exact (congrArg chartCoordinates (chamber_coordinate_rep s t)).trans (coordinates_embedding _)

theorem affineCycle_smooth : IsSmoothChain affineCycle.val := by
  classical
  intro σ h
  obtain ⟨s,rfl⟩ : ∃ s, simplex s = σ := by
    by_contra! hn
    rw [affineCycle_sum] at h
    simp [Finsupp.finsetSum_apply,hn] at h
  exact simplex_smooth s

theorem affineCycle_closed : boundary 3 affineCycle.val = 0 := affineCycle.property.2

/-- Boundary values as well as interior derivatives can be computed with the displayed
smooth parametrization, independently of the smooth extension chosen by the statement. -/
theorem extension_values {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Simplex 4 E} {f : Param 4 → E} (hf : ∀ r : ℕ, ContDiff ℝ r f)
    (hs : ∀ t, f (affine t) = σ t) {x : Param 4} (hx : x ∈ OMA.S_wp_hodge_conjecture.stdSimplex 4) :
    simplexExtension σ x = f x ∧ fderiv ℝ (simplexExtension σ) x = fderiv ℝ f x := by
  have hσ : IsSmoothSimplex σ := ⟨f,hf,hs⟩
  have he : Set.EqOn (simplexExtension σ) f (OMA.S_wp_hodge_conjecture.stdSimplex 4) := by
    intro t ht
    obtain ⟨b,rfl⟩ := affineSimplex_barycentric ht
    change simplexExtension σ (affine b) = f (affine b)
    rw [hs b]
    change simplexExtension σ (fun i => b.val i.succ) = σ b
    rw [simplexExtension,dif_pos hσ]
    exact (Classical.choose_spec hσ).2 b
  have hd : Differentiable ℝ (simplexExtension σ) := by
    simpa only [simplexExtension,dif_pos hσ] using (hσ.choose_spec.1 1).differentiable (by simp)
  have df := ((hf 1).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt.congr he (he hx)
  exact ⟨he hx,((hd x).fderivWithin (uniqueDiffOn_simplex x hx)).symm.trans
    (df.fderivWithin (uniqueDiffOn_simplex x hx))⟩

end
end OMA.FermatFourfold.Pham.ResidueChart
