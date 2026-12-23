import OMAStatements.S_wp_hodge_conjecture
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Mul

namespace OMA.HolomorphicSurface

open OMA.S_wp_hodge_conjecture
open scoped Topology

/-- Near each point of a surface, a holomorphic lift into `X` reconstructs the
projector from two affine coordinates differentiable in ambient real directions. -/
def HasSurfaceCharts {n : ℕ} (X S : Set (HSpace n)) : Prop :=
  ∀ x ∈ S, ∃ (U : Set (HChartSpace 2)) (g : HChartSpace 2 → Fin (n+1) → ℂ)
    (p : HSpace n → HChartSpace 2), HolLiftInto X U g ∧ p x ∈ U ∧
      DifferentiableAt ℝ p x ∧ ∀ᶠ y in 𝓝 x, y ∈ S → projPt (g (p y)) = y

theorem projPt_den_ne_zero {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hpos : 0 < ∑ j, Complex.normSq (w j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (w j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  simpa only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum,
    ne_eq, Complex.ofReal_eq_zero] using hpos.ne'

/-- The projector onto a complex line varies real-differentiably off the zero vector. -/
theorem differentiableAt_projPt {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    DifferentiableAt ℝ (@projPt n) w := by
  have hden := projPt_den_ne_zero hw
  apply differentiableAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  apply DifferentiableAt.mul (by fun_prop)
  exact (DifferentiableAt.fun_sum (fun j _ => by fun_prop)).inv hden

theorem differentiableAt_lift {n s : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace s)}
    {g : HChartSpace s → Fin (n+1) → ℂ} (hg : HolLiftInto X U g) {u} (hu : u ∈ U) :
    DifferentiableAt ℝ (fun x => projPt (g x)) u :=
  (differentiableAt_projPt (hg.2.2 u hu).1).comp u
    (((hg.2.1 u hu).differentiableAt (hg.1.mem_nhds hu)).restrictScalars ℝ)

/-- Forget the unused chart coordinates when testing along a lower-dimensional lift. -/
private noncomputable def firstCoords (s r : ℕ) : HChartSpace (s+r) →L[ℂ] HChartSpace s :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℂ) (i.castAdd r)

/-- The rotation law in the official test descends to a holomorphic lift of any smaller
dimension. The larger test lift is constant in the last `r` coordinates. -/
theorem rotation_on_smaller_lifts {n s r k : ℕ} {X : Set (HSpace n)}
    {ω : AmbientForm (HSpace n) (2*k)} (hω : OffDiagonalTest X (s+r) k ω) :
    ∃ a b : ℕ, a + b = 2*k ∧ a ≠ b ∧
      ∀ {U : Set (HChartSpace s)} {g : HChartSpace s → Fin (n+1) → ℂ},
        HolLiftInto X U g → ∀ u ∈ U, ∀ z : ℂ, ‖z‖ = 1 →
          ∀ v : Fin (2*k) → HChartSpace s,
            let f := fun t => projPt (g t)
            let D := fderiv ℝ f u
            ω (f u) (fun j => D (z • v j)) = (z^a * (star z)^b) * ω (f u) (fun j => D (v j)) := by
  obtain ⟨_, a, b, hab, hne, htest⟩ := hω
  refine ⟨a,b,hab,hne,?_⟩
  intro U g hg u hu z hz v
  let L := firstCoords s r
  let e (x : HChartSpace s) : HChartSpace (s+r) := Fin.append x 0
  have he (x : HChartSpace s) : L (e x) = x := by ext i; simp [L,firstCoords,e]
  have hbig : HolLiftInto X (L ⁻¹' U) (g ∘ L) :=
    ⟨hg.1.preimage L.continuous, hg.2.1.comp L.differentiable.differentiableOn (fun _ h => h),
     fun y hy => hg.2.2 (L y) hy⟩
  have hu' : e u ∈ L ⁻¹' U := by change L (e u) ∈ U; rwa [he]
  have hd := differentiableAt_lift hg hu
  let f := fun x => projPt (g x)
  have hd' : fderiv ℝ (f ∘ L) (e u) = (fderiv ℝ f u).comp (L.restrictScalars ℝ) := by
    have hdf : DifferentiableAt ℝ f (L (e u)) := by rwa [he]
    rw [fderiv_comp (e u) hdf (L.restrictScalars ℝ).differentiableAt, he]
    rw [show fderiv ℝ L (e u) = L.restrictScalars ℝ from (L.restrictScalars ℝ).hasFDerivAt.fderiv]
  have rot := (htest _ _ hbig (e u) hu').2 z hz (fun j => e (v j))
  change ω (f (L (e u))) (fun j => fderiv ℝ (f ∘ L) (e u) (z • e (v j))) =
    _ * ω (f (L (e u))) (fun j => fderiv ℝ (f ∘ L) (e u) (e (v j))) at rot
  rw [hd', he] at rot
  change ω (f u) (fun j => fderiv ℝ f u (L (z • e (v j)))) =
    _ * ω (f u) (fun j => fderiv ℝ f u (L (e (v j)))) at rot
  simpa only [map_smul, he] using rot

end OMA.HolomorphicSurface
