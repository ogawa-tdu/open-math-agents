import HodgeSurfaceLift
import HodgeProjectiveLineCycle

/-! # Affine charts of an embedded projective plane

A column of a rank-one projector spans the represented line wherever that
column is nonzero. Applying a linear left inverse of the embedding and dividing
by a nonzero coordinate gives ambient differentiable affine coordinates.
-/

namespace OMA.HolomorphicSurface

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
open scoped Topology

variable {n : ℕ}

private noncomputable def affineRep (i : Fin 3) (u : HChartSpace 2) : Fin 3 → ℂ :=
  i.insertNth 1 u

private theorem affineRep_differentiable (i : Fin 3) : Differentiable ℂ (affineRep i) := by
  apply differentiable_pi.mpr
  intro j
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
  · simp [affineRep]
  · simpa [affineRep] using (differentiable_apply (𝕜 := ℂ) k :
      Differentiable ℂ (fun u : HChartSpace 2 => u k))

private theorem affineRep_ne_zero (i : Fin 3) (u : HChartSpace 2) : affineRep i u ≠ 0 := by
  intro h
  simpa [affineRep] using congrFun h i

private noncomputable def planeColumn (B : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (j : Fin (n+1)) : HSpace n →L[ℂ] (Fin 3 → ℂ) :=
  B.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun k =>
    ContinuousLinearMap.proj (R := ℂ) (k,j))

private noncomputable def columnFactor (w : Fin (n+1) → ℂ) (j : Fin (n+1)) : ℂ :=
  star (w j) / ∑ k, w k * star (w k)

private theorem columnFactor_ne_zero {w : Fin (n+1) → ℂ} {j : Fin (n+1)}
    (hj : w j ≠ 0) : columnFactor w j ≠ 0 := by
  apply div_ne_zero (by simpa using hj)
  exact projPt_den_ne_zero (fun h => hj (congrFun h j))

private theorem planeColumn_projPt (B : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (w : Fin (n+1) → ℂ) (j : Fin (n+1)) :
    planeColumn B j (projPt w) = columnFactor w j • B w := by
  rw [← map_smul]
  change B (fun k => projPt w (k,j)) = B _
  congr 1
  funext k
  change w k * star (w j) / _ = (star (w j) / _) * w k
  ring

/-- Every injective complex linear embedding of three homogeneous coordinates gives
an atlas by affine complex surfaces inside any carrier containing its projective plane. -/
theorem hasSurfaceCharts_projectivized_range {X : Set (HSpace n)}
    (A : (Fin 3 → ℂ) →ₗ[ℂ] (Fin (n+1) → ℂ)) (hA : Function.Injective A)
    (hX : projectivized (LinearMap.range A) ⊆ X) :
    HasSurfaceCharts X (projectivized (LinearMap.range A)) := by
  classical
  obtain ⟨B, hBA⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
  have hleft (u : Fin 3 → ℂ) : B (A u) = u := LinearMap.congr_fun hBA u
  rintro _ ⟨_, ⟨t, rfl⟩, ht, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, A t j ≠ 0 := by by_contra! h; exact ht (funext h)
  obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
    by_contra! h
    exact ht (by rw [show t = 0 from funext h, map_zero])
  let C := planeColumn B j
  let g : HChartSpace 2 → Fin (n+1) → ℂ := fun u => A (affineRep i u)
  let p : HSpace n → HChartSpace 2 := fun x k => C x (i.succAbove k) / C x i
  have hC (u : Fin 3 → ℂ) : C (projPt (A u)) = columnFactor (A u) j • u := by
    rw [show C = planeColumn B j from rfl, planeColumn_projPt, hleft]
  have hCi : C (projPt (A t)) i ≠ 0 := by
    rw [hC]; exact mul_ne_zero (columnFactor_ne_zero hj) hi
  have hcoord (k : Fin 3) : Differentiable ℝ (fun x => C x k) :=
    ((ContinuousLinearMap.proj (R := ℂ) k).comp C).restrictScalars ℝ |>.differentiable
  refine ⟨Set.univ, g, p, ⟨isOpen_univ, ?_, ?_⟩, Set.mem_univ _, ?_, ?_⟩
  · exact (A.toContinuousLinearMap.differentiable.comp (affineRep_differentiable i)).differentiableOn
  · intro u _
    have hu : A (affineRep i u) ≠ 0 := fun h =>
      affineRep_ne_zero i u (hA (h.trans A.map_zero.symm))
    exact ⟨hu, hX ⟨_, ⟨_, rfl⟩, hu, rfl⟩⟩
  · apply differentiableAt_pi.mpr
    intro k
    simp only [p, div_eq_mul_inv]
    exact (hcoord _).differentiableAt.mul ((hcoord _).differentiableAt.inv hCi)
  · filter_upwards [(hcoord i).continuous.continuousAt.eventually_ne hCi] with y hy
    rintro ⟨_, ⟨u, rfl⟩, _, rfl⟩
    rw [hC] at hy
    change columnFactor (A u) j * u i ≠ 0 at hy
    obtain ⟨hc, hui⟩ := mul_ne_zero_iff.mp hy
    have hrep : affineRep i (p (projPt (A u))) = (u i)⁻¹ • u := by
      funext k
      rcases i.eq_self_or_eq_succAbove k with rfl | ⟨l, rfl⟩
      · simp [affineRep, hui]
      · simp only [affineRep, Fin.insertNth_apply_succAbove, p, hC, Pi.smul_apply, smul_eq_mul]
        field_simp
    change projPt (A (affineRep i (p (projPt (A u))))) = _
    rw [hrep, map_smul]
    exact OMA.ProjectiveLineCycle.projector_scale_invariant _ (inv_ne_zero hui)

end OMA.HolomorphicSurface
