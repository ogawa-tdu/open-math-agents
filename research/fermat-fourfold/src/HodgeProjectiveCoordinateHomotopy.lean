import HodgeFermatPlaneHomotopy
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Coordinate permutations of embedded projective planes

A transposition fixes its symmetric subspace and negates its antisymmetric subspace.
Multiplication on the latter by the phase from 1 to −1 gives a path of injective
complex linear maps. Composing these paths identifies every coordinate inclusion
with the inclusion of the first three coordinates, with its original orientation.
-/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.SegreGeometry OMA.ProjectorCells

noncomputable section

private abbrev Domain := Fin 3 → ℂ
private abbrev Target := Fin 6 → ℂ

/-- Relabel the ambient homogeneous coordinates by precomposition. -/
def rearrange (σ : Equiv.Perm (Fin 6)) : Target →ₗ[ℂ] Target :=
  LinearMap.pi fun i => LinearMap.proj (σ i)

private theorem rearrange_injective (σ : Equiv.Perm (Fin 6)) : Function.Injective (rearrange σ) := by
  intro x y h
  funext i
  simpa [rearrange] using congrFun h (σ.symm i)

private def phase (t : unitInterval) : ℂ := Complex.exp (((t : ℝ) : ℂ) * (Real.pi * Complex.I))

private def swapPath (i j : Fin 6) (t : unitInterval) : Target →ₗ[ℂ] Target :=
  ((1 + phase t) / 2) • LinearMap.id + ((1 - phase t) / 2) • rearrange (Equiv.swap i j)

private theorem swapPath_apply (i j : Fin 6) (t : unitInterval) (x : Target) (k : Fin 6) :
    swapPath i j t x k =
      ((1 + phase t) / 2) * x k + ((1 - phase t) / 2) * x (Equiv.swap i j k) := rfl

private theorem swapPath_injective (i j : Fin 6) (t : unitInterval) :
    Function.Injective (swapPath i j t) := by
  intro x y h
  funext k
  have h₁ := congrFun h k
  have h₂ := congrFun h (Equiv.swap i j k)
  simp only [swapPath_apply, Equiv.swap_apply_self] at h₁ h₂
  have hz : phase t * (x k - y k) = 0 := by
    linear_combination ((1 + phase t) / 2) * h₁ - ((1 - phase t) / 2) * h₂
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _))

private theorem swapPath_zero (i j : Fin 6) : swapPath i j 0 = LinearMap.id := by
  ext x k
  simp [swapPath_apply, phase]

private theorem swapPath_one (i j : Fin 6) : swapPath i j 1 = rearrange (Equiv.swap i j) := by
  ext x k
  simp [swapPath_apply, phase, Complex.exp_pi_mul_I, rearrange]

private theorem swapPath_continuous (i j : Fin 6) (A : Domain →ₗ[ℂ] Target) :
    Continuous (fun q : unitInterval × Domain => swapPath i j q.1 (A q.2)) := by
  apply continuous_pi
  intro k
  simp only [swapPath_apply]
  have hcoord (k : Fin 6) : Continuous (fun q : unitInterval × Domain => A q.2 k) :=
    (continuous_apply k).comp (A.toContinuousLinearMap.continuous.comp continuous_snd)
  have hp : Continuous (fun q : unitInterval × Domain => phase q.1) := by unfold phase; fun_prop
  exact (((continuous_const.add hp).div_const 2).mul (hcoord k)).add
    (((continuous_const.sub hp).div_const 2).mul (hcoord _))

/-- Permuting any of the six ambient coordinates leaves the map of a projective plane
unchanged up to homotopy. -/
theorem projectiveMap_homotopic_permuted (A : Domain →ₗ[ℂ] Target) (hA : Function.Injective A)
    (σ : Equiv.Perm (Fin 6)) :
    (projectiveMapOfInjection A hA).Homotopic (projectiveMapOfInjection
      ((rearrange σ).comp A) ((rearrange_injective σ).comp hA)) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact ContinuousMap.Homotopic.refl _
  | mul_swap σ i j _ ih =>
    let B := (rearrange σ).comp A
    have hB : Function.Injective B := (rearrange_injective σ).comp hA
    apply ih.trans
    refine ⟨projectiveHomotopyOfInjections hB _ (fun t => (swapPath i j t).comp B)
      (swapPath_continuous i j B) (fun t => (swapPath_injective i j t).comp hB) ?_ ?_⟩
    · rw [swapPath_zero, LinearMap.id_comp]
    · rw [swapPath_one]
      rfl

private def firstThree : Domain →ₗ[ℂ] Target := LinearMap.pi fun i =>
  if h : i.val < 3 then LinearMap.proj ⟨i.val,h⟩ else 0

private theorem firstThree_injective : Function.Injective firstThree := by
  intro x y h
  funext i
  have e := congrFun h (i.castAdd 3)
  simpa [firstThree,i.isLt] using e

private def shuffle : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (![0,3,1,4,2,5] : Fin 6 → Fin 6) (by decide)

/-- Compare the leading-coordinate map of any paired Fermat plane with the given standard
inclusion of the first three coordinates. The endpoint characterization also applies to
an inclusion defined by iterating a cellular hyperplane map. -/
theorem coordinateEmbedding_homotopic_standard (P : PlaneData) (f : C(projectorPlane, points 5))
    (hf : ∀ (u : Domain) (hu : u ≠ 0), (f ⟨projPt u, u, hu, rfl⟩).val =
      projPt (fun i : Fin 6 => if hi : i.val < 3 then u ⟨i.val,hi⟩ else 0)) :
    (projectiveMapOfInjection P.coordinateEmbedding P.coordinateEmbedding_injective).Homotopic f := by
  let σ := P.order.symm.trans shuffle
  have heq : (rearrange σ).comp firstThree = P.coordinateEmbedding := by
    apply LinearMap.ext
    intro u
    funext k
    obtain ⟨j,rfl⟩ := P.order.surjective k
    rw [P.coordinateEmbedding_order]
    change firstThree u (shuffle (P.order.symm (P.order j))) = _
    rw [P.order.symm_apply_apply]
    fin_cases j <;> rfl
  have hstd : projectiveMapOfInjection firstThree firstThree_injective = f := by
    ext x : 1
    obtain ⟨p, u, hu, rfl⟩ := x
    apply Subtype.ext
    rw [projectiveMapOfInjection_rep _ _ _ hu rfl, hf u hu]
    congr 1
    funext i
    by_cases h : i.val < 3 <;> simp [firstThree,h]
  have hom := (projectiveMap_homotopic_permuted firstThree firstThree_injective σ).symm
  simpa only [heq, hstd] using hom

end

end OMA.FermatFourfold
