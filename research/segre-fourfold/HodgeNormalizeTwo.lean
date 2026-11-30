import HodgeSegreFourfold

namespace OMA.SegreChains

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
open scoped BigOperators

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- The cocycle condition on a tetrahedron specified by any four vertices
of a singular simplex, allowing repetitions. -/
theorem cocycle_four_vertices {X : Set E} {φ : Simplex 2 E → ℚ}
    (hφ : IsTwoCocycleOn X φ) {n : ℕ} (s : Simplex n E) (hs : ∀ t, s t ∈ X)
    (a b c d : Fin (n+1)) :
    φ (vertexPull s ![b,c,d]) - φ (vertexPull s ![a,c,d]) +
    φ (vertexPull s ![a,b,d]) - φ (vertexPull s ![a,b,c]) = 0 := by
  let f : Fin 4 → Fin (n+1) := ![a,b,c,d]
  have hf (i : Fin 4) : simplexFace (vertexPull s f) i =
      vertexPull s (![![b,c,d], ![a,c,d], ![a,b,d], ![a,b,c]] i) := by
    rw [simplexFace_eq_vertexPull, vertexPull_comp]
    apply congrArg (vertexPull s)
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  have h := hφ (vertexPull s f) (fun _ => hs _)
  simp only [hf, Fin.sum_univ_succ] at h
  change (-1 : ℚ)^0 * φ (vertexPull s ![b,c,d]) +
    ((-1 : ℚ)^1 * φ (vertexPull s ![a,c,d]) +
    ((-1 : ℚ)^2 * φ (vertexPull s ![a,b,d]) +
    ((-1 : ℚ)^3 * φ (vertexPull s ![a,b,c]) + 0))) = 0 at h
  linarith

noncomputable def normalizationEdge (φ : Simplex 2 E → ℚ) (s : Simplex 1 E) : ℚ :=
  φ (vertexPull s (fun _ => 0))

/-- Subtracting the value on the constant triangle at the middle vertex removes
degenerate triangles. This is a coboundary correction even on unnormalized chains. -/
noncomputable def normalizeTwo (φ : Simplex 2 E → ℚ) (s : Simplex 2 E) : ℚ :=
  φ s - φ (vertexPull s (fun _ => 1))

theorem normalization_coboundary (φ : Simplex 2 E → ℚ) (s : Simplex 2 E) :
    φ s - normalizeTwo φ s = coboundaryOne (normalizationEdge φ) s := by
  simp only [normalizeTwo, coboundaryOne, normalizationEdge, simplexFace_eq_vertexPull, vertexPull_comp]
  change φ s - (φ s - φ (vertexPull s (fun _ => 1))) =
    φ (vertexPull s (fun _ => 1)) - φ (vertexPull s (fun _ => 0)) +
    φ (vertexPull s (fun _ => 0))
  abel

theorem normalizeTwo_closed {X : Set E} {φ : Simplex 2 E → ℚ}
    (hφ : IsTwoCocycleOn X φ) : IsTwoCocycleOn X (normalizeTwo φ) := by
  intro s hs
  have h := hφ s hs
  simp only [normalizeTwo, Fin.sum_univ_succ] at h ⊢
  simp only [simplexFace_eq_vertexPull, vertexPull_comp] at h ⊢
  norm_num at h ⊢
  have e₁ : (Fin.succ ∘ (fun _ : Fin 3 => (1 : Fin 3))) =
      (Fin.succAbove (1 : Fin 4) ∘ (fun _ : Fin 3 => 1)) := rfl
  have e₂ : (Fin.succAbove (2 : Fin 4) ∘ (fun _ : Fin 3 => (1 : Fin 3))) =
      ((Fin.succ (2 : Fin 3)).succAbove ∘ (fun _ : Fin 3 => 1)) := rfl
  rw [e₁, e₂]
  linear_combination h

theorem normalizeTwo_cap {X : Set E} {φ : Simplex 2 E → ℚ} (hφ : IsTwoCocycleOn X φ) :
    capFourHomology X φ hφ = capFourHomology X (normalizeTwo φ) (normalizeTwo_closed hφ) :=
  capFourHomology_eq_of_coboundary X _ _ _ _ _ (fun s _ => normalization_coboundary φ s)

theorem normalizeTwo_repeat_first {X : Set E} {φ : Simplex 2 E → ℚ} (hφ : IsTwoCocycleOn X φ)
    {n : ℕ} (s : Simplex n E) (hs : ∀ t, s t ∈ X) (a b : Fin (n+1)) :
    normalizeTwo φ (vertexPull s ![a,a,b]) = 0 := by
  have h := cocycle_four_vertices hφ s hs a a a b
  simp only [normalizeTwo, vertexPull_comp]
  have e : (![a,a,b] : Fin 3 → Fin (n+1)) ∘ (fun _ : Fin 3 => 1) = ![a,a,a] := by
    funext j; fin_cases j <;> rfl
  rw [e]
  linarith

theorem normalizeTwo_repeat_last {X : Set E} {φ : Simplex 2 E → ℚ} (hφ : IsTwoCocycleOn X φ)
    {n : ℕ} (s : Simplex n E) (hs : ∀ t, s t ∈ X) (a b : Fin (n+1)) :
    normalizeTwo φ (vertexPull s ![a,b,b]) = 0 := by
  have h := cocycle_four_vertices hφ s hs a b b b
  simp only [normalizeTwo, vertexPull_comp]
  have e : (![a,b,b] : Fin 3 → Fin (n+1)) ∘ (fun _ : Fin 3 => 1) = ![b,b,b] := by
    funext j; fin_cases j <;> rfl
  rw [e]
  linarith

end OMA.SegreChains
