import HodgeEmbeddedCaps

namespace OMA.SegreTransport
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {X : Set E} {Y : Set F}

/-- Pull a two-cochain along a map of carrier subtypes. Only triangles supported
in X enter the homology and the closedness condition on X. -/
noncomputable def pullOnCarrier (f : C(X,Y)) (φ : Simplex 2 F → ℚ) (s : Simplex 2 E) : ℚ := by
  classical
  exact if hs : ∀ t, s t ∈ X then φ (imageSimplexOn f s hs) else 0

theorem pullOnCarrier_apply (f : C(X,Y)) (φ : Simplex 2 F → ℚ) (s : Simplex 2 E)
    (hs : ∀ t, s t ∈ X) : pullOnCarrier f φ s = φ (imageSimplexOn f s hs) := by
  simp [pullOnCarrier,hs]

theorem pullOnCarrier_closed (f : C(X,Y)) {φ : Simplex 2 F → ℚ} (hφ : IsTwoCocycleOn Y φ) :
    IsTwoCocycleOn X (pullOnCarrier f φ) := by
  classical
  intro s hs
  have e (i : Fin 4) : pullOnCarrier f φ (simplexFace s i) =
      φ (simplexFace (imageSimplexOn f s hs) i) :=
    pullOnCarrier_apply f φ _ (fun t => hs _)
  simp only [e]
  exact hφ (imageSimplexOn f s hs) (fun t => (f ⟨s t,hs t⟩).property)

theorem cap_pullOnCarrier (f : C(X,Y)) {φ : Simplex 2 F → ℚ} (hφ : IsTwoCocycleOn Y φ)
    (u : FourHomology X) :
    capFourHomology Y φ hφ (moveFourHomology f u) =
      moveTwoHomology f (capFourHomology X (pullOnCarrier f φ) (pullOnCarrier_closed f hφ) u) :=
  move_cap_class f _ hφ (fun s hs => (pullOnCarrier_apply f φ s hs).symm) u

end OMA.SegreTransport
