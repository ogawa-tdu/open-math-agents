import HodgeSegreSpanning
import HodgeCurveEvaluation

namespace OMA.SegreTransport
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.SegreChains

variable {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
variable {X : Set E} {Y : Set F} {Z : Set G}

noncomputable def moveTwoCycles (f : C(X,Y)) : twoCycles X →ₗ[ℚ] twoCycles Y :=
  ((moveChain f 2).comp (twoCycles X).subtype).codRestrict _ fun c => by
    refine ⟨chainIn_moveChain f c.val c.property.1, ?_⟩
    change boundary 1 (moveChain f 2 c.val) = 0
    rw [← moveChain_boundary f c.val c.property.1,
      (show boundary 1 c.val = 0 from c.property.2), map_zero]

noncomputable def moveTwoHomology (f : C(X,Y)) : TwoHomology X →ₗ[ℚ] TwoHomology Y :=
  (twoBoundaries X).mapQ (twoBoundaries Y) (moveTwoCycles f) (by
    intro a ha
    obtain ⟨b,hb,e⟩ := (mem_twoBoundaries a).mp ha
    exact (mem_twoBoundaries _).mpr ⟨moveChain f 3 b, chainIn_moveChain f b hb,
      (moveChain_boundary f b hb).symm.trans (congrArg (moveChain f 2) e)⟩)

/-- Only values on triangles in the carrier are relevant to cap naturality. -/
theorem move_cap {α : Simplex 2 E → ℚ} {β : Simplex 2 F → ℚ} (f : C(X,Y))
    (h : ∀ (s : Simplex 2 E) (hs : ∀ t, s t ∈ X), β (imageSimplexOn f s hs) = α s)
    (k : ℕ) (c : Chain (k+2) E) (hc : ChainIn X c) :
    capTwo k β (moveChain f (k+2) c) = moveChain f k (capTwo k α c) := by
  classical
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  rw [← he]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hX := hc s (Finsupp.mem_support_iff.mp hs)
  rw [moveChain_single_on f s hX, capTwo_single, capTwo_single,
    moveChain_single_on f (backTwo s) (fun t => hX _)]
  have hsFront : ∀ t, frontTwo s t ∈ X := fun t => hX _
  exact congrArg (fun v => Finsupp.single (backTwo (imageSimplexOn f s hX)) (c s * v))
    (h (frontTwo s) hsFront)

theorem move_cap_class {α : Simplex 2 E → ℚ} {β : Simplex 2 F → ℚ} (f : C(X,Y))
    (hα : IsTwoCocycleOn X α) (hβ : IsTwoCocycleOn Y β)
    (h : ∀ (s : Simplex 2 E) (hs : ∀ t, s t ∈ X), β (imageSimplexOn f s hs) = α s)
    (c : FourHomology X) : capFourHomology Y β hβ (moveFourHomology f c) =
      moveTwoHomology f (capFourHomology X α hα c) := by
  obtain ⟨a,rfl⟩ := (fourBoundaries X).mkQ_surjective c
  apply congrArg (twoCycleClass Y)
  exact Subtype.ext (move_cap f h 2 a.val a.property.1)

noncomputable def segreToProduct : C(segreFourfold, ↥(projectorPlane ×ˢ projectorPlane)) :=
  ⟨fun z => ⟨(partialTraceLeft z.val, partialTraceRight z.val),
    (segre_partialTraces z.property).1, (segre_partialTraces z.property).2.1⟩,
    ((continuous_partialTraceLeft.prodMk continuous_partialTraceRight).comp
      continuous_subtype_val).subtype_mk _⟩

noncomputable def productToSegre : C(↥(projectorPlane ×ˢ projectorPlane), segreFourfold) :=
  ⟨fun xy => ⟨projectorTensor xy.val.1 xy.val.2, tensor_mem_segreFourfold xy.property.1 xy.property.2⟩,
    (continuous_projectorTensor.comp continuous_subtype_val).subtype_mk _⟩

theorem moveTwoHomology_comp (g : C(Y,Z)) (f : C(X,Y)) (c : TwoHomology X) :
    moveTwoHomology g (moveTwoHomology f c) = moveTwoHomology (g.comp f) c := by
  obtain ⟨a, rfl⟩ := (twoBoundaries X).mkQ_surjective c
  apply congrArg (twoCycleClass Z)
  exact Subtype.ext (moveChain_comp g f a.val a.property.1)

theorem moveTwoHomology_id (c : TwoHomology X) : moveTwoHomology (ContinuousMap.id X) c = c := by
  classical
  obtain ⟨a,rfl⟩ := (twoBoundaries X).mkQ_surjective c
  apply congrArg (twoCycleClass X)
  apply Subtype.ext
  change moveChain (ContinuousMap.id X) 2 a.val = a.val
  have he : (∑ s ∈ a.val.support, Finsupp.single s (a.val s)) = a.val := Finsupp.sum_single _
  rw [← he,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  exact moveChain_single_on _ s (a.property.1 s (Finsupp.mem_support_iff.mp hs)) _

theorem segre_rulings_injective : Function.Injective (moveTwoHomology productToSegre) := by
  have hh : segreToProduct.comp productToSegre = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro xy
    exact Subtype.ext (Prod.ext (partialTraceLeft_tensor _ xy.property.2)
      (partialTraceRight_tensor xy.property.1 _))
  apply Function.LeftInverse.injective (g := moveTwoHomology segreToProduct)
  intro x
  rw [moveTwoHomology_comp, hh, moveTwoHomology_id]

noncomputable def productCochain (α β : Simplex 2 (HSpace 2) → ℚ)
    (s : Simplex 2 (HSpace 2 × HSpace 2)) : ℚ :=
  α (ContinuousMap.fst.comp s) + β (ContinuousMap.snd.comp s)

/-- Candidate ambient cocycle for the Segre polarization from the two factor representatives. -/
noncomputable def embeddedCochain (α β : Simplex 2 (HSpace 2) → ℚ) (s : Simplex 2 (HSpace 8)) : ℚ :=
  α ((⟨partialTraceLeft,continuous_partialTraceLeft⟩ : C(HSpace 8,HSpace 2)).comp s) +
  β ((⟨partialTraceRight,continuous_partialTraceRight⟩ : C(HSpace 8,HSpace 2)).comp s)

theorem sum_pull_closed {φ ψ : Simplex 2 E → ℚ} (hφ : IsTwoCocycleOn X φ)
    (hψ : IsTwoCocycleOn X ψ) : IsTwoCocycleOn X (fun s => φ s + ψ s) := by
  intro s hs
  simp only [mul_add, Finset.sum_add_distrib, hφ s hs, hψ s hs, add_zero]

theorem embedded_closed {α β : Simplex 2 (HSpace 2) → ℚ}
    (hα : IsTwoCocycleOn projectorPlane α) (hβ : IsTwoCocycleOn projectorPlane β) :
    IsTwoCocycleOn segreFourfold (embeddedCochain α β) :=
  sum_pull_closed
    (pullTriangle_closed (⟨partialTraceLeft,continuous_partialTraceLeft⟩ : C(HSpace 8,HSpace 2))
      (fun _ h => (segre_partialTraces h).1) hα)
    (pullTriangle_closed (⟨partialTraceRight,continuous_partialTraceRight⟩ : C(HSpace 8,HSpace 2))
      (fun _ h => (segre_partialTraces h).2.1) hβ)

theorem product_closed {α β : Simplex 2 (HSpace 2) → ℚ}
    (hα : IsTwoCocycleOn projectorPlane α) (hβ : IsTwoCocycleOn projectorPlane β) :
    IsTwoCocycleOn (projectorPlane ×ˢ projectorPlane) (productCochain α β) :=
  sum_pull_closed (pullTriangle_closed ContinuousMap.fst (fun _ h => h.1) hα)
    (pullTriangle_closed ContinuousMap.snd (fun _ h => h.2) hβ)

theorem segre_cap_transport {α β : Simplex 2 (HSpace 2) → ℚ}
    (hα : IsTwoCocycleOn projectorPlane α) (hβ : IsTwoCocycleOn projectorPlane β)
    (u : FourHomology (projectorPlane ×ˢ projectorPlane)) :
    capFourHomology _ (embeddedCochain α β) (embedded_closed hα hβ) (moveFourHomology productToSegre u) =
      moveTwoHomology productToSegre (capFourHomology _ (productCochain α β) (product_closed hα hβ) u) := by
  apply move_cap_class
  intro s hs
  apply congrArg₂ (· + ·)
  · apply congrArg α
    apply ContinuousMap.ext
    intro t
    exact partialTraceLeft_tensor _ (hs t).2
  · apply congrArg β
    apply ContinuousMap.ext
    intro t
    exact partialTraceRight_tensor (hs t).1 _

end OMA.SegreTransport
