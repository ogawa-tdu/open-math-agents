import HodgeFermatIntegralAffineRepresentatives
import HodgeChernIntegral
import HodgeProjectivePlaneDegreeCheck

/-! The square of the hyperplane class takes integer values on integral homology. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains OMA.Chern
open OMA.SegreGeometry OMA.IntegralChains OMA.IntegralSingular OMA.ProjectivePlaneDegree
noncomputable section

private theorem chainValue_rat_integral {E : Type} [TopologicalSpace E] {k : ℕ}
    (f : Simplex k E → ℤ) (z : ZChain k E) :
    ∃ m : ℤ, chainValue (fun s => (f s : ℚ)) (rat z) = m := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u+v,by simp only [map_add,hu,hv,Int.cast_add]⟩
  | single s q =>
    exact ⟨q * f s, by rw [rat_single,chainValue_single,Int.cast_mul]⟩

/-- Replace both factors in the Alexander–Whitney square by the integer
Chern cocycle. The change of frame contributes a coboundary on the carrier. -/
theorem integral_chern_square {n : ℕ} {X : Set (HSpace n)} (F : FrameSystem X)
    (y : (standardZ X).homology 4) :
    ∃ m : ℤ, cupSquareDegree (chernCochain_closed F) (integralToSupported X y) = m := by
  let η (s : Simplex 2 (HSpace n)) : ℚ := integralCochain F s
  have hη : IsTwoCocycleOn X η := by
    intro s hs
    dsimp [η]
    exact_mod_cast integralCochain_closed F s hs
  have heq := cupSquareDegree_eq_of_coboundary hη (chernCochain_closed F) (endpointOne F)
    (fun s hs => by dsimp [η]; linarith [chernCochain_integral F hs])
  obtain ⟨c,hc,z,hz⟩ := AffineSkeleton.integralToSupported_representative X y
  rw [← heq, ← hc]
  change ∃ m : ℤ, (cupTwoCocycle hη hη).val ⟨c.val,c.property.1⟩ = m
  rw [cupTwoCocycle_apply]
  change ∃ m : ℤ, chainValue (fun s => η (frontTwo s) * η (backTwo s)) c.val = m
  rw [← hz]
  simpa only [η,Int.cast_mul] using
    chainValue_rat_integral (fun s => integralCochain F (frontTwo s) * integralCochain F (backTwo s)) z

theorem integral_plane_square (y : (standardZ projectorPlane).homology 4) :
    ∃ n : ℤ, hyperplaneSquareDegree (integralToSupported projectorPlane y) = n :=
  integral_chern_square planeFrameSystem y

end
end OMA.FermatFourfold.Pham
