import HodgeSegreAlgebraicSkeleton
import HodgeSkeletalSupport

namespace OMA.SegreAssembly

open OMA.S_wp_hodge_conjecture OMA.SegreGeometry OMA.SegreSkeleton Topology

/-- A CW structure gives the required algebraic-support conclusion in degree
2k whenever its real 2k-skeleton lies in an algebraic support of dimension ≤ k. -/
theorem cycle_support_of_algebraic_skeleton {n k : ℕ} (X Y : Set (HSpace n))
    [CWComplex X] (hsub : Y ⊆ X) (hsmall : SmallSupport n k Y)
    (hsk : (CWComplex.skeleton X ((2*k : ℕ) : ℕ∞) : Set (HSpace n)) ⊆ Y)
    (c : Chain (2*k) (HSpace n)) (hin : ChainIn X c) (hc : IsCycle c) :
    Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2*k+1) (HSpace n), ChainIn X b ∧ boundary (2*k) b = c - a := by
  obtain ⟨a,ha,hza,b,hb,he⟩ := OMA.SkeletalSupport.skeleton_support X (2*k) c hin hc
  exact ⟨hsub,hsmall,a,fun s hs t => hsk (ha s hs t),hza,b,hb,he⟩

/-- One fixed algebraic support per degree works for every supported rational
cycle of that degree, including degree zero. -/
theorem segre_all_even_cycle_support (k : ℕ) (c : Chain (2*k) (HSpace 8))
    (hin : ChainIn segreFourfold c) (hc : IsCycle c) :
    flagSupport k ⊆ segreFourfold ∧ SmallSupport 8 k (flagSupport k) ∧
      ∃ a : Chain (2*k) (HSpace 8), ChainIn (flagSupport k) a ∧ IsCycle a ∧
        ∃ b : Chain (2*k+1) (HSpace 8), ChainIn segreFourfold b ∧ boundary (2*k) b = c - a := by
  let _ := segreCW
  exact cycle_support_of_algebraic_skeleton _ _ (flagSupport_subset k)
    (flagSupport_smallSupport k) (skeleton_subset_flagSupport k) c hin hc

/-- The Left to Solve statement with n = 8, d = 4 and X the Segre image of
two projective planes, retaining the original hypotheses and all values of k. -/
theorem segre_hodge_case :
    SmoothProj 8 4 segreFourfold →
    ∀ k : ℕ, k ≤ 4 →
    ∀ c : Chain (2*k) (HSpace 8), ChainIn segreFourfold c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace 8) (2*k), OffDiagonalTest segreFourfold 4 k ω → period ω c = 0) →
    ∃ Y : Set (HSpace 8), Y ⊆ segreFourfold ∧ SmallSupport 8 k Y ∧
      ∃ a : Chain (2*k) (HSpace 8), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2*k+1) (HSpace 8), ChainIn segreFourfold b ∧ boundary (2*k) b = c - a := by
  intro _ k _ c hin _ hc _
  exact ⟨flagSupport k, segre_all_even_cycle_support k c hin hc⟩

end OMA.SegreAssembly
