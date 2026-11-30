import HodgeSegreProjectorEmbedding
import HodgeSegreProductCW
import HodgeFiniteCWImage
import HodgeSegreHodgeCase

namespace OMA.RectangularSegre

open OMA.S_wp_hodge_conjecture OMA.ProjectiveProduct Topology

noncomputable section

private def tensorMap (m n : ℕ) : C(HSpace m × HSpace n,HSpace (ambient m n)) :=
  ⟨tensor,continuous_tensor⟩

private def factorMap (m n : ℕ) : C(HSpace (ambient m n),HSpace m × HSpace n) :=
  ⟨factors m n,continuous_factors m n⟩

/-- The finite product CW structure transported to the actual Segre image in
the ambient projector space of the official statement. -/
@[instance_reducible] def embeddedCW (m n : ℕ) : CWComplex (carrier m n) := by
  let _ := projectiveProductCW m n
  let _ := projectiveProductCW_finite m n
  exact OMA.FiniteCWImage.imageCW (space m n) (carrier m n) (tensorMap m n)
    (factorMap m n) tensor_mapsTo factors_mapsTo (fun p hp => factors_tensor p hp)
    (fun x hx => tensor_factors x hx)

theorem embeddedCW_finite (m n : ℕ) :
    letI := embeddedCW m n
    CWComplex.Finite (carrier m n) := by
  let _ := projectiveProductCW m n
  let _ := projectiveProductCW_finite m n
  exact OMA.FiniteCWImage.image_finite (space m n) (carrier m n) (tensorMap m n)
    (factorMap m n) tensor_mapsTo factors_mapsTo (fun p hp => factors_tensor p hp)
    (fun x hx => tensor_factors x hx)

theorem embedded_skeleton_image (m n d : ℕ) :
    letI := projectiveProductCW m n
    letI := embeddedCW m n
    (CWComplex.skeleton (carrier m n) (d : ℕ∞) : Set (HSpace (ambient m n))) =
      tensor (m := m) (n := n) '' (CWComplex.skeleton (space m n) (d : ℕ∞) : Set (HSpace m × HSpace n)) := by
  let _ := projectiveProductCW m n
  let _ := projectiveProductCW_finite m n
  exact OMA.FiniteCWImage.image_skeleton_eq (space m n) (carrier m n) (tensorMap m n)
    (factorMap m n) tensor_mapsTo factors_mapsTo (fun p hp => factors_tensor p hp)
    (fun x hx => tensor_factors x hx) d

theorem product_skeleton_mapsTo_flagSupport (m n k : ℕ) :
    letI := projectiveProductCW m n
    Set.MapsTo tensor (CWComplex.skeleton (space m n) ((2*k : ℕ) : ℕ∞) : Set _)
      (flagSupport m n k) := by
  intro p hp
  obtain ⟨i,j,hij,⟨u,hu,eu,zu⟩,⟨v,hv,ev,zv⟩⟩ := skeleton_coordinates m n k hp
  have e : (projPt u,projPt v) = p := Prod.ext eu ev
  rw [← e, ← projPt_segreVector]
  exact projPt_segreVector_mem_flag u v hu hv hij zu zv

theorem embedded_skeleton_subset (m n k : ℕ) :
    letI := embeddedCW m n
    (CWComplex.skeleton (carrier m n) ((2*k : ℕ) : ℕ∞) : Set _) ⊆ flagSupport m n k := by
  let _ := projectiveProductCW m n
  let _ := embeddedCW m n
  rw [embedded_skeleton_image m n (2*k)]
  exact Set.image_subset_iff.mpr (product_skeleton_mapsTo_flagSupport m n k)

/-- A single algebraic support for every rational 2k-cycle of the Segre image,
with a bounding (2k+1)-chain inside that same image. -/
theorem all_even_cycle_support (m n k : ℕ) (c : Chain (2*k) (HSpace (ambient m n)))
    (hin : ChainIn (carrier m n) c) (hc : IsCycle c) :
    flagSupport m n k ⊆ carrier m n ∧ SmallSupport (ambient m n) k (flagSupport m n k) ∧
      ∃ a : Chain (2*k) (HSpace (ambient m n)), ChainIn (flagSupport m n k) a ∧ IsCycle a ∧
        ∃ b : Chain (2*k+1) (HSpace (ambient m n)), ChainIn (carrier m n) b ∧
          boundary (2*k) b = c - a := by
  let _ := embeddedCW m n
  exact OMA.SegreAssembly.cycle_support_of_algebraic_skeleton _ _
    (flagSupport_subset m n k) (flagSupport_smallSupport m n k) (embedded_skeleton_subset m n k) c hin hc

/-- Specialization of the official Hodge support statement to all products of
two complex projective spaces in their Segre embeddings. -/
theorem segre_hodge_case (m n : ℕ) :
    SmoothProj (ambient m n) (m+n) (carrier m n) →
    ∀ k : ℕ, k ≤ m+n →
    ∀ c : Chain (2*k) (HSpace (ambient m n)), ChainIn (carrier m n) c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace (ambient m n)) (2*k),
      OffDiagonalTest (carrier m n) (m+n) k ω → period ω c = 0) →
    ∃ Y : Set (HSpace (ambient m n)), Y ⊆ carrier m n ∧ SmallSupport (ambient m n) k Y ∧
      ∃ a : Chain (2*k) (HSpace (ambient m n)), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2*k+1) (HSpace (ambient m n)), ChainIn (carrier m n) b ∧
          boundary (2*k) b = c - a := by
  intro _ k _ c hin _ hc _
  exact ⟨flagSupport m n k, all_even_cycle_support m n k c hin hc⟩

end
end OMA.RectangularSegre
