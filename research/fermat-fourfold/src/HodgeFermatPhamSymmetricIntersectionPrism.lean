import HodgeFermatPhamLocalEvaluationCaps
import HodgeSegreFourfold

/-! Explicit singular five-chains for the orientation change obtained by
transposing the second and fourth vertices of the ordered Pham chambers. -/
namespace OMA.FermatFourfold.Pham.SymmetricIntersection
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains OMA.SegreGeometry
open OMA.SegreProducts LocalEvaluation PlaneTransport
noncomputable section

abbrev τ : Equiv.Perm (Fin 5) := Equiv.swap 1 3

/-- The normalized Pham chain with an arbitrary vertex list, allowing repeats. -/
def sheet {k : ℕ} (f : Fin (k+1) → Fin 5) : Chain k (HSpace 5) :=
  ∑ s : Finset (Fin 5), Finsupp.single (vertexPull (normalizedChamber s) f) ((-1 : ℚ)^s.card)

theorem sheet_supported {k : ℕ} (f : Fin (k+1) → Fin 5) : ChainIn cubic (sheet f) := by
  apply (chainsIn cubic k).sum_mem
  intro s _
  have h : ∀ t, vertexPull (normalizedChamber s) f t ∈ cubic := fun t =>
    (normalizeCubic (yangYuPlane 0) ⟨_,positiveChamber_mem_cubic s (_root_.stdSimplex.map f t)⟩).property
  simpa only [unitChain,Finsupp.smul_single,smul_eq_mul,mul_one] using
    (chainsIn cubic k).smul_mem ((-1 : ℚ)^s.card) (unitChain_in _ h)

private def toggle (i : Fin 5) (s : Finset (Fin 5)) := if i ∈ s then s.erase i else insert i s

private theorem toggle_at_zero (i : Fin 5) (s : Finset (Fin 5)) (t : BarySimplex 4) (hi : t.val i = 0) :
    normalizedChamber (toggle i s) t = normalizedChamber s t := by
  have h : positiveVector (toggle i s) t = positiveVector s t := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      by_cases hj : j = i
      · subst j
        simp [positiveVector,realCoordinates,numerators,bary_affine,hi]
      · by_cases hs : i ∈ s <;> simp [positiveVector,positivePhase,toggle,hs,hj]
  have e := (dsOrderedChamber_false_rep (toggle i s) t).trans ((congrArg projPt h).trans
    (dsOrderedChamber_false_rep s t).symm)
  exact congrArg (fun x : cubic => (normalizeCubic (yangYuPlane 0) x).val) (Subtype.ext e)

private theorem sheet_miss {k : ℕ} (f : Fin (k+1) → Fin 5) (i : Fin 5) (hi : ∀ j, f j ≠ i) :
    sheet f = 0 := by
  unfold sheet
  refine Finset.sum_involution (fun s _ => toggle i s) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro s _
    have e : vertexPull (normalizedChamber (toggle i s)) f = vertexPull (normalizedChamber s) f := by
      ext t : 1
      apply toggle_at_zero
      change (FunOnFinite.linearMap ℝ ℝ f t.val) i = 0
      simp [FunOnFinite.linearMap_apply_apply,hi]
    rw [e,← Finsupp.single_add]
    have hc : (-1 : ℚ)^s.card + (-1 : ℚ)^(toggle i s).card = 0 := by
      by_cases hs : i ∈ s
      · have ht := Finset.card_erase_add_one hs
        simp only [toggle,if_pos hs]
        nth_rw 1 [← ht]
        rw [pow_succ]; ring
      · simp [toggle,hs,pow_succ]
    rw [hc,Finsupp.single_zero]
  · intro s _ _ he
    by_cases hi : i ∈ s <;> simpa [toggle,hi] using congrArg (i ∈ ·) he
  · intro s _
    by_cases hi : i ∈ s <;> simp [toggle,hi]

private theorem sheet_boundary (f : Fin 6 → Fin 5) :
    boundary 4 (sheet f) = ∑ i : Fin 6, ((-1 : ℚ)^i.val) • sheet (f ∘ i.succAbove) := by
  simp only [sheet,map_sum,boundary_single,Finset.smul_sum,Finsupp.smul_single,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s _
  rw [simplexFace_eq_vertexPull,vertexPull_comp,mul_comm]

private abbrev p0 : Fin 5 → Fin 5 := ![0,1,2,3,4]
private abbrev p1 : Fin 5 → Fin 5 := ![0,2,1,3,4]
private abbrev p2 : Fin 5 → Fin 5 := ![0,2,3,1,4]
private abbrev p3 : Fin 5 → Fin 5 := ![0,3,2,1,4]
private abbrev w0 : Fin 6 → Fin 5 := ![0,1,2,1,3,4]
private abbrev w1 : Fin 6 → Fin 5 := ![0,2,1,3,1,4]
private abbrev w2 : Fin 6 → Fin 5 := ![0,2,3,2,1,4]

private theorem boundary0 : boundary 4 (sheet w0) = -sheet p0 - sheet p1 := by
  rw [sheet_boundary,Fin.sum_univ_six]
  rw [sheet_miss (w0 ∘ (0 : Fin 6).succAbove) 0 (by decide)]
  rw [show (w0 ∘ (1 : Fin 6).succAbove) = p1 by decide]
  rw [sheet_miss (w0 ∘ (2 : Fin 6).succAbove) 2 (by decide)]
  rw [show (w0 ∘ (3 : Fin 6).succAbove) = p0 by decide]
  rw [sheet_miss (w0 ∘ (4 : Fin 6).succAbove) 3 (by decide)]
  rw [sheet_miss (w0 ∘ (5 : Fin 6).succAbove) 4 (by decide)]
  norm_num
  abel

private theorem boundary1 : boundary 4 (sheet w1) = sheet p1 + sheet p2 := by
  rw [sheet_boundary,Fin.sum_univ_six]
  rw [sheet_miss (w1 ∘ (0 : Fin 6).succAbove) 0 (by decide)]
  rw [sheet_miss (w1 ∘ (1 : Fin 6).succAbove) 2 (by decide)]
  rw [show (w1 ∘ (2 : Fin 6).succAbove) = p2 by decide]
  rw [sheet_miss (w1 ∘ (3 : Fin 6).succAbove) 3 (by decide)]
  rw [show (w1 ∘ (4 : Fin 6).succAbove) = p1 by decide]
  rw [sheet_miss (w1 ∘ (5 : Fin 6).succAbove) 4 (by decide)]
  norm_num
  abel

private theorem boundary2 : boundary 4 (sheet w2) = -sheet p2 - sheet p3 := by
  rw [sheet_boundary,Fin.sum_univ_six]
  rw [sheet_miss (w2 ∘ (0 : Fin 6).succAbove) 0 (by decide)]
  rw [show (w2 ∘ (1 : Fin 6).succAbove) = p3 by decide]
  rw [sheet_miss (w2 ∘ (2 : Fin 6).succAbove) 3 (by decide)]
  rw [show (w2 ∘ (3 : Fin 6).succAbove) = p2 by decide]
  rw [sheet_miss (w2 ∘ (4 : Fin 6).succAbove) 1 (by decide)]
  rw [sheet_miss (w2 ∘ (5 : Fin 6).succAbove) 4 (by decide)]
  norm_num
  abel

/-- A supported bounding chain: exchanging homogeneous coordinates 2 and 4
reverses the orientation of the signed fundamental four-cycle. -/
theorem swap_bounds : ∃ b : Chain 5 (HSpace 5), ChainIn cubic b ∧
    boundary 4 b = sheet (id : Fin 5 → Fin 5) + sheet τ := by
  refine ⟨-(sheet w0 + sheet w1 + sheet w2), (chainsIn cubic 5).neg_mem
    ((chainsIn cubic 5).add_mem ((chainsIn cubic 5).add_mem (sheet_supported w0) (sheet_supported w1))
      (sheet_supported w2)), ?_⟩
  rw [map_neg,map_add,map_add,boundary0,boundary1,boundary2,
    show (id : Fin 5 → Fin 5) = p0 by decide,show (τ : Fin 5 → Fin 5) = p3 by decide]
  abel

end
end OMA.FermatFourfold.Pham.SymmetricIntersection
