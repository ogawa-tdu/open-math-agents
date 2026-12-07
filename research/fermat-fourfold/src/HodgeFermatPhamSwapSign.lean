import HodgeFermatPhamRowSwap
import HodgeFermatPhamSwapSignPrism

/-! The action of a transposition of any two non-anchor homogeneous
coordinates on the base ordered Pham class in the official fourth homology. -/
namespace OMA.FermatFourfold.Pham.RowSwap
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains OMA.SegreGeometry OMA.SegreProducts
open SecondSwap
noncomputable section

private abbrev swap5 (a b : Fin 5) := Equiv.swap a b
private abbrev swap6 (a b : Fin 5) := Equiv.swap a.succ b.succ
private def flip (a b : Fin 5) (s : Finset (Fin 5)) := Finset.univ.filter fun j => swap5 a b j ∈ s

private def permSets (a b : Fin 5) : Equiv.Perm (Finset (Fin 5)) :=
  let hi : Function.Involutive (flip a b) := by
    intro s
    ext j
    simp [flip,swap5]
  ⟨flip a b,flip a b,hi,hi⟩

private theorem swap_parameter (a b : Fin 5) (t : BarySimplex 4) (j : Fin 5) :
    (_root_.stdSimplex.map (swap5 a b) t).val j = t.val (swap5 a b j) := by
  change (FunOnFinite.linearMap ℝ ℝ (swap5 a b) t.val) j = _
  have hi (i : Fin 5) : swap5 a b i = j ↔ i = swap5 a b j :=
    ⟨fun h => by simp [← h,swap5],fun h => by simp [h,swap5]⟩
  simp [FunOnFinite.linearMap_apply_apply,Finset.sum_filter,hi]

private theorem swap_radii (a b : Fin 5) (t : BarySimplex 4) (j : Fin 5) :
    realCoordinates (affine (_root_.stdSimplex.map (swap5 a b) t)) j =
      realCoordinates (affine t) (swap5 a b j) := by
  have hm : mass (affine (_root_.stdSimplex.map (swap5 a b) t)) = mass (affine t) := by
    simp only [mass,bary_affine]
    exact (congrArg (fun u : Fin 5 → ℝ => ∑ i, u i ^ 6) (funext (swap_parameter a b t))).trans
      (Equiv.sum_comp (swap5 a b) (fun i => t.val i ^ 6))
  simp only [realCoordinates,numerators,bary_affine,height,hm]
  exact congrArg (fun x : ℝ => (height (affine t))⁻¹ * x^2) (swap_parameter a b t j)

private theorem chamber_swap (a b : Fin 5) (s : Finset (Fin 5)) :
    imageSimplexOn (permute (swap6 a b)) (dsOrderedChamber false s) (chamber_supported false s) =
      vertexPull (dsOrderedChamber false (flip a b s)) (swap5 a b) := by
  ext t : 1
  change (permute (swap6 a b) ⟨_,chamber_supported false s t⟩).val =
    dsOrderedChamber false (flip a b s) (_root_.stdSimplex.map (swap5 a b) t)
  rw [permute_rep _ _ (chamber_coordinates false s t).symm,chamber_coordinates]
  apply congrArg projPt
  funext k
  cases k using Fin.cases with
  | zero =>
    have hz : ∀ i j : Fin 5, swap6 i j 0 = 0 := by decide
    rw [hz]
    rfl
  | succ j =>
    have hs : ∀ u v k : Fin 5, swap6 u v k.succ = (swap5 u v k).succ := by decide
    rw [hs,chamberCoordinates_succ,chamberCoordinates_succ,swap_radii]
    simp [flip]

private theorem original_chain : (dsOrderedCycle false).val = sheets false (id : Fin 5 → Fin 5) := by
  rw [dsOrderedCycle_chain,sheets]
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg (fun c : Simplex 4 (HSpace 5) => Finsupp.single c ((-1 : ℚ)^s.card))
  ext t : 1
  apply congrArg (dsOrderedChamber false s)
  apply Subtype.ext
  funext j
  change t.val j = (FunOnFinite.linearMap ℝ ℝ id t.val) j
  simp

private theorem exchanged_chain (a b : Fin 5) :
    (moveFourCycles (permute (swap6 a b)) (dsOrderedCycle false)).val = sheets false (swap5 a b) := by
  change moveChain _ 4 (dsOrderedCycle false).val = _
  rw [dsOrderedCycle_chain,map_sum,sheets]
  rw [← Equiv.sum_comp (permSets a b) (fun s : Finset (Fin 5) =>
    Finsupp.single (vertexPull (dsOrderedChamber false s) (swap5 a b)) ((-1 : ℚ)^s.card))]
  apply Finset.sum_congr rfl
  intro s _
  rw [moveChain_single_on _ _ (chamber_supported false s),chamber_swap]
  have hc : ∀ u v : Fin 5, ∀ S, (flip u v S).card = S.card := by decide
  change Finsupp.single _ _ = Finsupp.single (vertexPull (dsOrderedChamber false (flip a b s)) (swap5 a b))
    ((-1 : ℚ)^(flip a b s).card)
  rw [hc]

/-- A singular five-chain supported on the cubic bounds the sum of the
coordinate-exchanged base cycle and the original base cycle. -/
theorem ordered_base_swap_bounds (a b : Fin 5) (hab : a ≠ b) :
    ∃ c : Chain 5 (HSpace 5), ChainIn cubic c ∧
      boundary 4 c = (moveFourCycles (permute (Equiv.swap a.succ b.succ)) (dsOrderedCycle false)).val +
        (dsOrderedCycle false).val := by
  obtain ⟨c,hc,he⟩ := parameter_swap_bounds false a b hab
  exact ⟨c,hc,he.trans (by rw [exchanged_chain,original_chain])⟩

/-- All ten transpositions fixing the anchor act by −1 on the base Pham class. -/
theorem ordered_base_swap_neg (a b : Fin 5) (hab : a ≠ b) :
    moveFourHomology (permute (Equiv.swap a.succ b.succ)) (dsOrderedClass false) = -(dsOrderedClass false) := by
  change fourCycleClass cubic (moveFourCycles _ (dsOrderedCycle false)) = -(fourCycleClass cubic _)
  rw [← map_neg]
  apply (fourCycleClass_eq_iff _ _).mpr
  obtain ⟨c,hc,he⟩ := ordered_base_swap_bounds a b hab
  exact ⟨c,hc,he.trans (sub_neg_eq_add _ _).symm⟩

end
end OMA.FermatFourfold.Pham.RowSwap
