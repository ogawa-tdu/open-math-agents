import HodgeFermatPhamSecondSwap
import HodgeFermatPhamSecondSwapOrientationPrism

/-! The homogeneous transposition (1 3) reverses both ordered Pham classes.
It exchanges two real barycentric parameters and fixes the rotated axis. -/
namespace OMA.FermatFourfold.Pham.SecondSwap
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains OMA.SegreGeometry OMA.SegreProducts
noncomputable section

private def flip (s : Finset (Fin 5)) := Finset.univ.filter fun j => barySwap j ∈ s

private def permSets : Equiv.Perm (Finset (Fin 5)) := ⟨flip,flip,by decide,by decide⟩

private theorem swap_parameter (t : BarySimplex 4) (j : Fin 5) :
    (_root_.stdSimplex.map barySwap t).val j = t.val (barySwap j) := by
  change (FunOnFinite.linearMap ℝ ℝ barySwap t.val) j = _
  simp only [FunOnFinite.linearMap_apply_apply,Finset.sum_filter]
  fin_cases j <;> simp (config := {decide := true}) [barySwap,Fin.sum_univ_succ,Equiv.swap_apply_def]

private theorem swap_radii (t : BarySimplex 4) (j : Fin 5) :
    realCoordinates (affine (_root_.stdSimplex.map barySwap t)) j =
      realCoordinates (affine t) (barySwap j) := by
  have hm : mass (affine (_root_.stdSimplex.map barySwap t)) = mass (affine t) := by
    simp only [mass,bary_affine]
    exact (congrArg (fun u : Fin 5 → ℝ => ∑ i, u i ^ 6) (funext (swap_parameter t))).trans
      (Equiv.sum_comp barySwap (fun i => t.val i ^ 6))
  simp only [realCoordinates,numerators,bary_affine,height,hm]
  exact congrArg (fun a : ℝ => (height (affine t))⁻¹ * a^2) (swap_parameter t j)

private theorem chamber_swap (b : Bool) (s : Finset (Fin 5)) :
    imageSimplexOn onCubic (dsOrderedChamber b s) (chamber_supported b s) =
      vertexPull (dsOrderedChamber b (flip s)) barySwap := by
  ext t : 1
  change ambient (dsOrderedChamber b s t) = dsOrderedChamber b (flip s) (_root_.stdSimplex.map barySwap t)
  rw [chamber_coordinates,ambient_rep,chamber_coordinates]
  apply congrArg projPt
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    have hσ : ∀ k : Fin 5, σ k.succ = (barySwap k).succ := by decide
    have hr : ∀ k : Fin 5, (barySwap k).succ = 5 ↔ k.succ = 5 := by decide
    rw [hσ,chamberCoordinates_succ,chamberCoordinates_succ,swap_radii]
    simp [hr,flip]

private theorem original_chain (b : Bool) :
    (dsOrderedCycle b).val = sheets b (id : Fin 5 → Fin 5) := by
  rw [dsOrderedCycle_chain,sheets]
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg (fun c : Simplex 4 (HSpace 5) => Finsupp.single c ((-1 : ℚ)^s.card))
  ext t : 1
  apply congrArg (dsOrderedChamber b s)
  apply Subtype.ext
  funext j
  change t.val j = (FunOnFinite.linearMap ℝ ℝ id t.val) j
  simp

private theorem exchanged_chain (b : Bool) :
    (moveFourCycles onCubic (dsOrderedCycle b)).val = sheets b barySwap := by
  change moveChain onCubic 4 (dsOrderedCycle b).val = _
  rw [dsOrderedCycle_chain,map_sum,sheets]
  rw [← Equiv.sum_comp permSets (fun s : Finset (Fin 5) =>
    Finsupp.single (vertexPull (dsOrderedChamber b s) barySwap) ((-1 : ℚ)^s.card))]
  apply Finset.sum_congr rfl
  intro s _
  rw [moveChain_single_on _ _ (chamber_supported b s),chamber_swap]
  have hc : ∀ a, (flip a).card = a.card := by decide
  change Finsupp.single _ _ = Finsupp.single (vertexPull (dsOrderedChamber b (flip s)) barySwap)
    ((-1 : ℚ)^(flip s).card)
  rw [hc]

/-- A bounding chain in the actual cubic for the signed sum of the
geometrically exchanged cycle and its original ordered representative. -/
theorem ordered_bounds (b : Bool) : ∃ c : Chain 5 (HSpace 5), ChainIn cubic c ∧
    boundary 4 c = (moveFourCycles onCubic (dsOrderedCycle b)).val + (dsOrderedCycle b).val := by
  obtain ⟨c,hc,he⟩ := swap_bounds b
  exact ⟨c,hc,he.trans (by rw [original_chain,exchanged_chain]; exact add_comm _ _)⟩

/-- On the official fourth homology, the homogeneous-coordinate exchange
`z₁ ↔ z₃` reverses both the base Pham class and its fifth-coordinate rotation. -/
theorem ordered_neg (b : Bool) :
    moveFourHomology onCubic (dsOrderedClass b) = -(dsOrderedClass b) := by
  change fourCycleClass cubic (moveFourCycles onCubic (dsOrderedCycle b)) = -(fourCycleClass cubic (dsOrderedCycle b))
  rw [← map_neg]
  apply (fourCycleClass_eq_iff _ _).mpr
  obtain ⟨c,hc,he⟩ := ordered_bounds b
  exact ⟨c,hc,he.trans (sub_neg_eq_add _ _).symm⟩

end
end OMA.FermatFourfold.Pham.SecondSwap
