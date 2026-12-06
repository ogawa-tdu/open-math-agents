import HodgeFermatPhamSymmetricIntersectionPrism
import HodgeFermatPhamFirstPositiveIntersection

/-! Interchanging the second and fourth homogeneous coordinates carries
the first Yang–Yu plane to plane 13 and reverses the ordered Pham class. -/
namespace OMA.FermatFourfold.Pham.SymmetricIntersection
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains OMA.SegreGeometry
open OMA.SegreProducts PlaneTransport LocalEvaluation
noncomputable section

private def flip (s : Finset (Fin 5)) := Finset.univ.filter fun j => τ j ∈ s

private def permSets : Equiv.Perm (Finset (Fin 5)) := ⟨flip,flip,by decide,by decide⟩

private theorem phase_flip (s : Finset (Fin 5)) (j : Fin 5) :
    positivePhase (flip s) j = positivePhase s (τ j) := by simp [positivePhase,flip]

private theorem swap_parameter (t : BarySimplex 4) (j : Fin 5) :
    (_root_.stdSimplex.map τ t).val j = t.val (τ j) := by
  change (FunOnFinite.linearMap ℝ ℝ τ t.val) j = _
  simp only [FunOnFinite.linearMap_apply_apply,Finset.sum_filter]
  fin_cases j <;> simp (config := {decide := true}) [τ,Fin.sum_univ_succ,Equiv.swap_apply_def]

private theorem swap_radii (t : BarySimplex 4) (j : Fin 5) :
    realCoordinates (affine (_root_.stdSimplex.map τ t)) j = realCoordinates (affine t) (τ j) := by
  have hm : mass (affine (_root_.stdSimplex.map τ t)) = mass (affine t) := by
    simp only [mass,bary_affine]
    exact (congrArg (fun u : Fin 5 → ℝ => ∑ i, u i ^ 6) (funext (swap_parameter t))).trans
      (Equiv.sum_comp τ (fun i => t.val i ^ 6))
  simp only [realCoordinates,numerators,bary_affine,height,hm]
  exact congrArg (fun a : ℝ => (height (affine t))⁻¹ * a^2) (swap_parameter t j)

private def normalized13 (s : Finset (Fin 5)) :=
  imageSimplexOn (normalizeCubic (yangYuPlane 13)) (dsOrderedChamber false s) (positiveChamber_mem_cubic s)

private theorem chamber_swap (s : Finset (Fin 5)) :
    normalized13 s = vertexPull (normalizedChamber (flip s)) τ := by
  ext t : 1
  let t' := _root_.stdSimplex.map τ t
  have hn (a : Finset (Fin 5)) (x : BarySimplex 4) : positiveVector a x ≠ 0 :=
    fun he => one_ne_zero (congrFun he 0)
  have eqn (j : Fin 5) : positiveVector (flip s) t' j.succ = positiveVector s t (τ j).succ := by
    change positivePhase (flip s) j * (realCoordinates (affine (_root_.stdSimplex.map τ t)) j : ℂ) = _
    rw [phase_flip,swap_radii]
    rfl
  change (normalizeCubic (yangYuPlane 13) ⟨_,positiveChamber_mem_cubic s t⟩).val =
    (normalizeCubic (yangYuPlane 0) ⟨_,positiveChamber_mem_cubic (flip s) t'⟩).val
  rw [normalize_rep _ _ (hn s t) (dsOrderedChamber_false_rep s t).symm,
    normalize_rep _ _ (hn (flip s) t') (dsOrderedChamber_false_rep (flip s) t').symm]
  apply congrArg projPt
  funext i
  fin_cases i
  · rfl
  · exact congrArg (fun z : ℂ => 1 * z) (eqn 3).symm
  · exact congrArg (fun z : ℂ => cubicRoot^2 * z) (eqn 0).symm
  · exact congrArg (fun z : ℂ => 1 * z) (eqn 2).symm
  · exact congrArg (fun z : ℂ => cubicRoot^2 * z) (eqn 1).symm
  · exact congrArg (fun z : ℂ => 1 * z) (eqn 4).symm

private abbrev c (i : Fin 21) := moveFourCycles (normalizeCubic (yangYuPlane i)) (dsOrderedCycle false)

set_option maxHeartbeats 1200000 in
private theorem base_chain : (c 0).val = sheet (id : Fin 5 → Fin 5) := by
  change moveChain _ 4 (dsOrderedCycle false).val = _
  rw [dsOrderedCycle_chain,map_sum,sheet]
  apply Finset.sum_congr rfl
  intro s _
  rw [moveChain_single_on _ _ (positiveChamber_mem_cubic s)]
  apply congrArg (fun σ : Simplex 4 (HSpace 5) => Finsupp.single σ ((-1 : ℚ)^s.card))
  ext t : 1
  change normalizedChamber s t = normalizedChamber s (_root_.stdSimplex.map id t)
  exact congrArg (normalizedChamber s) (by
    apply Subtype.ext
    funext j
    change t.val j = (FunOnFinite.linearMap ℝ ℝ id t.val) j
    simp)

private theorem permuted_chain : (c 13).val = sheet τ := by
  change moveChain _ 4 (dsOrderedCycle false).val = _
  rw [dsOrderedCycle_chain,map_sum,sheet]
  rw [← Equiv.sum_comp permSets (fun s : Finset (Fin 5) =>
    Finsupp.single (vertexPull (normalizedChamber s) τ) ((-1 : ℚ)^s.card))]
  apply Finset.sum_congr rfl
  intro s _
  rw [moveChain_single_on _ _ (positiveChamber_mem_cubic s)]
  have hc : ∀ a, (flip a).card = a.card := by decide
  change Finsupp.single (normalized13 s) _ =
    Finsupp.single (vertexPull (normalizedChamber (flip s)) τ) ((-1 : ℚ)^(flip s).card)
  rw [chamber_swap,hc]

/-- In official fourth homology, the two normalized copies of the same base
Pham class differ by the sign of the transposition. -/
theorem normalized_thirteen_eq_neg :
    moveFourHomology (normalizeCubic (yangYuPlane 13)) (dsOrderedClass false) =
      -(moveFourHomology (normalizeCubic (yangYuPlane 0)) (dsOrderedClass false)) := by
  change fourCycleClass cubic (c 13) = -(fourCycleClass cubic (c 0))
  rw [← map_neg]
  apply (fourCycleClass_eq_iff _ _).mpr
  obtain ⟨b,hb,he⟩ := swap_bounds
  refine ⟨b,hb,he.trans ?_⟩
  change _ = (c 13).val - -(c 0).val
  rw [permuted_chain,base_chain,sub_neg_eq_add]
  exact add_comm _ _

/-- The base ordered Pham cycle has geometric intersection number −1 with
Yang–Yu plane 13 (zero-based indexing). -/
theorem ds_thirteen_intersection_neg_one :
    (yangYuPlane 13).intersectionFunctional (dsOrderedClass false) = (-1 : ℚ) := by
  change StandardPlane.intersection (moveFourHomology _ _) = _
  rw [normalized_thirteen_eq_neg,map_neg]
  exact congrArg Neg.neg PlaneCalibration.ds_first_intersection_one

theorem ds_thirteen_intersection_eq_formula :
    (yangYuPlane 13).intersectionFunctional (dsOrderedClass false) = (dsBaseRow 13 : ℚ) := by
  rw [ds_thirteen_intersection_neg_one]
  rfl

end
end OMA.FermatFourfold.Pham.SymmetricIntersection
