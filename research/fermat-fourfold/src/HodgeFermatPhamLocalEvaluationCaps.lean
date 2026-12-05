import HodgeFermatPhamPositiveVertex
import HodgeFermatPhamLocalEvaluation

/-! At Yang–Yu plane zero the northern Pham hemisphere lies in the normal
projection domain. The southern hemisphere is carried by the plane complement. -/
namespace OMA.FermatFourfold.Pham.LocalEvaluation
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreProducts OMA.SegreSkeleton
open StandardPlane PlaneTransport
noncomputable section

private abbrev P := yangYuPlane 0
private abbrev away := cubic \ standard.carrier
private abbrev inc := (Set.sdiff_subset : projectionDomain ⊆ cubic)
private abbrev incAway := (Set.sdiff_subset : projectionDomain \ standard.carrier ⊆ projectionDomain)

def normalizedChamber (s : Finset (Fin 5)) : Simplex 4 (HSpace 5) :=
  imageSimplexOn (normalizeCubic P) (dsOrderedChamber false s) (positiveChamber_mem_cubic s)

theorem upperChamber_in_domain (s : Finset (Fin 5)) (hs : (3 : Fin 5) ∉ s) (t : BarySimplex 4) :
    normalizedChamber s t ∈ projectionDomain := by
  let v := positiveVector s t
  let w := normalizeVector P v
  let r := realCoordinates (affine t) 3
  have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hrep : normalizedChamber s t = projPt w :=
    PlaneTransport.normalize_rep P ⟨_,positiveChamber_mem_cubic s t⟩ hv (dsOrderedChamber_false_rep s t).symm
  have h₀ : w 0 = cubicRoot^2 := by change cubicRoot^2 * 1 = _; ring
  have h₁ : w 1 = -(cubicRoot^2) * (r : ℂ) := by
    change 1 * (positivePhase s 3 * (r : ℂ)) = _
    simp [positivePhase,hs]
  have hr : 0 ≤ r := mul_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos (mass_pos _) _).le) (sq_nonneg _)
  have hφ : w 0^2 - w 0*w 1 + w 1^2 ≠ 0 := by
    have hz : cubicRoot ≠ 0 := primitive_cubicRoot.ne_zero (by decide)
    have hp : (1 + (r : ℂ) + (r : ℂ)^2) ≠ 0 := by
      exact_mod_cast (show 1+r+r^2 ≠ 0 by nlinarith [sq_nonneg r])
    rw [h₀,h₁,show (cubicRoot^2)^2 - cubicRoot^2 * (-(cubicRoot^2) * (r : ℂ)) +
      (-(cubicRoot^2) * (r : ℂ))^2 = cubicRoot^4 * (1+r+r^2) by ring]
    exact mul_ne_zero (pow_ne_zero _ hz) hp
  refine ⟨(normalizeCubic P ⟨_,positiveChamber_mem_cubic s t⟩).property, ?_⟩
  rintro ⟨z,hz,he,_,hco⟩
  obtain ⟨a,ha⟩ := scalar_multiple_of_projPt_eq hz (hrep.symm.trans he.symm)
  apply hφ
  rw [ha]
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination a^2*hco

theorem lowerChamber_away (s : Finset (Fin 5)) (hs : (3 : Fin 5) ∈ s) (t : BarySimplex 4) :
    normalizedChamber s t ∈ away := by
  let x : cubic := ⟨dsOrderedChamber false s t,positiveChamber_mem_cubic s t⟩
  exact ⟨(normalizeCubic P x).property,fun h => ((positiveChamber_mem_iff s t).mp
    ((normalize_mem_standard P x).mp h)).1 hs⟩

private def term (s : Finset (Fin 5)) : Chain 4 (HSpace 5) :=
  Finsupp.single (normalizedChamber s) ((-1 : ℚ)^s.card)

def upperChain := ∑ s ∈ (Finset.univ.filter fun s : Finset (Fin 5) => (3 : Fin 5) ∉ s), term s
def lowerChain := ∑ s ∈ (Finset.univ.filter fun s : Finset (Fin 5) => (3 : Fin 5) ∈ s), term s

private abbrev normalizedCycle := moveFourCycles (normalizeCubic P) (dsOrderedCycle false)

theorem cap_decomposition : upperChain + lowerChain = normalizedCycle.val := by
  have h : upperChain + lowerChain = ∑ s : Finset (Fin 5), term s := by
    simpa only [upperChain,lowerChain,not_not] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset (Fin 5) => (3 : Fin 5) ∉ s) term)
  rw [h]
  change _ = moveChain (normalizeCubic P) 4 (dsOrderedCycle false).val
  rw [dsOrderedCycle_chain,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [moveChain_single_on _ _ (positiveChamber_mem_cubic s)]
  rfl

private theorem term_in (X : Set (HSpace 5)) (s : Finset (Fin 5))
    (h : ∀ t, normalizedChamber s t ∈ X) : term s ∈ chainsIn X 4 := by
  simpa [term,unitChain,Finsupp.smul_single] using
    (chainsIn X 4).smul_mem ((-1 : ℚ)^s.card) (unitChain_in _ h)

theorem upperChain_supported : ChainIn projectionDomain upperChain :=
  (chainsIn _ _).sum_mem fun s hs => term_in _ _ (upperChamber_in_domain s (Finset.mem_filter.mp hs).2)

theorem lowerChain_supported : ChainIn away lowerChain :=
  (chainsIn _ _).sum_mem fun s hs => term_in _ _ (lowerChamber_away s (Finset.mem_filter.mp hs).2)

theorem upper_boundary_supported : ChainIn (projectionDomain \ standard.carrier) (boundary 3 upperChain) := by
  have hb : boundary 3 (upperChain + lowerChain) = 0 := cap_decomposition ▸ normalizedCycle.property.2
  rw [map_add,add_eq_zero_iff_eq_neg] at hb
  have hD := chainIn_boundary upperChain_supported
  have hA : boundary 3 upperChain ∈ chainsIn away 3 :=
    hb ▸ (chainsIn away 3).neg_mem (chainIn_boundary lowerChain_supported)
  exact fun s hs t => ⟨hD s hs t,(hA s hs t).2⟩

/-- The actual signed 16-term relative cycle in the normal projection domain. -/
def upperRelativeCycle : relCycles projectionDomain (projectionDomain \ standard.carrier) :=
  ⟨upperChain,upperChain_supported,upper_boundary_supported⟩

def upperRelativeClass : RelH4 incAway := (LinearMap.range (relBoundaryMap incAway)).mkQ upperRelativeCycle

theorem restore_upperRelativeClass :
    includeRelativeFour incAway Set.sdiff_subset inc (fun _ h => ⟨h.1.1,h.2⟩) upperRelativeClass =
    standard.localize (moveFourHomology (normalizeCubic P) (dsOrderedClass false)) := by
  change (LinearMap.range (relBoundaryMap (Set.sdiff_subset : away ⊆ cubic))).mkQ _ =
    (LinearMap.range (relBoundaryMap (Set.sdiff_subset : away ⊆ cubic))).mkQ _
  rw [← sub_eq_zero, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨(0, -⟨lowerChain,lowerChain_supported⟩), Subtype.ext ?_⟩
  change boundary 4 0 + -lowerChain = upperChain - normalizedCycle.val
  rw [map_zero,zero_add,← cap_decomposition]
  abel

end
end OMA.FermatFourfold.Pham.LocalEvaluation
