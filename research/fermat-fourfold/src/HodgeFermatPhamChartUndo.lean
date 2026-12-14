import HodgeFermatPhamPositiveVertex
import HodgeFermatIntegralKernelGenerators

/-! Undo the zero-anchor ordering of the Pham chambers, and identify their
binary translates with the compactified integral Pham basis. -/
namespace OMA.FermatFourfold.Pham.ChartUndo
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains OMA.SegreProducts AffineSkeleton
noncomputable section

/-- The five non-anchor coordinates in order, followed by the anchor. -/
def slot : Fin 6 → Fin 6 := ![1,2,3,4,5,0]

/-- Undo the common ordered phase of the first five coordinates, then apply
the prescribed binary translate. -/
def exponent (j : Monomial) (k : Fin 6) : ℕ := binaryExponent j k + (if k = 5 then 0 else 2)

private def perm : Equiv.Perm (Fin 6) := Equiv.ofBijective slot (by decide)
private abbrev weight (j : Monomial) (k : Fin 6) := cubicRoot ^ exponent j k
private def vector (j : Monomial) (v : Fin 6 → ℂ) (k : Fin 6) := weight j k * v (slot k)

private theorem cube (j : Monomial) (k : Fin 6) : weight j k ^ 3 = 1 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,primitive_cubicRoot.pow_eq_one,one_pow]

private theorem unitary (j : Monomial) (k : Fin 6) : weight j k * star (weight j k) = 1 := by
  change weight j k * (starRingEnd ℂ) (weight j k) = 1
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [weight,norm_pow,primitive_cubicRoot.norm'_eq_one (by decide)]

private def ambient (j : Monomial) : C(HSpace 5,HSpace 5) :=
  ⟨fun x ik => (weight j ik.1 * star (weight j ik.2)) * x (slot ik.1, slot ik.2),
    continuous_pi fun _ => continuous_const.mul (continuous_apply _)⟩

private theorem ambient_rep (j : Monomial) (v : Fin 6 → ℂ) :
    ambient j (projPt v) = projPt (vector j v) := by
  have hd : ∑ i, vector j v i * star (vector j v i) = ∑ i, v i * star (v i) := by
    calc
      _ = ∑ i, v (slot i) * star (v (slot i)) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = (weight j i * star (weight j i)) * (v (slot i) * star (v (slot i))) := by
            simp only [vector,star_mul]; ring
          _ = _ := by rw [unitary,one_mul]
      _ = _ := Equiv.sum_comp perm (fun i => v i * star (v i))
  funext ik
  change _ * (_ / _) = _ / (∑ i, vector j v i * star (vector j v i))
  rw [hd]
  simp only [vector,star_mul,div_eq_mul_inv]
  ring

def fromOrdered (j : Monomial) : C(cubic,cubic) := by
  have hm : Set.MapsTo (ambient j) cubic cubic := by
    rintro _ ⟨v,hv,rfl,hF⟩
    refine ⟨vector j v, ?_,(ambient_rep j v).symm, ?_⟩
    · intro he
      apply hv
      funext i
      obtain ⟨k,rfl⟩ := perm.surjective i
      exact (mul_eq_zero.mp (congrFun he k)).resolve_left (pow_ne_zero _ (primitive_cubicRoot.ne_zero (by decide)))
    · simpa only [vector,mul_pow,cube,one_mul,Equiv.sum_comp perm (fun i => v i ^ 3)] using
        (show ∑ i, v (slot i)^3 = 0 from (Equiv.sum_comp perm (fun i => v i ^ 3)).trans hF)
  exact ⟨fun x => ⟨ambient j x.val, hm x.property⟩,((ambient j).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem fromOrdered_rep (j : Monomial) (x : cubic) {v : Fin 6 → ℂ} (he : projPt v = x.val) :
    (fromOrdered j x).val = projPt (fun k => cubicRoot ^ exponent j k * v (slot k)) := by
  change ambient j x.val = projPt (vector j v)
  rw [← he,ambient_rep]

private theorem undo_phase (s : Finset (Fin 5)) (k : Fin 5) :
    cubicRoot ^ 2 * positivePhase s k = -(phase sᶜ k) := by
  by_cases h : k ∈ s
  · simp [positivePhase,phase,h]
    linear_combination primitive_cubicRoot.pow_eq_one
  · simp [positivePhase,phase,h]
    linear_combination cubicRoot * primitive_cubicRoot.pow_eq_one

theorem fromOrdered_chamber (j : Monomial) (s : Finset (Fin 5)) :
    imageSimplexOn (fromOrdered j) (dsOrderedChamber false s) (positiveChamber_mem_cubic s) =
      (ambientTranslate j).comp (chamber sᶜ) := by
  ext t : 1
  change (fromOrdered j ⟨_,positiveChamber_mem_cubic s t⟩).val = translate j (chamber sᶜ t)
  rw [fromOrdered_rep _ _ (dsOrderedChamber_false_rep s t).symm,chamber_coordinate_rep,translate_rep]
  conv_rhs => rw [← OMA.ProjectorCells.projector_scale (-1) (by norm_num)]
  apply congrArg projPt
  funext i
  induction i using Fin.lastCases with
  | last =>
    change cubicRoot ^ exponent j 5 * positiveVector s t 0 = (-1 : ℂ) * (unitWeight j 5 * (-1))
    simp [exponent,positiveVector,unitWeight,binaryExponent]
  | cast k =>
    have es : slot k.castSucc = k.succ := by fin_cases k <;> rfl
    have ek : k.castSucc ≠ (5 : Fin 6) := (Fin.castSucc_lt_last k).ne
    simp only [es,exponent,if_neg ek,pow_add,positiveVector,Fin.cons_succ,Pi.smul_apply,smul_eq_mul,
      scaled,unitWeight,Fin.snoc_castSucc]
    linear_combination (cubicRoot ^ binaryExponent j k.castSucc) *
      (realCoordinates (affine t) k : ℂ) * undo_phase s k

/-- Complementing five chamber labels changes the alternating coefficient by
minus one, before passing to homology. -/
theorem fromOrdered_cycle (j : Monomial) :
    moveFourCycles (fromOrdered j) (dsOrderedCycle false) = -(translatedCycle j) := by
  apply Subtype.ext
  change moveChain (fromOrdered j) 4 (dsOrderedCycle false).val = -(translatedCycle j).val
  rw [dsOrderedCycle_chain,map_sum,translatedCycle_val,chain,map_sum,← Finset.sum_neg_distrib]
  let e : Equiv.Perm (Finset (Fin 5)) := ⟨fun s => sᶜ,fun s => sᶜ,compl_compl,compl_compl⟩
  rw [← Equiv.sum_comp e (fun s : Finset (Fin 5) =>
    -(pushAlong (ambientTranslate j) 4 (Finsupp.single (chamber s) ((-1 : ℚ)^s.card))))]
  apply Finset.sum_congr rfl
  intro s _
  rw [moveChain_single_on _ _ (positiveChamber_mem_cubic s),fromOrdered_chamber,pushAlong_single,← Finsupp.single_neg]
  have hc : ∀ a : Finset (Fin 5), (-1 : ℚ)^a.card = -((-1 : ℚ)^aᶜ.card) := by decide
  exact congrArg (fun q : ℚ => Finsupp.single ((ambientTranslate j).comp (chamber sᶜ)) q) (hc s)

theorem fromOrdered_class (j : Monomial) :
    moveFourHomology (fromOrdered j) (dsOrderedClass false) =
      -(integralToOfficial (compactifyIntegral (integralAffinePhamBasis j))) := by
  change fourCycleClass cubic (moveFourCycles _ (dsOrderedCycle false)) = _
  rw [fromOrdered_cycle,map_neg]
  apply congrArg Neg.neg
  symm
  refine (integral_affine_natural (integralAffinePhamBasis j)).trans ?_
  rw [integralAffinePhamBasis_apply,integralToSupported_affineTranslated,
    Infinity.affineCycleMap_compactify,cycleMap_single]
  rfl

end
end OMA.FermatFourfold.Pham.ChartUndo
