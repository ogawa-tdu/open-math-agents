import HodgeFermatBettiCharacter
import HodgeFermatPhamCycle
import HodgeFermatAffineDegree

/-! # The official cycle map from binary Pham monomials

Each of the 32 basis vectors is sent to the translate of the *same* signed
Pham cycle by the indicated diagonal cube roots. The image lies in the
kernel of hyperplane-square degree because each translate is affine.
-/

namespace OMA.FermatFourfold.Pham

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.ProjectorCells

noncomputable section

def binaryExponent (j : Monomial) : Fin 6 → ℕ :=
  ![j.1.val, j.2.1.val, j.2.2.1.val, j.2.2.2.1.val, j.2.2.2.2.val, 0]

def unitWeight (j : Monomial) (i : Fin 6) := cubicRoot ^ binaryExponent j i

private theorem unitWeight_cube (j : Monomial) (i : Fin 6) : unitWeight j i ^ 3 = 1 := by
  rw [unitWeight, ← pow_mul, Nat.mul_comm, pow_mul, primitive_cubicRoot.pow_eq_one, one_pow]

private theorem unitWeight_unit (j : Monomial) (i : Fin 6) :
    unitWeight j i * star (unitWeight j i) = 1 := by
  change unitWeight j i * (starRingEnd ℂ) (unitWeight j i) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [unitWeight, norm_pow, primitive_cubicRoot.norm'_eq_one (by decide)]

def scaled (j : Monomial) (z : Fin 6 → ℂ) : Fin 6 → ℂ := fun i => unitWeight j i * z i

/-- Diagonal projective action, written on the official projector matrices. -/
def translate (j : Monomial) (x : HSpace 5) : HSpace 5 :=
  fun ij => (unitWeight j ij.1 * star (unitWeight j ij.2)) * x ij

theorem translate_rep (j : Monomial) (z : Fin 6 → ℂ) :
    translate j (projPt z) = projPt (scaled j z) := by
  have hd : ∑ i, scaled j z i * star (scaled j z i) = ∑ i, z i * star (z i) := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = (unitWeight j i * star (unitWeight j i)) * (z i * star (z i)) := by
        simp only [scaled, star_mul]; ring
      _ = _ := by rw [unitWeight_unit, one_mul]
  funext ij
  unfold translate projPt
  rw [hd]
  simp only [scaled, star_mul, div_eq_mul_inv]
  ring

def ambientTranslate (j : Monomial) : C(HSpace 5, HSpace 5) :=
  ⟨translate j, continuous_pi fun ij => continuous_const.mul (continuous_apply ij)⟩

theorem translate_three (j : Monomial) (x : HSpace 5) :
    translate j (translate j (translate j x)) = x := by
  funext ij
  have hs : (star (unitWeight j ij.2)) ^ 3 = 1 := by
    simpa only [star_pow, star_one] using congrArg star (unitWeight_cube j ij.2)
  calc
    _ = (unitWeight j ij.1 ^ 3 * star (unitWeight j ij.2) ^ 3) * x ij := by unfold translate; ring
    _ = _ := by rw [unitWeight_cube, hs, one_mul, one_mul]

theorem translate_commute (i j : Monomial) (x : HSpace 5) :
    translate i (translate j x) = translate j (translate i x) := by
  funext ij
  unfold translate
  ring

private abbrev ChartCubic := cubic ∩ (points 5 \ hyperplane 5)

/-- Restrict the diagonal action to the last-coordinate affine open in the cubic. -/
def translateChart (j : Monomial) : C(ChartCubic, ChartCubic) := by
  refine ⟨fun x => ⟨translate j x.val, ?_⟩, ?_⟩
  · obtain ⟨u, hu, eu, hc⟩ := x.property.1
    have hlast : u (Fin.last 5) ≠ 0 := fun h => x.property.2.2 ⟨u, hu, eu, h⟩
    have hs : scaled j u (Fin.last 5) = u (Fin.last 5) := by simp [scaled, unitWeight, binaryExponent]
    have hn : scaled j u ≠ 0 := fun h => hlast (hs.symm.trans (congrFun h _))
    rw [← eu, translate_rep]
    refine ⟨⟨_,hn,rfl,?_⟩,⟨_,hn,rfl⟩,?_⟩
    · simpa only [scaled, mul_pow, unitWeight_cube, one_mul] using hc
    · rintro ⟨v, hv, ev, hz⟩
      obtain ⟨r, hr⟩ := scalar_multiple_of_projPt_eq hv ev.symm
      apply hlast
      rw [← hs, hr, Pi.smul_apply, hz, smul_zero]
  · apply Continuous.subtype_mk
    exact continuous_pi fun ij => continuous_const.mul ((continuous_apply ij).comp continuous_subtype_val)

private def chartCycle : fourCycles ChartCubic :=
  ⟨cycle.val, (fun s hs t => ⟨cycle.property.1 s hs t, cycle_affine s hs t⟩), cycle.property.2⟩

/-- A translate of the alternating chamber cycle, with its affine support retained. -/
def translatedCycle (j : Monomial) : fourCycles cubic :=
  includeFourCycles Set.inter_subset_left (moveFourCycles (translateChart j) chartCycle)

theorem translatedCycle_affine (j : Monomial) :
    ChainIn (points 5 \ hyperplane 5) (translatedCycle j).val :=
  fun s hs t => ((moveFourCycles (translateChart j) chartCycle).property.1 s hs t).2

theorem translatedCycle_val (j : Monomial) :
    (translatedCycle j).val = OMA.SegreChains.pushAlong (ambientTranslate j) 4 chain := by
  classical
  change moveChain (translateChart j) 4 chain = _
  rw [chain, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hs (t) : chamber s t ∈ ChartCubic := ⟨chamber_mem_cubic s t, chamber_affine s t⟩
  rw [moveChain_single_on _ _ hs, OMA.SegreChains.pushAlong_single]
  rfl

/-- The actual degree-zero class represented by a binary translate. -/
def translatedClass (j : Monomial) : LinearMap.ker geometricDegree :=
  ⟨fourCycleClass cubic (translatedCycle j), geometricDegree_zero_of_affine _ (translatedCycle_affine j)⟩

/-- The rational linear map from the affine monomial basis to official projective homology. -/
def cycleMap : AffineModule →ₗ[ℚ] LinearMap.ker geometricDegree :=
  ∑ j : Monomial, (LinearMap.proj j : AffineModule →ₗ[ℚ] ℚ).smulRight (translatedClass j)

@[simp] theorem cycleMap_single (j : Monomial) :
    cycleMap (Pi.single j 1) = translatedClass j := by
  classical
  simp [cycleMap, LinearMap.sum_apply, Pi.single_apply, ite_smul]

private theorem translate_zero : translateChart (0, 0, 0, 0, 0) = ContinuousMap.id ChartCubic := by
  ext x : 1
  apply Subtype.ext
  funext ij
  have hz (i : Fin 6) : binaryExponent (0, 0, 0, 0, 0) i = 0 := by fin_cases i <;> rfl
  change (unitWeight _ ij.1 * star (unitWeight _ ij.2)) * x.val ij = x.val ij
  simp [unitWeight, hz]

theorem translatedClass_zero :
    (translatedClass (0, 0, 0, 0, 0) : FourHomology cubic) = fourCycleClass cubic cycle := by
  change includeFourHomology Set.inter_subset_left
    (moveFourHomology (translateChart _) (fourCycleClass _ chartCycle)) = _
  rw [translate_zero, moveFourHomology_id]
  rfl

/-- Exactness at the primitive group and at the 32 translates now suffices
for the official Betti number, with the cycle map fixed geometrically. -/
theorem official_betti_of_cycleMap (covers : Function.Surjective cycleMap)
    (relations : LinearMap.ker cycleMap = normRelations) :
    FiniteDimensional ℚ (FourHomology cubic) ∧ Module.finrank ℚ (FourHomology cubic) = 23 :=
  official_betti_of_presentation cycleMap covers relations

end
end OMA.FermatFourfold.Pham
