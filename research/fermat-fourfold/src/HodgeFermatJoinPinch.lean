import HodgeFermatChamberGluing
import HodgeFermatBettiChambers
import HodgeCellularSingular

/-! # Detecting a top chamber by folding onto a double simplex

Send the chosen simplex to the first copy of the double simplex, and every
other simplex to the second copy, preserving all barycentric coordinates.
The two rules agree on every common face. -/

namespace OMA.FermatFourfold.AffineSkeleton

open CategoryTheory CategoryTheory.Limits
open OMA.S_wp_hodge_conjecture OMA.FermatFourfold.Pham.Join
open OMA.HodgeFourCycles OMA.SegreChains

noncomputable section

def boundaryInclusion (n : ℕ) :
    TopCat.of {t : Weights n // ∃ i, t.val i = 0} ⟶ TopCat.of (Weights n) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

abbrev doubleChamber (n : ℕ) := pushout (boundaryInclusion n) (boundaryInclusion n)

abbrev firstCopy (n : ℕ) : C(Weights n, doubleChamber n) :=
  (pushout.inl (boundaryInclusion n) (boundaryInclusion n)).hom

abbrev secondCopy (n : ℕ) : C(Weights n, doubleChamber n) :=
  (pushout.inr (boundaryInclusion n) (boundaryInclusion n)).hom

theorem copies_agree {n : ℕ} (t : Weights n) (h : ∃ i, t.val i = 0) :
    firstCopy n t = secondCopy n t :=
  ConcreteCategory.congr_hom (pushout.condition (f := boundaryInclusion n)
    (g := boundaryInclusion n)) (⟨t,h⟩ : {t : Weights n // ∃ i, t.val i = 0})

private def copyAt {n : ℕ} (a b : Labels n) : C(Weights n, doubleChamber n) :=
  if b = a then firstCopy n else secondCopy n

private def onLabels {n : ℕ} (a : Labels n) (p : Labels n × Weights n) := copyAt a p.1 p.2

private theorem onLabels_eq {n : ℕ} (a : Labels n) {p q : Labels n × Weights n}
    (e : glue p = glue q) : onLabels a p = onLabels a q := by
  rcases p with ⟨b,t⟩
  rcases q with ⟨c,u⟩
  obtain ⟨rfl, h⟩ := (glue_eq_iff b c t u).mp e
  by_cases eq : b = c
  · rw [eq]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp eq
  have hb := copies_agree t ⟨i, not_ne_iff.mp (fun hn => hi (h i hn))⟩
  by_cases eb : b = a <;> by_cases ec : c = a <;> simp_all [onLabels, copyAt]

private theorem continuous_onLabels {n : ℕ} (a : Labels n) : Continuous (onLabels a) := by
  have hc : Continuous (copyAt a) := continuous_of_discreteTopology
  exact (hc.comp continuous_fst).eval continuous_snd

/-- Fold the affine skeleton onto the double simplex around one selected chamber. -/
def chamberPinch {n : ℕ} (a : Labels n) : C(skeleton n, doubleChamber n) := by
  let f := fun x => onLabels a ((glue_surjective n x).choose)
  have hf : f ∘ glue = onLabels a := funext fun p => onLabels_eq a (glue_surjective n (glue p)).choose_spec
  exact ⟨f, (glue_isQuotientMap n).continuous_iff.mpr (hf ▸ continuous_onLabels a)⟩

@[simp] theorem chamberPinch_glue {n : ℕ} (a b : Labels n) (t : Weights n) :
    chamberPinch a (glue (b,t)) = (if b = a then firstCopy n else secondCopy n) t :=
  onLabels_eq a (glue_surjective n (glue (b,t))).choose_spec

def skeletonChamber {n : ℕ} (a : Labels n) : C(Weights n, skeleton n) :=
  ⟨fun t => glue (a,t), (glue_continuous n).comp (continuous_const.prodMk continuous_id)⟩

theorem chamberPinch_comp {n : ℕ} (a b : Labels n) :
    (chamberPinch a).comp (skeletonChamber b) = if b = a then firstCopy n else secondCopy n :=
  ContinuousMap.ext (chamberPinch_glue a b)

private def splitLabel (k : Fin 5) : Label ≃ {a : Label // a k = 0} × Fin 3 where
  toFun a := (⟨Function.update a k 0, by simp⟩, a k)
  invFun p := Function.update p.1.val k p.2
  left_inv a := by simp [Function.update_idem, Function.update_eq_self]
  right_inv := by
    rintro ⟨⟨a, ha⟩, q⟩
    simp [Function.update_idem, ← ha, Function.update_eq_self]

private theorem total_zero (x : TopCycles) : ∑ a, x.val a = 0 := by
  rw [← (splitLabel 0).symm.sum_comp x.val, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  exact fun a _ => (mem_topCycles _).mp x.property 0 a.val

def skeletonChain : (Label → ℚ) →ₗ[ℚ] Chain 4 (skeleton 5) where
  toFun x := ∑ a, Finsupp.single (skeletonChamber a) (x a)
  map_add' _ _ := by simp [Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, Finsupp.smul_single]

private theorem chamber_face_update (k : Fin 5) (a : Label) (q : Fin 3) :
    simplexFace (skeletonChamber (Function.update a k q)) k = simplexFace (skeletonChamber a) k := by
  ext t : 1
  let v := _root_.stdSimplex.map k.succAbove t
  have hk : v.val k = 0 := by
    change (FunOnFinite.linearMap ℝ ℝ k.succAbove t.val) k = 0
    simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
  apply (glue_eq_iff _ _ v v).mpr
  refine ⟨rfl, fun i hi => Function.update_of_ne ?_ ..⟩
  rintro rfl
  exact hi hk

theorem skeletonChain_closed (x : TopCycles) : boundary 3 (skeletonChain x.val) = 0 := by
  classical
  change boundary 3 (∑ a, Finsupp.single (skeletonChamber a) (x.val a)) = 0
  rw [map_sum]
  simp_rw [boundary_single]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [← (splitLabel k).symm.sum_comp (fun a => Finsupp.single (simplexFace (skeletonChamber a) k)
    (x.val a * (-1 : ℚ)^k.val)), Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro a _
  change (∑ q, Finsupp.single (simplexFace (skeletonChamber (Function.update a.val k q)) k)
    (x.val (Function.update a.val k q) * (-1 : ℚ)^k.val)) = 0
  simp_rw [chamber_face_update]
  trans Finsupp.single (simplexFace (skeletonChamber a.val) k)
    (∑ q, x.val (Function.update a.val k q) * (-1 : ℚ)^k.val)
  · exact (map_sum (Finsupp.singleAddHom _) _ _).symm
  · rw [← Finset.sum_mul, (mem_topCycles _).mp x.property, zero_mul, Finsupp.single_zero]

def skeletonCycles : TopCycles →ₗ[ℚ] fourCycles (Set.univ : Set (skeleton 5)) where
  toFun x := ⟨skeletonChain x.val, fun _ _ _ => Set.mem_univ _, skeletonChain_closed x⟩
  map_add' x y := Subtype.ext (map_add skeletonChain x.val y.val)
  map_smul' r x := Subtype.ext (map_smul skeletonChain r x.val)

private theorem skeletonCycles_val (x : TopCycles) : (skeletonCycles x).val = skeletonChain x.val := rfl

def differenceChain : Chain 4 (doubleChamber 5) :=
  Finsupp.single (firstCopy 5) 1 - Finsupp.single (secondCopy 5) 1

/-- Pushing a top cycle through the fold recovers precisely the coefficient
of the selected chamber, multiplying the ordered double-simplex cycle. -/
theorem push_chamberPinch (a : Label) (x : TopCycles) :
    pushAlong (chamberPinch a) 4 (skeletonChain x.val) = x.val a • differenceChain := by
  classical
  change pushAlong _ 4 (∑ b, Finsupp.single (skeletonChamber b) (x.val b)) = _
  rw [map_sum]
  simp_rw [pushAlong_single, chamberPinch_comp]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  have he : ∑ b ∈ Finset.univ.erase a, x.val b = -(x.val a) := by
    apply eq_neg_of_add_eq_zero_left
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ a), total_zero]
  have hh : (∑ b ∈ Finset.univ.erase a,
      Finsupp.single (if b = a then firstCopy 5 else secondCopy 5) (x.val b)) =
      Finsupp.single (secondCopy 5) (-(x.val a)) := by
    rw [← he]
    trans ∑ b ∈ Finset.univ.erase a, Finsupp.single (secondCopy 5) (x.val b)
    · exact Finset.sum_congr rfl fun b hb => by simp [Finset.ne_of_mem_erase hb]
    · exact (map_sum (Finsupp.singleAddHom _) _ _).symm
  simp [hh, differenceChain, Finsupp.smul_single, sub_eq_neg_add]

private theorem copy_faces_eq (i : Fin 5) :
    simplexFace (firstCopy 5) i = simplexFace (secondCopy 5) i := by
  ext t : 1
  apply copies_agree _ ⟨i, ?_⟩
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove t.val) i = 0
  simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]

def differenceCycle : fourCycles (Set.univ : Set (doubleChamber 5)) :=
  ⟨differenceChain, fun _ _ _ => Set.mem_univ _, by
    change boundary 3 differenceChain = 0
    simp [differenceChain, map_sub, boundary_single, copy_faces_eq]⟩

private theorem differenceCycle_val : differenceCycle.val = differenceChain := rfl

def skeletonClass : TopCycles →ₗ[ℚ] FourHomology (Set.univ : Set (skeleton 5)) :=
  (fourCycleClass _).comp skeletonCycles

private def pushWholeCycles {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (f : C(S,T)) :
    fourCycles (Set.univ : Set S) →ₗ[ℚ] fourCycles (Set.univ : Set T) where
  toFun x := ⟨pushAlong f 4 x.val, fun _ _ _ => Set.mem_univ _, by
      change boundary 3 (pushAlong f 4 x.val) = 0
      rw [pushAlong_boundary, show boundary 3 x.val = 0 from x.property.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add (pushAlong f 4) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (pushAlong f 4) r x.val)

private theorem pushWholeCycles_val {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (f : C(S,T)) (x : fourCycles (Set.univ : Set S)) : (pushWholeCycles f x).val = pushAlong f 4 x.val := rfl

def pinchHomology (a : Label) : FourHomology (Set.univ : Set (skeleton 5)) →ₗ[ℚ]
    FourHomology (Set.univ : Set (doubleChamber 5)) :=
  (fourBoundaries _).mapQ _ (pushWholeCycles (chamberPinch a)) (by
    intro z hz
    obtain ⟨b, _, hb⟩ := (mem_fourBoundaries _).mp hz
    exact (mem_fourBoundaries _).mpr ⟨pushAlong _ 5 b, fun _ _ _ => Set.mem_univ _,
      (pushAlong_boundary _ b).trans (congrArg (pushAlong _ 4) hb)⟩)

/-- The induced map on actual singular homology retains exactly one chamber coefficient. -/
theorem pinchHomology_skeletonClass (a : Label) (x : TopCycles) :
    pinchHomology a (skeletonClass x) = x.val a • fourCycleClass _ differenceCycle := by
  have eq : pushWholeCycles (chamberPinch a) (skeletonCycles x) = x.val a • differenceCycle := by
    apply Subtype.ext
    rw [pushWholeCycles_val, skeletonCycles_val, Submodule.coe_smul_of_tower, differenceCycle_val]
    exact push_chamberPinch a x
  change fourCycleClass _ (pushWholeCycles (chamberPinch a) (skeletonCycles x)) = _
  rw [eq, map_smul]

theorem skeletonClass_injective_of_difference
    (h : fourCycleClass _ differenceCycle ≠ 0) : Function.Injective skeletonClass := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  funext a
  have he := pinchHomology_skeletonClass a x
  rw [hx, map_zero, eq_comm, smul_eq_zero] at he
  exact he.resolve_right h

end
end OMA.FermatFourfold.AffineSkeleton
