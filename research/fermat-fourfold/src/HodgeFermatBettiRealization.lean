import HodgeFermatBettiChambers
import HodgeFermatBettiCycles

/-! # The top simplicial chains realized on the official Fermat fourfold

A phase label specifies an actual smooth singular simplex. Forgetting one
phase agrees with its singular face, so realization commutes with the
boundary. Realizing a signed top-dimensional chamber gives the corresponding
translate of the alternating Pham cycle, including its orientation.
-/

namespace OMA.FermatFourfold.Pham.Join

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains
open OMA.ProjectorCells

noncomputable section

def asTuple (b : BinaryLabel) : Monomial := (b 0, b 1, b 2, b 3, b 4)

private theorem tuple_exponent (b : BinaryLabel) (k : Fin 5) :
    binaryExponent (asTuple b) k.castSucc = (b k).val := by fin_cases k <;> rfl

def labelOf (b : BinaryLabel) (s : Finset (Fin 5)) : Label :=
  fun k => if k ∈ s then (b k).succ else (b k).castSucc

private def doubled (a : Label) : BinaryLabel := fun i => if a i = 2 then 1 else 0
private def nonzeroPhases (a : Label) := Finset.univ.filter fun i => a i ≠ 0

private theorem canonical_label (a : Label) : labelOf (doubled a) (nonzeroPhases a) = a := by
  funext i
  simp only [labelOf, doubled, nonzeroPhases, Finset.mem_filter, Finset.mem_univ, true_and]
  generalize a i = q
  fin_cases q <;> decide

/-- The smooth singular simplex realizing a ternary chamber label. -/
def simplex (a : Label) : Simplex 4 (HSpace 5) :=
  (ambientTranslate (asTuple (doubled a))).comp (chamber (nonzeroPhases a))

private def ray (a : Label) (t : BarySimplex 4) : Fin 6 → ℂ :=
  Fin.snoc (fun k => cubicRoot ^ (a k).val * (t.val k : ℂ)^2) (-(height (affine t) : ℂ))

private theorem translated_rep (b : BinaryLabel) (s : Finset (Fin 5)) (t : BarySimplex 4) :
    (ambientTranslate (asTuple b)).comp (chamber s) t = projPt (ray (labelOf b s) t) := by
  change translate _ (projPt (lift s (affine t))) = _
  rw [translate_rep]
  apply congrArg projPt
  funext k
  induction k using Fin.lastCases with
  | last => simp only [scaled, unitWeight, show binaryExponent (asTuple b) (Fin.last 5) = 0 from rfl,
      pow_zero, one_mul, lift, ray, Fin.snoc_last]
  | cast k =>
    by_cases hk : k ∈ s <;> simp [scaled, unitWeight, tuple_exponent, ray, bary_affine, lift,
      labelOf, phase, hk, pow_succ, mul_assoc]

theorem simplex_rep (a : Label) (t : BarySimplex 4) : simplex a t = projPt (ray a t) :=
  (translated_rep (doubled a) (nonzeroPhases a) t).trans (by rw [canonical_label])

theorem simplex_labelOf (b : BinaryLabel) (s : Finset (Fin 5)) :
    simplex (labelOf b s) = (ambientTranslate (asTuple b)).comp (chamber s) := by
  ext t : 1
  exact (simplex_rep _ t).trans (translated_rep _ _ t).symm

theorem simplex_smooth (a : Label) : IsSmoothSimplex (simplex a) := by
  obtain ⟨f, hf, he⟩ := chamber_smooth (nonzeroPhases a)
  refine ⟨translate (asTuple (doubled a)) ∘ f, fun r => ?_, fun t => ?_⟩
  · apply contDiff_pi.mpr
    intro ij
    exact contDiff_const.mul ((contDiff_apply ℝ ℂ ij).comp (hf r))
  · exact congrArg (translate _) (he t)

theorem simplex_supported (a : Label) (t : BarySimplex 4) :
    simplex a t ∈ cubic ∩ (points 5 \ hyperplane 5) :=
  (translateChart (asTuple (doubled a))
    ⟨chamber (nonzeroPhases a) t, chamber_mem_cubic _ t, chamber_affine _ t⟩).property

theorem simplex_face_update (k : Fin 5) (a : Label) (q : Fin 3) :
    simplexFace (simplex (Function.update a k q)) k = simplexFace (simplex a) k := by
  ext t : 1
  let v := _root_.stdSimplex.map k.succAbove t
  have hk : v.val k = 0 := by
    change (FunOnFinite.linearMap ℝ ℝ k.succAbove t.val) k = 0
    simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
  change simplex _ v = simplex _ v
  rw [simplex_rep, simplex_rep]
  apply congrArg projPt
  funext i
  induction i using Fin.lastCases with
  | last => rfl
  | cast i => by_cases h : i = k <;> simp [ray, h, hk]

private def realizeWith {A : Type} [Fintype A] {n : ℕ} (f : A → Simplex n (HSpace 5)) :
    (A → ℚ) →ₗ[ℚ] Chain n (HSpace 5) where
  toFun x := ∑ a, Finsupp.single (f a) (x a)
  map_add' x y := by simp [Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum, Finsupp.smul_single]

def realize : (Label → ℚ) →ₗ[ℚ] Chain 4 (HSpace 5) := realizeWith simplex

def realizeFaces : (Face → ℚ) →ₗ[ℚ] Chain 3 (HSpace 5) :=
  realizeWith fun f => simplexFace (simplex f.2.val) f.1

private def deletePhase (k : Fin 5) : Label ≃ {a : Label // a k = 0} × Fin 3 where
  toFun a := (⟨Function.update a k 0, by simp⟩, a k)
  invFun p := Function.update p.1.val k p.2
  left_inv a := by simp [Function.update_idem, Function.update_eq_self]
  right_inv := by
    rintro ⟨⟨a, ha⟩, q⟩
    simp [Function.update_idem, ← ha, Function.update_eq_self]

/-- Compatibility of the oriented simplicial boundary with the official singular boundary. -/
theorem realize_boundary (x : Label → ℚ) : boundary 3 (realize x) = realizeFaces (boundaryMap x) := by
  classical
  change boundary 3 (∑ a, Finsupp.single (simplex a) (x a)) =
    ∑ f : Face, Finsupp.single (simplexFace (simplex f.2.val) f.1) (boundaryMap x f)
  rw [map_sum, Fintype.sum_sigma]
  simp_rw [boundary_single]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← (deletePhase k).symm.sum_comp (fun a => Finsupp.single (simplexFace (simplex a) k)
    (x a * (-1 : ℚ)^k.val)), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ q, Finsupp.single (simplexFace (simplex (Function.update a.val k q)) k)
      (x (Function.update a.val k q) * (-1 : ℚ)^k.val)) =
    Finsupp.single _ ((-1 : ℚ)^k.val * ∑ q, x (Function.update a.val k q))
  simp_rw [simplex_face_update]
  rw [mul_comm, Finset.sum_mul]
  exact (map_sum (Finsupp.singleAddHom _) _ _).symm

private theorem coefficient_labelOf (b : BinaryLabel) (s : Finset (Fin 5)) :
    coefficient b (labelOf b s) = (-1 : ℚ)^s.card := by
  have he (i : Fin 5) : edge (b i) (labelOf b s i) = if i ∈ s then -1 else 1 := by
    unfold labelOf
    by_cases hi : i ∈ s <;> simp only [hi, if_true, if_false] <;> generalize b i = j <;> fin_cases j <;> rfl
  simp [coefficient, he]

private theorem labelOf_injective (b : BinaryLabel) : Function.Injective (labelOf b) := by
  intro s t he
  ext i
  have hi := congrFun he i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [labelOf] <;>
    have h := congrArg Fin.val hi <;> simp at h

private theorem outside_zero (b : BinaryLabel) (a : Label) (h : a ∉ Set.range (labelOf b)) :
    coefficient b a = 0 := by
  classical
  let s := Finset.univ.filter fun i => a i = (b i).succ
  have hn : labelOf b s ≠ a := fun eq => h ⟨s,eq⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [labelOf, s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  generalize b i = t at hi ⊢
  generalize a i = q at hi ⊢
  fin_cases t <;> fin_cases q <;> first | rfl | exact (hi (by decide)).elim

/-- An equality of actual singular chains, with the Pham sign convention. -/
theorem realize_signedChamber (b : BinaryLabel) :
    realize (signedChamber b).val = (translatedCycle (asTuple b)).val := by
  classical
  rw [translatedCycle_val, chain, map_sum]
  let f := fun a : Label => Finsupp.single (simplex a) (coefficient b a)
  change ∑ a, f a = _
  calc
    _ = ∑ a ∈ Finset.univ.image (labelOf b), f a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      have hn : a ∉ Set.range (labelOf b) := by simpa using ha
      simp [f, outside_zero b a hn]
    _ = _ := by
      rw [Finset.sum_image (labelOf_injective b).injOn]
      apply Finset.sum_congr rfl
      intro s _
      simp only [f, simplex_labelOf, coefficient_labelOf, pushAlong_single]

private theorem realize_supported (x : Label → ℚ) :
    ChainIn (cubic ∩ (points 5 \ hyperplane 5)) (realize x) := by
  rw [show realize x = ∑ a, Finsupp.single (simplex a) (x a) from rfl]
  let S := cubic ∩ (points 5 \ hyperplane 5)
  change (∑ a, Finsupp.single (simplex a) (x a)) ∈ chainsIn S 4
  apply (chainsIn S 4).sum_mem
  intro a _ s hs t
  by_cases h : simplex a = s
  · subst s; exact simplex_supported a t
  · simp [h] at hs

/-- Realization of top simplicial cycles in the official rational four-cycle module. -/
def realizeCycles : TopCycles →ₗ[ℚ] fourCycles cubic :=
  (realize.comp (LinearMap.ker boundaryMap).subtype).codRestrict (fourCycles cubic) fun x => by
    change realize x.val ∈ fourCycles cubic
    refine ⟨?_, ?_⟩
    · intro s hs t
      exact (realize_supported x.val s hs t).1
    · change boundary 3 (realize x.val) = 0
      rw [realize_boundary, LinearMap.mem_ker.mp x.property, map_zero]

/-- The diagram from simplicial top cycles to actual primitive projective classes
agrees generator by generator with the geometric Pham cycle map. -/
theorem realizeCycles_class (b : BinaryLabel) :
    fourCycleClass cubic (realizeCycles (signedChamber b)) = (translatedClass (asTuple b)).val :=
  congrArg (fourCycleClass cubic) (Subtype.ext (realize_signedChamber b))

end
end OMA.FermatFourfold.Pham.Join
