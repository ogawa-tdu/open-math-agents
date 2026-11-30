import HodgeFourfold
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Primitive middle classes of the Segre fourfold

The rational cap operator here acts on the official singular chains for any
specified closed two-cochain on the carrier. The cohomology-ring calculation
is in the actual polynomial quotient by the two cubic monomials. The three
geometric carriers in projective 8-space satisfy the official common-center
condition. The last theorem connects these results subject to explicit
homological comparison data on the Segre variety.
-/

namespace OMA.HodgeFourCycles

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

noncomputable def vertexPull {a b : ℕ} (s : Simplex b E)
    (f : Fin (a + 1) → Fin (b + 1)) : Simplex a E :=
  s.comp ⟨_root_.stdSimplex.map f, _root_.stdSimplex.continuous_map f⟩

theorem vertexPull_comp {a b d : ℕ} (s : Simplex d E)
    (f : Fin (b + 1) → Fin (d + 1)) (g : Fin (a + 1) → Fin (b + 1)) :
    vertexPull (vertexPull s f) g = vertexPull s (f ∘ g) := by
  ext x
  change s (_root_.stdSimplex.map f (_root_.stdSimplex.map g x)) = _
  rw [_root_.stdSimplex.map_comp_apply] <;> rfl

theorem simplexFace_eq_vertexPull {d : ℕ} (s : Simplex (d + 1) E) (i : Fin (d + 2)) :
    simplexFace s i = vertexPull s i.succAbove := rfl

def frontIndex {a b : ℕ} (hab : a ≤ b) (i : Fin a) : Fin b :=
  ⟨i.val, lt_of_lt_of_le i.isLt hab⟩

def backIndex {k : ℕ} (i : Fin (k + 1)) : Fin (k + 3) :=
  ⟨i.val + 2, by have := i.isLt; omega⟩

noncomputable def frontTwo {k : ℕ} (s : Simplex (k + 2) E) : Simplex 2 E :=
  vertexPull s (frontIndex (by omega))

noncomputable def backTwo {k : ℕ} (s : Simplex (k + 2) E) : Simplex k E :=
  vertexPull s backIndex

noncomputable def frontThree {k : ℕ} (s : Simplex (k + 3) E) : Simplex 3 E :=
  vertexPull s (frontIndex (by omega))

def earlyIndex {k : ℕ} (i : Fin 3) : Fin (k + 4) := frontIndex (by omega) i

private theorem skip_val {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  by_cases h : j.castSucc < i
  · have hv : j.val < i.val := h
    rw [Fin.succAbove_of_castSucc_lt _ _ h, if_pos hv] <;> rfl
  · have hv : ¬ j.val < i.val := h
    rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h), if_neg hv] <;> rfl

theorem frontTwo_early_face {k : ℕ} (s : Simplex (k + 3) E) (i : Fin 3) :
    frontTwo (simplexFace s (earlyIndex i)) = simplexFace (frontThree s) i.castSucc := by
  simp only [frontTwo, frontThree, simplexFace_eq_vertexPull, vertexPull_comp]
  apply congrArg (vertexPull s)
  funext j
  apply Fin.ext
  simp only [Function.comp_apply, skip_val, Fin.val_castSucc, earlyIndex, frontIndex]

theorem backTwo_early_face {k : ℕ} (s : Simplex (k + 3) E) (i : Fin 3) :
    backTwo (simplexFace s (earlyIndex i)) = simplexFace (backTwo s) 0 := by
  simp only [backTwo, simplexFace_eq_vertexPull, vertexPull_comp]
  apply congrArg (vertexPull s)
  funext j
  apply Fin.ext
  have := i.isLt
  simp only [Function.comp_apply, skip_val, Fin.val_zero, earlyIndex, frontIndex, backIndex,
    Nat.not_lt_zero, if_false]
  split_ifs <;> simp_all <;> omega

theorem frontTwo_late_face {k : ℕ} (s : Simplex (k + 3) E) (j : Fin (k + 1)) :
    frontTwo (simplexFace s j.succ.succ.succ) = frontTwo s := by
  simp only [frontTwo, simplexFace_eq_vertexPull, vertexPull_comp]
  apply congrArg (vertexPull s)
  funext i
  apply Fin.ext
  have := i.isLt
  simp only [Function.comp_apply, skip_val, Fin.val_succ, frontIndex]
  split_ifs <;> omega

theorem backTwo_late_face {k : ℕ} (s : Simplex (k + 3) E) (j : Fin (k + 1)) :
    backTwo (simplexFace s j.succ.succ.succ) = simplexFace (backTwo s) j.succ := by
  simp only [backTwo, simplexFace_eq_vertexPull, vertexPull_comp]
  apply congrArg (vertexPull s)
  funext i
  apply Fin.ext
  simp only [Function.comp_apply, skip_val, Fin.val_succ, backIndex]
  split_ifs <;> omega

theorem frontThree_last_face {k : ℕ} (s : Simplex (k + 3) E) :
    simplexFace (frontThree s) (3 : Fin 4) = frontTwo s := by
  simp only [frontTwo, frontThree, simplexFace_eq_vertexPull, vertexPull_comp]
  apply congrArg (vertexPull s)
  funext i
  apply Fin.ext
  have hi : i.val < 3 := i.isLt
  simpa only [Function.comp_apply, frontIndex, skip_val, show (3 : Fin 4).val = 3 by rfl,
    if_pos hi]

end OMA.HodgeFourCycles

namespace OMA.HodgeFourCycles

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

variable {E : Type*} [TopologicalSpace E]

/-- Alexander–Whitney cap by a degree-two cochain. Its value on the front
triangle multiplies the simplex on the remaining vertices, starting at vertex two. -/
noncomputable def capTwo (k : ℕ) (φ : Simplex 2 E → ℚ) :
    Chain (k + 2) E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ
    (fun s => Finsupp.single (backTwo s) (φ (frontTwo s)))

def IsTwoCocycleOn (X : Set E) (φ : Simplex 2 E → ℚ) : Prop :=
  ∀ s : Simplex 3 E, (∀ t, s t ∈ X) →
    (∑ i : Fin 4, (-1 : ℚ) ^ i.val * φ (simplexFace s i)) = 0

theorem capTwo_single {k : ℕ} (φ : Simplex 2 E → ℚ) (s : Simplex (k + 2) E) (q : ℚ) :
    capTwo k φ (Finsupp.single s q) = Finsupp.single (backTwo s) (q * φ (frontTwo s)) := by
  simp [capTwo, Finsupp.smul_single, smul_eq_mul]

theorem chainIn_capTwo {k : ℕ} {X : Set E} (φ : Simplex 2 E → ℚ)
    {c : Chain (k + 2) E} (hc : ChainIn X c) : ChainIn X (capTwo k φ c) := by
  classical
  change capTwo k φ c ∈ chainsIn X k
  rw [capTwo, Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  apply (chainsIn X k).sum_mem
  intro s hs
  apply (chainsIn X k).smul_mem
  intro u hu t
  by_cases he : backTwo s = u
  · subst u
    exact hc s (Finsupp.mem_support_iff.mp hs) _
  · simp [he] at hu

private theorem capTwo_boundary_single {k : ℕ} {X : Set E} {φ : Simplex 2 E → ℚ}
    (hφ : IsTwoCocycleOn X φ) (s : Simplex (k + 3) E) (hs : ∀ t, s t ∈ X) (q : ℚ) :
    capTwo k φ (boundary (k + 2) (Finsupp.single s q)) =
      boundary k (capTwo (k + 1) φ (Finsupp.single s q)) := by
  classical
  let F (i : Fin (k + 4)) : Chain k E :=
    Finsupp.single (backTwo (simplexFace s i))
      ((q * (-1 : ℚ) ^ i.val) * φ (frontTwo (simplexFace s i)))
  let G (i : Fin (k + 2)) : Chain k E :=
    Finsupp.single (simplexFace (backTwo s) i) ((q * φ (frontTwo s)) * (-1 : ℚ) ^ i.val)
  let v (i : Fin 4) := φ (simplexFace (frontThree s) i)
  have last : v 3 = φ (frontTwo s) := congrArg φ (frontThree_last_face s)
  have cocycle : (∑ i : Fin 4, (-1 : ℚ) ^ i.val * v i) = 0 :=
    hφ (frontThree s) (fun t => hs _)
  have low (i : Fin 3) :
      F (earlyIndex i) = Finsupp.single (simplexFace (backTwo s) 0)
        ((q * (-1 : ℚ) ^ i.val) * v i.castSucc) := by
    dsimp only [F]
    rw [backTwo_early_face s i, frontTwo_early_face s i] <;> rfl
  have first : F (earlyIndex 0) + F (earlyIndex 1) + F (earlyIndex 2) = G 0 := by
    rw [low, low, low, ← Finsupp.single_add, ← Finsupp.single_add]
    apply congrArg (Finsupp.single (simplexFace (backTwo s) 0))
    change q * (-1 : ℚ)^0 * v 0 + q * (-1 : ℚ)^1 * v 1 +
      q * (-1 : ℚ)^2 * v 2 = (q * φ (frontTwo s)) * (-1 : ℚ)^0
    rw [← last]
    norm_num [Fin.sum_univ_succ] at cocycle
    rw [show v (Fin.succ (2 : Fin 3)) = v 3 by rfl] at cocycle
    linear_combination q * cocycle
  have tail (j : Fin (k + 1)) : F j.succ.succ.succ = G j.succ := by
    simp only [F, G, backTwo_late_face, frontTwo_late_face, Fin.val_succ]
    apply congrArg (Finsupp.single _)
    simp only [pow_succ]
    ring
  have splitFirst :
      (∑ i, F i) = F (earlyIndex 0) + (F (earlyIndex 1) +
        (F (earlyIndex 2) + ∑ j : Fin (k + 1), F j.succ.succ.succ)) := by
    rw [Fin.sum_univ_succ F, Fin.sum_univ_succ (fun i => F i.succ),
      Fin.sum_univ_succ (fun i => F i.succ.succ)] <;> rfl
  simp only [boundary_single, map_sum, capTwo_single]
  change (∑ i, F i) = ∑ i, G i
  rw [splitFirst, Fin.sum_univ_succ G]
  simp_rw [tail]
  rw [← first]
  abel

/-- A degree-two cocycle on X commutes with boundary on chains in X.
The even cochain degree gives the positive sign. -/
theorem capTwo_boundary {k : ℕ} {X : Set E} {φ : Simplex 2 E → ℚ}
    (hφ : IsTwoCocycleOn X φ) (c : Chain (k + 3) E) (hc : ChainIn X c) :
    capTwo k φ (boundary (k + 2) c) = boundary k (capTwo (k + 1) φ c) := by
  classical
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  rw [← he]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  exact capTwo_boundary_single hφ s (hc s (Finsupp.mem_support_iff.mp hs)) _

end OMA.HodgeFourCycles

namespace OMA.HodgeFourCycles

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

/-- Two-cycles and boundaries in the same supported singular-chain complex as FourHomology. -/
noncomputable def twoCycles (X : Set E) : Submodule ℚ (Chain 2 E) :=
  chainsIn X 2 ⊓ LinearMap.ker (boundary 1)

noncomputable def boundaryToTwoCycles (X : Set E) : chainsIn X 3 →ₗ[ℚ] twoCycles X :=
  ((boundary 2).comp (chainsIn X 3).subtype).codRestrict (twoCycles X) fun b =>
    ⟨chainIn_boundary b.property, boundary_boundary b.val⟩

noncomputable def twoBoundaries (X : Set E) : Submodule ℚ (twoCycles X) :=
  LinearMap.range (boundaryToTwoCycles X)

abbrev TwoHomology (X : Set E) := (twoCycles X) ⧸ twoBoundaries X

noncomputable def twoCycleClass (X : Set E) : twoCycles X →ₗ[ℚ] TwoHomology X :=
  (twoBoundaries X).mkQ

theorem mem_twoBoundaries {X : Set E} (c : twoCycles X) :
    c ∈ twoBoundaries X ↔ ∃ b : Chain 3 E, ChainIn X b ∧ boundary 2 b = c.val := by
  constructor
  · rintro ⟨b, h⟩
    exact ⟨b.val, b.property, congrArg Subtype.val h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨⟨b, hb⟩, Subtype.ext h⟩

theorem twoCycleClass_eq_iff {X : Set E} (c a : twoCycles X) :
    twoCycleClass X c = twoCycleClass X a ↔
      ∃ b : Chain 3 E, ChainIn X b ∧ boundary 2 b = c.val - a.val :=
  (Submodule.Quotient.eq (twoBoundaries X)).trans (mem_twoBoundaries (c - a))

/-- Capping by a two-cocycle on X sends supported four-cycles to supported two-cycles. -/
noncomputable def capTwoOnFourCycles (X : Set E) (φ : Simplex 2 E → ℚ)
    (hφ : IsTwoCocycleOn X φ) : fourCycles X →ₗ[ℚ] twoCycles X :=
  ((capTwo 2 φ).comp (fourCycles X).subtype).codRestrict (twoCycles X) fun c => by
    refine ⟨chainIn_capTwo φ c.property.1, ?_⟩
    change boundary 1 (capTwo 2 φ c.val) = 0
    rw [← capTwo_boundary (k := 1) hφ c.val c.property.1,
      (show boundary 3 c.val = 0 from c.property.2), map_zero]

/-- A five-chain witnessing homology of two four-chains gives an explicit
three-chain witnessing homology of their caps. -/
theorem capped_homology_witness {X : Set E} {φ : Simplex 2 E → ℚ}
    (hφ : IsTwoCocycleOn X φ) {c a : Chain 4 E} {b : Chain 5 E}
    (hb : ChainIn X b) (h : boundary 4 b = c - a) :
    ChainIn X (capTwo 3 φ b) ∧ boundary 2 (capTwo 3 φ b) = capTwo 2 φ c - capTwo 2 φ a := by
  refine ⟨chainIn_capTwo φ hb, ?_⟩
  rw [← capTwo_boundary (k := 2) hφ b hb, h, map_sub]

/-- Cap product with the supplied rational two-cocycle on the homology of X. -/
noncomputable def capFourHomology (X : Set E) (φ : Simplex 2 E → ℚ)
    (hφ : IsTwoCocycleOn X φ) : FourHomology X →ₗ[ℚ] TwoHomology X :=
  (fourBoundaries X).mapQ (twoBoundaries X) (capTwoOnFourCycles X φ hφ) (by
    intro a ha
    obtain ⟨b, hb, hab⟩ := (mem_fourBoundaries a).mp ha
    refine (mem_twoBoundaries _).mpr ⟨capTwo 3 φ b, chainIn_capTwo φ hb, ?_⟩
    change boundary 2 (capTwo 3 φ b) = capTwo 2 φ a.val
    rw [← capTwo_boundary (k := 2) hφ b hb, hab])

theorem capFourHomology_class (X : Set E) (φ : Simplex 2 E → ℚ)
    (hφ : IsTwoCocycleOn X φ) (c : fourCycles X) :
    capFourHomology X φ hφ (fourCycleClass X c) =
      twoCycleClass X (capTwoOnFourCycles X φ hφ c) := rfl

/-- A class is killed by the supplied cap precisely when the actual capped
representative bounds a three-chain in X. -/
theorem capFourHomology_class_eq_zero_iff (X : Set E) (φ : Simplex 2 E → ℚ)
    (hφ : IsTwoCocycleOn X φ) (c : fourCycles X) :
    capFourHomology X φ hφ (fourCycleClass X c) = 0 ↔
      ∃ b : Chain 3 E, ChainIn X b ∧ boundary 2 b = capTwo 2 φ c.val := by
  rw [capFourHomology_class, ← (twoCycleClass X).map_zero, twoCycleClass_eq_iff]
  change (∃ b : Chain 3 E, ChainIn X b ∧ boundary 2 b = capTwo 2 φ c.val - 0) ↔ _
  simp

noncomputable def includeTwoCycles {X Y : Set E} (hYX : Y ⊆ X) :
    twoCycles Y →ₗ[ℚ] twoCycles X :=
  Submodule.inclusion (by
    intro a ha
    obtain ⟨hs, hc⟩ : ChainIn Y a ∧ IsCycle a := ha
    exact ⟨fun s h t => hYX (hs s h t), hc⟩)

noncomputable def includeTwoHomology {X Y : Set E} (hYX : Y ⊆ X) :
    TwoHomology Y →ₗ[ℚ] TwoHomology X :=
  (twoBoundaries Y).mapQ (twoBoundaries X) (includeTwoCycles hYX) (by
    intro a ha
    obtain ⟨b, hb, h⟩ := (mem_twoBoundaries a).mp ha
    exact (mem_twoBoundaries (includeTwoCycles hYX a)).mpr
      ⟨b, fun s hs t => hYX (hb s hs t), h⟩)

theorem restrictTwoCocycle {X Y : Set E} (hYX : Y ⊆ X) {φ : Simplex 2 E → ℚ}
    (hφ : IsTwoCocycleOn X φ) : IsTwoCocycleOn Y φ :=
  fun s hs => hφ s (fun t => hYX (hs t))

/-- The cap of a class coming from Y is the image of its cap inside Y. -/
theorem capFourHomology_natural {X Y : Set E} (hYX : Y ⊆ X) (φ : Simplex 2 E → ℚ)
    (hφ : IsTwoCocycleOn X φ) (u : FourHomology Y) :
    capFourHomology X φ hφ (includeFourHomology hYX u) =
      includeTwoHomology hYX (capFourHomology Y φ (restrictTwoCocycle hYX hφ) u) := by
  obtain ⟨c, rfl⟩ := (fourBoundaries Y).mkQ_surjective u
  rfl

/-- For a verified polarization cocycle, this specializes the primitive-class condition
to one check on the capped representative in the official singular-chain complex. -/
theorem mem_primitiveFourClasses_cap_iff {n : ℕ} (X : Set (HSpace n))
    (φ : Simplex 2 (HSpace n) → ℚ) (hφ : IsTwoCocycleOn X φ) (c : fourCycles X) :
    fourCycleClass X c ∈ primitiveFourClasses X (capFourHomology X φ hφ) ↔
      fourCycleClass X c ∈ diagonalFourClasses X ∧
      ∃ b : Chain 3 (HSpace n), ChainIn X b ∧ boundary 2 b = capTwo 2 φ c.val := by
  change (_ ∧ capFourHomology X φ hφ (fourCycleClass X c) = 0) ↔ _
  rw [capFourHomology_class_eq_zero_iff]
  rfl

end OMA.HodgeFourCycles

namespace OMA.HodgeFourCycles

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

variable {E : Type*} [TopologicalSpace E]

noncomputable def coboundaryOne (ψ : Simplex 1 E → ℚ) (u : Simplex 2 E) : ℚ :=
  ψ (simplexFace u 0) - ψ (simplexFace u 1) + ψ (simplexFace u 2)

noncomputable def frontOne {k : ℕ} (s : Simplex (k + 1) E) : Simplex 1 E :=
  vertexPull s (frontIndex (by omega))

noncomputable def backOne {k : ℕ} (s : Simplex (k + 1) E) : Simplex k E :=
  vertexPull s Fin.succ

noncomputable def capOne (k : ℕ) (ψ : Simplex 1 E → ℚ) :
    Chain (k + 1) E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single (backOne s) (ψ (frontOne s)))

theorem capOne_single {k : ℕ} (ψ : Simplex 1 E → ℚ) (s : Simplex (k + 1) E) (q : ℚ) :
    capOne k ψ (Finsupp.single s q) = Finsupp.single (backOne s) (q * ψ (frontOne s)) := by
  simp [capOne, Finsupp.smul_single, smul_eq_mul]

theorem chainIn_capOne {k : ℕ} {X : Set E} (ψ : Simplex 1 E → ℚ)
    {c : Chain (k + 1) E} (hc : ChainIn X c) : ChainIn X (capOne k ψ c) := by
  classical
  change capOne k ψ c ∈ chainsIn X k
  rw [capOne, Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  apply (chainsIn X k).sum_mem
  intro s hs
  apply (chainsIn X k).smul_mem
  intro u hu t
  by_cases he : backOne s = u
  · subst u
    exact hc s (Finsupp.mem_support_iff.mp hs) _
  · simp [he] at hu

private theorem edge_early_four (s : Simplex 4 E) (i : Fin 2) :
    frontOne (simplexFace s (frontIndex (by decide) i)) =
      simplexFace (frontTwo s) i.castSucc := by
  simp only [frontOne, frontTwo, simplexFace_eq_vertexPull, vertexPull_comp]
  apply congrArg (vertexPull s)
  funext j
  fin_cases i <;> fin_cases j <;> rfl

private theorem backOne_early_four (s : Simplex 4 E) (i : Fin 2) :
    backOne (simplexFace s (frontIndex (by decide) i)) = backTwo s := by
  simp only [backOne, backTwo, simplexFace_eq_vertexPull, vertexPull_comp]
  apply congrArg (vertexPull s)
  funext j
  fin_cases i <;> fin_cases j <;> rfl

private theorem edge_late_four (s : Simplex 4 E) (i : Fin 3) :
    frontOne (simplexFace s i.succ.succ) = frontOne s := by
  simp only [frontOne, simplexFace_eq_vertexPull, vertexPull_comp]
  apply congrArg (vertexPull s)
  funext j
  fin_cases i <;> fin_cases j <;> rfl

private theorem backOne_late_four (s : Simplex 4 E) (i : Fin 3) :
    backOne (simplexFace s i.succ.succ) = simplexFace (backOne s) i.succ := by
  simp only [backOne, simplexFace_eq_vertexPull, vertexPull_comp]
  apply congrArg (vertexPull s)
  funext j
  fin_cases i <;> fin_cases j <;> rfl

private theorem backOne_zero_face_four (s : Simplex 4 E) :
    simplexFace (backOne s) 0 = backTwo s := by
  simp only [backOne, backTwo, simplexFace_eq_vertexPull, vertexPull_comp]
  apply congrArg (vertexPull s)
  funext j
  fin_cases j <;> rfl

private theorem frontTwo_last_face_four (s : Simplex 4 E) :
    simplexFace (frontTwo s) 2 = frontOne s := by
  simp only [frontOne, frontTwo, simplexFace_eq_vertexPull, vertexPull_comp]
  apply congrArg (vertexPull s)
  funext j
  fin_cases j <;> rfl

private theorem capOne_boundary_four_single (ψ : Simplex 1 E → ℚ) (s : Simplex 4 E) (q : ℚ) :
    capOne 2 ψ (boundary 3 (Finsupp.single s q)) + boundary 2 (capOne 3 ψ (Finsupp.single s q)) =
      capTwo 2 (coboundaryOne ψ) (Finsupp.single s q) := by
  let F (i : Fin 5) : Chain 2 E := Finsupp.single (backOne (simplexFace s i))
    ((q * (-1 : ℚ)^i.val) * ψ (frontOne (simplexFace s i)))
  let G (j : Fin 4) : Chain 2 E := Finsupp.single (simplexFace (backOne s) j)
    ((q * ψ (frontOne s)) * (-1 : ℚ)^j.val)
  have low (i : Fin 2) : F (frontIndex (by decide) i) =
      Finsupp.single (backTwo s) ((q * (-1 : ℚ)^i.val) * ψ (simplexFace (frontTwo s) i.castSucc)) := by
    dsimp only [F]
    rw [edge_early_four s i, backOne_early_four s i] <;> rfl
  have first : F 0 + F 1 + G 0 = Finsupp.single (backTwo s) (q * coboundaryOne ψ (frontTwo s)) := by
    rw [show (0 : Fin 5) = frontIndex (by decide) (0 : Fin 2) by rfl,
      show (1 : Fin 5) = frontIndex (by decide) (1 : Fin 2) by rfl, low, low]
    dsimp only [G]
    rw [backOne_zero_face_four, ← Finsupp.single_add, ← Finsupp.single_add]
    apply congrArg (Finsupp.single _)
    change q * (-1 : ℚ)^0 * ψ (simplexFace (frontTwo s) 0) +
      q * (-1 : ℚ)^1 * ψ (simplexFace (frontTwo s) 1) + q * ψ (frontOne s) * (-1 : ℚ)^0 =
      q * coboundaryOne ψ (frontTwo s)
    rw [coboundaryOne, frontTwo_last_face_four]
    ring
  have cancel (j : Fin 3) : F j.succ.succ + G j.succ = 0 := by
    simp only [F, G, edge_late_four, backOne_late_four, Fin.val_succ, ← Finsupp.single_add]
    have h : q * (-1 : ℚ)^(j.val+1+1) * ψ (frontOne s) +
        q * ψ (frontOne s) * (-1 : ℚ)^(j.val+1) = 0 := by
      simp only [pow_succ]
      ring
    rw [h, Finsupp.single_zero]
  have tail : (∑ j : Fin 3, F j.succ.succ) + (∑ j : Fin 3, G j.succ) = 0 := by
    rw [← Finset.sum_add_distrib]
    simp only [cancel, Finset.sum_const_zero]
  simp only [boundary_single, map_sum, capOne_single, capTwo_single]
  change (∑ i, F i) + (∑ j, G j) = _
  rw [Fin.sum_univ_succ F, Fin.sum_univ_succ (fun i => F i.succ), Fin.sum_univ_succ G]
  calc
    _ = (F 0 + F 1 + G 0) + ((∑ j : Fin 3, F j.succ.succ) + ∑ j : Fin 3, G j.succ) := by
      change F 0 + (F 1 + _) + (G 0 + _) = _
      abel
    _ = _ := by rw [tail, add_zero, first]

/-- The degree-four Alexander–Whitney cochain homotopy with the front-edge convention. -/
theorem capOne_boundary_four (ψ : Simplex 1 E → ℚ) (c : Chain 4 E) :
    capOne 2 ψ (boundary 3 c) + boundary 2 (capOne 3 ψ c) = capTwo 2 (coboundaryOne ψ) c := by
  classical
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  rw [← he]
  simp only [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  exact capOne_boundary_four_single ψ s _

private theorem capTwo_diff_on {X : Set E} (α β : Simplex 2 E → ℚ) (ψ : Simplex 1 E → ℚ)
    (hab : ∀ s : Simplex 2 E, (∀ t, s t ∈ X) → α s - β s = coboundaryOne ψ s)
    (c : Chain 4 E) (hc : ChainIn X c) :
    capTwo 2 α c - capTwo 2 β c = capTwo 2 (coboundaryOne ψ) c := by
  classical
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  rw [← he]
  simp only [map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have h := hab (frontTwo s) (fun t => hc s (Finsupp.mem_support_iff.mp hs) _)
  simp only [capTwo_single, ← Finsupp.single_sub, ← mul_sub, h]

/-- Cohomologous rational two-cocycles on X induce the same cap map on H₄(X).
The bounding three-chain is the cap of the original four-cycle by their difference's primitive. -/
theorem capFourHomology_eq_of_coboundary (X : Set E) (α β : Simplex 2 E → ℚ)
    (hα : IsTwoCocycleOn X α) (hβ : IsTwoCocycleOn X β) (ψ : Simplex 1 E → ℚ)
    (hab : ∀ s : Simplex 2 E, (∀ t, s t ∈ X) → α s - β s = coboundaryOne ψ s) :
    capFourHomology X α hα = capFourHomology X β hβ := by
  apply LinearMap.ext
  intro u
  obtain ⟨c, rfl⟩ := (fourBoundaries X).mkQ_surjective u
  change capFourHomology X α hα (fourCycleClass X c) =
    capFourHomology X β hβ (fourCycleClass X c)
  rw [capFourHomology_class, capFourHomology_class, twoCycleClass_eq_iff]
  refine ⟨capOne 3 ψ c.val, chainIn_capOne ψ c.property.1, ?_⟩
  change boundary 2 (capOne 3 ψ c.val) = capTwo 2 α c.val - capTwo 2 β c.val
  rw [capTwo_diff_on α β ψ hab c.val c.property.1]
  have h := capOne_boundary_four ψ c.val
  rw [(show boundary 3 c.val = 0 from c.property.2), map_zero, zero_add] at h
  exact h

end OMA.HodgeFourCycles

namespace OMA.HodgeFourCycles

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

noncomputable def supportedBoundary (X : Set E) (k : ℕ) :
    chainsIn X (k+1) →ₗ[ℚ] chainsIn X k :=
  ((boundary k).comp (chainsIn X (k+1)).subtype).codRestrict (chainsIn X k)
    fun b => chainIn_boundary b.property

noncomputable def cycleAsFourChain (X : Set E) : fourCycles X →ₗ[ℚ] chainsIn X 4 :=
  Submodule.inclusion (by intro c hc; exact hc.1)

/-- Rational four-cochains on X whose coboundary is zero. -/
noncomputable def closedFourCochains (X : Set E) : Submodule ℚ (Module.Dual ℚ (chainsIn X 4)) :=
  LinearMap.ker (supportedBoundary X 4).dualMap

/-- A closed cochain vanishes on supported boundaries and hence evaluates on homology. -/
noncomputable def evalClosedFour (X : Set E) (φ : closedFourCochains X) :
    Module.Dual ℚ (FourHomology X) :=
  (fourBoundaries X).liftQ (φ.val.comp (cycleAsFourChain X)) (by
    rintro c ⟨b, rfl⟩
    exact congrArg (fun ψ : Module.Dual ℚ (chainsIn X 5) => ψ b) φ.property)

theorem evalClosedFour_class (X : Set E) (φ : closedFourCochains X) (c : fourCycles X) :
    evalClosedFour X φ (fourCycleClass X c) = φ.val (cycleAsFourChain X c) := rfl

noncomputable def closedKronecker (X : Set E) :
    closedFourCochains X →ₗ[ℚ] Module.Dual ℚ (FourHomology X) where
  toFun := evalClosedFour X
  map_add' φ ψ := by
    apply LinearMap.ext
    intro u
    obtain ⟨c, rfl⟩ := (fourBoundaries X).mkQ_surjective u
    rfl
  map_smul' q φ := by
    apply LinearMap.ext
    intro u
    obtain ⟨c, rfl⟩ := (fourBoundaries X).mkQ_surjective u
    rfl

noncomputable def coboundaryToClosedFour (X : Set E) :
    Module.Dual ℚ (chainsIn X 3) →ₗ[ℚ] closedFourCochains X :=
  (supportedBoundary X 3).dualMap.codRestrict (closedFourCochains X) (by
    intro ψ
    apply LinearMap.ext
    intro b
    change ψ (supportedBoundary X 3 (supportedBoundary X 4 b)) = 0
    have h : supportedBoundary X 3 (supportedBoundary X 4 b) = 0 :=
      Subtype.ext (boundary_boundary b.val)
    rw [h, map_zero])

noncomputable def fourCoboundaries (X : Set E) : Submodule ℚ (closedFourCochains X) :=
  LinearMap.range (coboundaryToClosedFour X)

abbrev FourCohomology (X : Set E) := (closedFourCochains X) ⧸ fourCoboundaries X

/-- The pairing between rational fourth cohomology and fourth homology, formed
on the supported chain complex used by the site. -/
noncomputable def kroneckerFour (X : Set E) :
    FourCohomology X →ₗ[ℚ] Module.Dual ℚ (FourHomology X) :=
  (fourCoboundaries X).liftQ (closedKronecker X) (by
    rintro φ ⟨ψ, rfl⟩
    apply LinearMap.ext
    intro u
    obtain ⟨c, rfl⟩ := (fourBoundaries X).mkQ_surjective u
    change ψ (supportedBoundary X 3 (cycleAsFourChain X c)) = 0
    have h : supportedBoundary X 3 (cycleAsFourChain X c) = 0 := Subtype.ext c.property.2
    rw [h, map_zero])

theorem kroneckerFour_classes (X : Set E) (φ : closedFourCochains X) (c : fourCycles X) :
    kroneckerFour X ((fourCoboundaries X).mkQ φ) (fourCycleClass X c) =
      φ.val (cycleAsFourChain X c) := rfl

/-- Supplying the geometric Poincaré-duality map of an oriented real eight-manifold
in the direction H₄ → H⁴ would turn this composition into its middle intersection pairing. -/
noncomputable def pairingFromFourDuality (X : Set E)
    (D : FourHomology X →ₗ[ℚ] FourCohomology X) :
    FourHomology X →ₗ[ℚ] Module.Dual ℚ (FourHomology X) := (kroneckerFour X).comp D

theorem pairingFromFourDuality_class (X : Set E) (D : FourHomology X →ₗ[ℚ] FourCohomology X)
    (x : FourHomology X) (φ : closedFourCochains X) (hφ : D x = (fourCoboundaries X).mkQ φ)
    (c : fourCycles X) :
    pairingFromFourDuality X D x (fourCycleClass X c) = φ.val (cycleAsFourChain X c) := by
  change kroneckerFour X (D x) (fourCycleClass X c) = _
  rw [hφ, kroneckerFour_classes]

end OMA.HodgeFourCycles

namespace OMA.HodgeFourCycles

variable {E : Type*} [TopologicalSpace E]

/-- A closed four-cochain vanishing on every cycle is a coboundary over ℚ. -/
theorem kroneckerFour_injective (X : Set E) : Function.Injective (kroneckerFour X) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  obtain ⟨φ, rfl⟩ := (fourCoboundaries X).mkQ_surjective u
  apply (Submodule.Quotient.mk_eq_zero (fourCoboundaries X)).mpr
  have hann : φ.val ∈ (LinearMap.ker (supportedBoundary X 3)).dualAnnihilator := by
    apply ((LinearMap.ker (supportedBoundary X 3)).mem_dualAnnihilator φ.val).mpr
    intro z hz
    let c : fourCycles X := ⟨z.val, z.property, congrArg Subtype.val hz⟩
    exact congrArg (fun F : Module.Dual ℚ (FourHomology X) => F (fourCycleClass X c)) hu
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hann
  obtain ⟨ψ, hψ⟩ := hann
  exact ⟨ψ, Subtype.ext hψ⟩

/-- A rational functional on homology extends from cycles to a cochain on X. -/
theorem kroneckerFour_surjective (X : Set E) : Function.Surjective (kroneckerFour X) := by
  intro F
  have hi : Function.Injective (cycleAsFourChain X) := by
    intro c d h
    exact Subtype.ext (congrArg (fun z : chainsIn X 4 => z.val) h)
  obtain ⟨φ, hφ⟩ := LinearMap.dualMap_surjective_of_injective hi (F.comp (fourCycleClass X))
  have ev (c : fourCycles X) : φ (cycleAsFourChain X c) = F (fourCycleClass X c) :=
    congrArg (fun f : Module.Dual ℚ (fourCycles X) => f c) hφ
  have hclosed : φ ∈ closedFourCochains X := by
    apply LinearMap.ext
    intro b
    change φ (cycleAsFourChain X (boundaryToFourCycles X b)) = 0
    have hclass : fourCycleClass X (boundaryToFourCycles X b) = 0 :=
      (Submodule.Quotient.mk_eq_zero (fourBoundaries X)).mpr ⟨b, rfl⟩
    rw [ev, hclass, map_zero]
  refine ⟨(fourCoboundaries X).mkQ ⟨φ, hclosed⟩, ?_⟩
  apply LinearMap.ext
  intro u
  obtain ⟨c, rfl⟩ := (fourBoundaries X).mkQ_surjective u
  exact ev c

/-- Universal coefficients in degree four for the supported chain complex.
The field coefficients remove the extension term, with no dimension hypothesis on X. -/
noncomputable def kroneckerFourEquiv (X : Set E) :
    FourCohomology X ≃ₗ[ℚ] Module.Dual ℚ (FourHomology X) :=
  LinearEquiv.ofBijective (kroneckerFour X) ⟨kroneckerFour_injective X, kroneckerFour_surjective X⟩

theorem kroneckerFourEquiv_classes (X : Set E) (φ : closedFourCochains X) (c : fourCycles X) :
    kroneckerFourEquiv X ((fourCoboundaries X).mkQ φ) (fourCycleClass X c) =
      φ.val (cycleAsFourChain X c) := rfl

end OMA.HodgeFourCycles

namespace OMA.HodgeFourCycles
open OMA.S_wp_hodge_conjecture

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {X : Set E} {Y : Set F}

private def moveSimplex {k : ℕ} (f : C(X,Y)) (s : Simplex k E) (hs : ∀ t, s t ∈ X) :
    Simplex k F :=
  ⟨fun t => (f ⟨s t, hs t⟩).val, continuous_subtype_val.comp
    (f.continuous.comp (s.continuous.subtype_mk _))⟩

/-- Extend the pushforward of supported simplices linearly, assigning zero
to ambient simplices that leave the domain. All functorial formulas below
are on supported chains. -/
noncomputable def moveChain (f : C(X,Y)) (k : ℕ) : Chain k E →ₗ[ℚ] Chain k F := by
  classical
  exact Finsupp.linearCombination ℚ (fun s =>
    if hs : ∀ t, s t ∈ X then Finsupp.single (moveSimplex f s hs) 1 else 0)

private theorem moveChain_single {k : ℕ} (f : C(X,Y)) (s : Simplex k E)
    (hs : ∀ t, s t ∈ X) (q : ℚ) :
    moveChain f k (Finsupp.single s q) = Finsupp.single (moveSimplex f s hs) q := by
  classical
  simp [moveChain, hs, Finsupp.smul_single]

theorem chainIn_moveChain {k : ℕ} (f : C(X,Y)) (c : Chain k E) (hc : ChainIn X c) :
    ChainIn Y (moveChain f k c) := by
  classical
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  change moveChain f k c ∈ chainsIn Y k
  rw [← he, map_sum]
  apply (chainsIn Y k).sum_mem
  intro s hs
  have hsX := hc s (Finsupp.mem_support_iff.mp hs)
  rw [moveChain_single f s hsX]
  intro u hu t
  by_cases h : moveSimplex f s hsX = u
  · subst u
    exact (f ⟨s t, hsX t⟩).property
  · simp [h] at hu

theorem moveChain_boundary {k : ℕ} (f : C(X,Y)) (c : Chain (k+1) E) (hc : ChainIn X c) :
    moveChain f k (boundary k c) = boundary k (moveChain f (k+1) c) := by
  classical
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  rw [← he]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hX := hc s (Finsupp.mem_support_iff.mp hs)
  rw [moveChain_single f s hX, boundary_single, boundary_single, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact moveChain_single f (simplexFace s i) (fun t => hX _) _

noncomputable def moveFourCycles (f : C(X,Y)) : fourCycles X →ₗ[ℚ] fourCycles Y :=
  ((moveChain f 4).comp (fourCycles X).subtype).codRestrict _ fun c => by
    refine ⟨chainIn_moveChain f c.val c.property.1, ?_⟩
    change boundary 3 (moveChain f 4 c.val) = 0
    rw [← moveChain_boundary f c.val c.property.1,
      (show boundary 3 c.val = 0 from c.property.2), map_zero]

noncomputable def moveFourHomology (f : C(X,Y)) : FourHomology X →ₗ[ℚ] FourHomology Y :=
  (fourBoundaries X).mapQ (fourBoundaries Y) (moveFourCycles f) (by
    intro a ha
    obtain ⟨b,hb,e⟩ := (mem_fourBoundaries a).mp ha
    apply (mem_fourBoundaries _).mpr
    exact ⟨moveChain f 5 b, chainIn_moveChain f b hb,
      (moveChain_boundary f b hb).symm.trans (congrArg (moveChain f 4) e)⟩)

private theorem moveChain_inverse {k : ℕ} (e : X ≃ₜ Y) (c : Chain k E) (hc : ChainIn X c) :
    moveChain (⟨e.symm, e.symm.continuous⟩ : C(Y,X)) k
      (moveChain (⟨e, e.continuous⟩ : C(X,Y)) k c) = c := by
  classical
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  rw [← he, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hX := hc s (Finsupp.mem_support_iff.mp hs)
  rw [moveChain_single _ s hX]
  rw [moveChain_single _ _ (fun t => (e ⟨s t, hX t⟩).property)]
  apply congrArg (fun x => Finsupp.single x _)
  ext t
  exact congrArg Subtype.val (e.symm_apply_apply ⟨s t, hX t⟩)

private theorem moveFourHomology_inverse (e : X ≃ₜ Y) (u : FourHomology X) :
    moveFourHomology (⟨e.symm, e.symm.continuous⟩ : C(Y,X))
      (moveFourHomology (⟨e, e.continuous⟩ : C(X,Y)) u) = u := by
  obtain ⟨c, rfl⟩ := (fourBoundaries X).mkQ_surjective u
  apply congrArg (fourCycleClass X)
  exact Subtype.ext (moveChain_inverse e c.val c.property.1)

/-- Homeomorphisms of the carrier subtypes induce isomorphisms of the
supported rational homology in the exact chain convention of the statement. -/
noncomputable def fourHomologyOfHomeomorph (e : X ≃ₜ Y) : FourHomology X ≃ₗ[ℚ] FourHomology Y :=
  { moveFourHomology (⟨e, e.continuous⟩ : C(X,Y)) with
    invFun := moveFourHomology (⟨e.symm, e.symm.continuous⟩ : C(Y,X))
    left_inv := moveFourHomology_inverse e
    right_inv := moveFourHomology_inverse e.symm }

end OMA.HodgeFourCycles

namespace OMA.P2Product

open MvPolynomial

abbrev Poly := MvPolynomial Bool ℚ

noncomputable def exponent (i j : ℕ) : Bool →₀ ℕ := Finsupp.single false i + Finsupp.single true j

@[simp] theorem exponent_false (i j : ℕ) : exponent i j false = i := by simp [exponent]
@[simp] theorem exponent_true (i j : ℕ) : exponent i j true = j := by simp [exponent]

@[simp] theorem exponent_eq {i j k l : ℕ} :
    exponent i j = exponent k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    exact ⟨by simpa using DFunLike.congr_fun h false, by simpa using DFunLike.congr_fun h true⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem exponent_add (i j k l : ℕ) : exponent i j + exponent k l = exponent (i+k) (j+l) := by
  ext t
  cases t <;> simp

/-- The ideal generated by a³ and b³, in the monomial notation of MvPolynomial. -/
noncomputable def cutoff : Ideal Poly :=
  Ideal.span ((fun e : Bool →₀ ℕ => monomial e (1 : ℚ)) '' {exponent 3 0, exponent 0 3})

abbrev RingModel := Poly ⧸ cutoff

noncomputable def term (i j : ℕ) : ℚ →ₗ[ℚ] RingModel :=
  (Ideal.Quotient.mkₐ ℚ cutoff).toLinearMap.comp (monomial (exponent i j))

theorem term_mul_term (i j k l : ℕ) (q r : ℚ) :
    term i j q * term k l r = term (i+k) (j+l) (q*r) := by
  change Ideal.Quotient.mk cutoff _ * Ideal.Quotient.mk cutoff _ = Ideal.Quotient.mk cutoff _
  rw [← map_mul, monomial_mul, exponent_add]

theorem term_vanish {i j : ℕ} (h : 3 ≤ i ∨ 3 ≤ j) (q : ℚ) : term i j q = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply mem_ideal_span_monomial_image.mpr
  intro e he
  have heq : e = exponent i j := by
    by_contra hne
    apply (mem_support_iff.mp he)
    simp [coeff_monomial, hne, Ne.symm hne]
  subst e
  rcases h with h | h
  · refine ⟨exponent 3 0, by simp, ?_⟩
    intro t
    cases t <;> simp [h]
  · refine ⟨exponent 0 3, by simp, ?_⟩
    intro t
    cases t <;> simp [h]

/-- Coefficients in the 3 by 3 square of surviving bidegrees vanish on the ideal. -/
theorem low_coeff_zero {p : Poly} (hp : p ∈ cutoff) (i j : ℕ) (hi : i < 3) (hj : j < 3) :
    coeff (exponent i j) p = 0 := by
  by_contra hn
  obtain ⟨e, he, hle⟩ := mem_ideal_span_monomial_image.mp hp (exponent i j) (mem_support_iff.mpr hn)
  rcases he with he | he
  · have he' : e = exponent 3 0 := he
    subst e
    have h := hle false
    simp at h
    omega
  · have he' : e = exponent 0 3 := he
    subst e
    have h := hle true
    simp at h
    omega

/-- Coordinates ordered as a², ab, b². -/
noncomputable def four : (Fin 3 → ℚ) →ₗ[ℚ] RingModel :=
  (term 2 0).comp (LinearMap.proj 0) + (term 1 1).comp (LinearMap.proj 1) +
    (term 0 2).comp (LinearMap.proj 2)

theorem four_apply (x : Fin 3 → ℚ) :
    four x = term 2 0 (x 0) + term 1 1 (x 1) + term 0 2 (x 2) := rfl

theorem four_injective : Function.Injective four := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  let p : Poly := monomial (exponent 2 0) (x 0) + monomial (exponent 1 1) (x 1) +
    monomial (exponent 0 2) (x 2)
  have hp : p ∈ cutoff := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    dsimp [p]
    rw [map_add, map_add]
    exact hx
  funext i
  fin_cases i
  · simpa [p, coeff_monomial] using low_coeff_zero hp 2 0 (by decide) (by decide)
  · simpa [p, coeff_monomial] using low_coeff_zero hp 1 1 (by decide) (by decide)
  · simpa [p, coeff_monomial] using low_coeff_zero hp 0 2 (by decide) (by decide)

theorem finrank_four : Module.finrank ℚ (LinearMap.range four) = 3 := by
  rw [LinearMap.finrank_range_of_inj four_injective]
  simp

/-- The image of homogeneous polynomials of polynomial degree d is the span
of the images of the monomials a^i b^j with i+j=d. Cohomological degree is 2d. -/
noncomputable def gradedPiece (d : ℕ) : Submodule ℚ RingModel :=
  Submodule.span ℚ {z | ∃ i j : ℕ, i + j = d ∧ z = term i j 1}

theorem term_mem_gradedPiece (i j : ℕ) (q : ℚ) : term i j q ∈ gradedPiece (i+j) := by
  have h : term i j 1 ∈ gradedPiece (i+j) := Submodule.subset_span ⟨i, j, rfl, rfl⟩
  have hq := (gradedPiece (i+j)).smul_mem q h
  rw [← map_smul] at hq
  simpa only [smul_eq_mul, mul_one] using hq

theorem gradedPiece_two : gradedPiece 2 = LinearMap.range four := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨i, j, hij, rfl⟩
    have h : (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 0 ∧ j = 2) := by omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨![1,0,0], by simp [four_apply]⟩
    · exact ⟨![0,1,0], by simp [four_apply]⟩
    · exact ⟨![0,0,1], by simp [four_apply]⟩
  · rintro z ⟨x, rfl⟩
    exact (gradedPiece 2).add_mem ((gradedPiece 2).add_mem (term_mem_gradedPiece 2 0 (x 0))
      (term_mem_gradedPiece 1 1 (x 1))) (term_mem_gradedPiece 0 2 (x 2))

theorem finrank_middle : Module.finrank ℚ (gradedPiece 2) = 3 := by
  rw [gradedPiece_two]
  exact finrank_four

/-- Coordinates ordered as a²b, ab². -/
noncomputable def six (y : Fin 2 → ℚ) : RingModel := term 2 1 (y 0) + term 1 2 (y 1)

theorem six_eq_zero_iff (y : Fin 2 → ℚ) : six y = 0 ↔ y = 0 := by
  constructor
  · intro hy
    let p : Poly := monomial (exponent 2 1) (y 0) + monomial (exponent 1 2) (y 1)
    have hp : p ∈ cutoff := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      dsimp [p]
      rw [map_add]
      exact hy
    funext i
    fin_cases i
    · simpa [p, coeff_monomial] using low_coeff_zero hp 2 1 (by decide) (by decide)
    · simpa [p, coeff_monomial] using low_coeff_zero hp 1 2 (by decide) (by decide)
  · rintro rfl
    simp [six]

theorem top_term_injective : Function.Injective (term 2 2) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro q hq
  have hp : monomial (exponent 2 2) q ∈ cutoff := Ideal.Quotient.eq_zero_iff_mem.mp hq
  simpa [coeff_monomial] using low_coeff_zero hp 2 2 (by decide) (by decide)

def lefschetz : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x := ![x 0 + x 1, x 1 + x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> abel
  map_smul' q x := by ext i; fin_cases i <;> simp [mul_add, smul_eq_mul]

theorem hyperplane_mul_four (x : Fin 3 → ℚ) :
    (term 1 0 1 + term 0 1 1) * four x = six (lefschetz x) := by
  change _ = term 2 1 (x 0 + x 1) + term 1 2 (x 1 + x 2)
  simp (disch := decide) only [four_apply, add_mul, mul_add, term_mul_term, term_vanish,
    one_mul, map_add, zero_add, add_zero]
  <;> abel

theorem lefschetz_surjective : Function.Surjective lefschetz := by
  intro y
  refine ⟨![y 0, 0, y 1], ?_⟩
  funext i
  fin_cases i <;> simp [lefschetz]

theorem finrank_primitive : Module.finrank ℚ (LinearMap.ker lefschetz) = 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker lefschetz
  rw [LinearMap.range_eq_top.mpr lefschetz_surjective] at h
  have h' : 2 + Module.finrank ℚ (LinearMap.ker lefschetz) = 3 := by simpa using h
  omega

def generator : Fin 3 → ℚ := ![1, -1, 1]

theorem primitive_eq_span : LinearMap.ker lefschetz = Submodule.span ℚ {generator} := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h0 : x 0 + x 1 = 0 := congrFun h 0
    have h1 : x 1 + x 2 = 0 := congrFun h 1
    refine ⟨x 0, ?_⟩
    funext i
    fin_cases i <;> simp [generator, smul_eq_mul] <;> linarith
  · rintro ⟨r, rfl⟩
    rw [map_smul]
    have h : lefschetz generator = 0 := by
      funext i
      fin_cases i
      · change (1 : ℚ) + (-1) = 0
        norm_num
      · change (-1 : ℚ) + 1 = 0
        norm_num
    rw [h, smul_zero]

theorem hyperplane_annihilates_iff (x : Fin 3 → ℚ) :
    (term 1 0 1 + term 0 1 1) * four x = 0 ↔ x ∈ Submodule.span ℚ {generator} := by
  rw [hyperplane_mul_four, six_eq_zero_iff, ← primitive_eq_span, LinearMap.mem_ker]

theorem generator_is_surface_combination :
    four generator = term 2 0 1 - term 1 1 1 + term 0 2 1 := by
  simp [four_apply, generator, sub_eq_add_neg]

def intersection (x y : Fin 3 → ℚ) : ℚ := x 0 * y 2 + x 1 * y 1 + x 2 * y 0

theorem four_mul_four (x y : Fin 3 → ℚ) :
    four x * four y = term 2 2 (intersection x y) := by
  simp (disch := decide) only [four_apply, intersection, add_mul, mul_add, term_mul_term,
    term_vanish, map_add, zero_add, add_zero]
  <;> abel

theorem generator_intersections :
    intersection generator generator = 3 ∧
    intersection generator ![1, 0, 0] = 1 ∧
    intersection generator ![0, 1, 0] = -1 ∧
    intersection generator ![0, 0, 1] = 1 := by
  change (1 : ℚ)*1+(-1)*(-1)+1*1 = 3 ∧
    (1 : ℚ)*0+(-1)*0+1*1 = 1 ∧ (1 : ℚ)*0+(-1)*1+1*0 = -1 ∧
    (1 : ℚ)*1+(-1)*0+1*0 = 1
  norm_num

end OMA.P2Product

namespace OMA.HodgeFourCycles

open scoped BigOperators

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Comparison with the three middle-dimensional classes of a Segre fourfold.
The hypotheses concern spanning in the domain, independence in the codomain,
and the three values of cap product. -/
theorem segre_mem_cap_kernel_iff (cap : V →ₗ[ℚ] W) (u v w : V) (p q : W)
    (hspan : Submodule.span ℚ (Set.range ![u, v, w]) = ⊤)
    (hind : LinearIndependent ℚ ![p, q])
    (hu : cap u = p) (hv : cap v = p + q) (hw : cap w = q) (c : V) :
    c ∈ cap.ker ↔ ∃ t : ℚ, c = t • (u - v + w) := by
  constructor
  · intro hc
    have hmem : c ∈ Submodule.span ℚ (Set.range ![u, v, w]) := by
      rw [hspan]
      trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
    have he : a 0 • u + a 1 • v + a 2 • w = c := by
      simpa [Fin.sum_univ_succ, add_assoc] using ha
    have hzero : (a 0 + a 1) • p + (a 1 + a 2) • q = 0 := by
      calc
        _ = cap (a 0 • u + a 1 • v + a 2 • w) := by
          simp [hu, hv, hw, add_smul, smul_add, add_assoc]
        _ = 0 := by rw [he]; exact hc
    have hz := Fintype.linearIndependent_iff.mp hind ![a 0 + a 1, a 1 + a 2]
      (by simpa [Fin.sum_univ_succ] using hzero)
    have h01 : a 0 + a 1 = 0 := hz 0
    have h12 : a 1 + a 2 = 0 := hz 1
    have ha1 : a 1 = -(a 0) := by linarith
    have ha2 : a 2 = a 0 := by linarith
    refine ⟨a 0, ?_⟩
    rw [← he, ha1, ha2, smul_add, smul_sub, neg_smul, sub_eq_add_neg]
  · rintro ⟨t, rfl⟩
    change cap (t • (u - v + w)) = 0
    rw [map_smul, map_add, map_sub, hu, hv, hw]
    have h : p - (p + q) + q = 0 := by abel
    rw [h, smul_zero]

theorem segre_cap_kernel_eq_span (cap : V →ₗ[ℚ] W) (u v w : V) (p q : W)
    (hspan : Submodule.span ℚ (Set.range ![u, v, w]) = ⊤)
    (hind : LinearIndependent ℚ ![p, q])
    (hu : cap u = p) (hv : cap v = p + q) (hw : cap w = q) :
    cap.ker = Submodule.span ℚ {u - v + w} := by
  ext c
  rw [segre_mem_cap_kernel_iff cap u v w p q hspan hind hu hv hw c,
    Submodule.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

/-- A nonzero pairing on the proposed generator proves that the kernel has dimension one. -/
theorem segre_cap_kernel_finrank_one (cap : V →ₗ[ℚ] W) (u v w : V) (p q : W)
    (hspan : Submodule.span ℚ (Set.range ![u, v, w]) = ⊤)
    (hind : LinearIndependent ℚ ![p, q])
    (hu : cap u = p) (hv : cap v = p + q) (hw : cap w = q)
    (f : V →ₗ[ℚ] ℚ) (htest : f u - f v + f w ≠ 0) :
    Module.finrank ℚ cap.ker = 1 := by
  rw [segre_cap_kernel_eq_span cap u v w p q hspan hind hu hv hw]
  apply finrank_span_singleton
  intro hzero
  apply htest
  simpa using congrArg f hzero

end OMA.HodgeFourCycles

open OMA.S_wp_hodge_conjecture
open OMA.HodgeFourCycles
open scoped BigOperators

namespace OMA.SegreGeometry

def entry (i j : Fin 3) : Fin 9 := ⟨3 * i.val + j.val, by omega⟩

private theorem entry_cover : ∀ t : Fin 9, ∃ i j : Fin 3, entry i j = t := by decide

def MinorsVanish (z : Fin 9 → ℂ) : Prop :=
  ∀ i j r s, z (entry i j) * z (entry r s) = z (entry i s) * z (entry r j)

/-- The quadratic Segre equations characterize outer products in homogeneous coordinates. -/
theorem minors_iff_outer_product (z : Fin 9 → ℂ) (hz : z ≠ 0) :
    MinorsVanish z ↔ ∃ u v : Fin 3 → ℂ, ∀ i j, z (entry i j) = u i * v j := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ : ∃ t, z t ≠ 0 := by
      by_contra! hall
      exact hz (funext hall)
    obtain ⟨r, s, rfl⟩ := entry_cover t
    refine ⟨fun i => z (entry i s), fun j => z (entry r j) / z (entry r s), ?_⟩
    intro i j
    rw [← mul_div_assoc, eq_div_iff ht]
    exact h i j r s
  · rintro ⟨u, v, huv⟩ i j r s
    simp only [huv]
    ring

def segreCarrier (A : Finset (Fin 9)) : Set (HSpace 8) :=
  {x | ∃ z : Fin 9 → ℂ, z ≠ 0 ∧ projPt z = x ∧ MinorsVanish z ∧ ∀ t ∉ A, z t = 0}

def segreFourfold : Set (HSpace 8) := segreCarrier Finset.univ

theorem segreCarrier_subset (A : Finset (Fin 9)) : segreCarrier A ⊆ segreFourfold := by
  rintro _ ⟨z, hz, rfl, h, _⟩
  exact ⟨z, hz, rfl, h, by simp⟩

private noncomputable def minor (i j r s : Fin 3) : MvPolynomial (Fin 9) ℂ :=
  MvPolynomial.X (entry i j) * MvPolynomial.X (entry r s) -
  MvPolynomial.X (entry i s) * MvPolynomial.X (entry r j)

theorem segreCarrier_projAlg (A : Finset (Fin 9)) : ProjAlg 8 (segreCarrier A) := by
  let E : Set (MvPolynomial (Fin 9) ℂ) :=
    {f | (∃ i j r s, f = minor i j r s) ∨ (∃ t ∉ A, f = MvPolynomial.X t)}
  refine ⟨E, ?_, ?_⟩
  · rintro f (⟨i,j,r,s,rfl⟩ | ⟨t,_,rfl⟩)
    · refine ⟨1+1, ?_⟩
      exact ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).sub
        ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))
    · exact ⟨1, MvPolynomial.isHomogeneous_X _ _⟩
  · intro x
    constructor
    · rintro ⟨z,hz,e,hm,hA⟩
      refine ⟨z,hz,e,?_⟩
      rintro f (⟨i,j,r,s,rfl⟩ | ⟨t,ht,rfl⟩)
      · simp [minor, hm i j r s]
      · simpa using hA t ht
    · rintro ⟨z,hz,e,h⟩
      refine ⟨z,hz,e,?_,?_⟩
      · intro i j r s
        simpa [minor, sub_eq_zero] using h (minor i j r s) (Or.inl ⟨i,j,r,s,rfl⟩)
      · intro t ht
        simpa using h (MvPolynomial.X t) (Or.inr ⟨t,ht,rfl⟩)

private theorem coordinates_of_membership {A : Finset (Fin 9)} {z : Fin 9 → ℂ}
    (h : projPt z ∈ segreCarrier A) : MinorsVanish z ∧ ∀ t ∉ A, z t = 0 := by
  obtain ⟨w, hw, e, hm, hA⟩ := h
  obtain ⟨c, rfl⟩ := scalar_multiple_of_projPt_eq hw e.symm
  constructor
  · intro i j r s
    change (c * _) * (c * _) = (c * _) * (c * _)
    linear_combination c ^ 2 * hm i j r s
  · intro t ht
    simp [Pi.smul_apply, hA t ht]

def rowFiber := segreCarrier {6,7,8}
def middleQuadric := segreCarrier {0,1,3,4}
def columnFiber := segreCarrier {2,5,8}
def surfaceUnion := (rowFiber ∪ middleQuadric) ∪ columnFiber

/-- On an outer product the vanishing coordinates outside a rectangle select exactly
the indicated linear subspaces of the two projective factors. -/
theorem rectangle_iff_factors {z : Fin 9 → ℂ} {u v : Fin 3 → ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hz : ∀ i j, z (entry i j) = u i * v j)
    (A : Finset (Fin 9)) (I J : Finset (Fin 3))
    (hrect : ∀ i j, entry i j ∈ A ↔ i ∈ I ∧ j ∈ J) :
    (∀ t ∉ A, z t = 0) ↔ (∀ i ∉ I, u i = 0) ∧ (∀ j ∉ J, v j = 0) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, u i ≠ 0 := by by_contra! h; exact hu (funext h)
  obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := by by_contra! h; exact hv (funext h)
  constructor
  · intro hA
    constructor
    · intro i hi
      exact (mul_eq_zero.mp ((hz i j₀).symm.trans
        (hA _ (fun h => hi ((hrect _ _).mp h).1)))).resolve_right hj₀
    · intro j hj
      exact (mul_eq_zero.mp ((hz i₀ j).symm.trans
        (hA _ (fun h => hj ((hrect _ _).mp h).2)))).resolve_left hi₀
  · rintro ⟨hI,hJ⟩ t ht
    obtain ⟨i,j,rfl⟩ := entry_cover t
    rw [hz]
    by_cases hi : i ∈ I
    · rw [hJ j (fun hj => ht ((hrect _ _).mpr ⟨hi,hj⟩)), mul_zero]
    · rw [hI i hi, zero_mul]

theorem surface_rectangles :
    (∀ i j, entry i j ∈ ({6,7,8} : Finset (Fin 9)) ↔
      i ∈ ({2} : Finset (Fin 3)) ∧ j ∈ (Finset.univ : Finset (Fin 3))) ∧
    (∀ i j, entry i j ∈ ({0,1,3,4} : Finset (Fin 9)) ↔
      i ∈ ({0,1} : Finset (Fin 3)) ∧ j ∈ ({0,1} : Finset (Fin 3))) ∧
    (∀ i j, entry i j ∈ ({2,5,8} : Finset (Fin 9)) ↔
      i ∈ (Finset.univ : Finset (Fin 3)) ∧ j ∈ ({2} : Finset (Fin 3))) := by decide

theorem surfaceUnion_subset : surfaceUnion ⊆ segreFourfold :=
  Set.union_subset (Set.union_subset (segreCarrier_subset _) (segreCarrier_subset _))
    (segreCarrier_subset _)

private def forms : Fin 3 → Fin 9 → ℂ :=
  ![![1,0,1,0,0,0,1,0,0], ![0,1,0,1,0,1,0,1,0], ![0,0,0,0,1,0,0,0,1]]

/-- One explicit center works for both fibers and the entire middle quadric. -/
theorem surfaceUnion_smallSupport : SmallSupport 8 2 surfaceUnion := by
  refine ⟨projAlg_union (projAlg_union (segreCarrier_projAlg _) (segreCarrier_projAlg _))
    (segreCarrier_projAlg _), forms, ?_⟩
  intro z hz h
  by_contra! hall
  have e0 := hall (0 : Fin 3)
  have e1 := hall (1 : Fin 3)
  have e2 := hall (2 : Fin 3)
  simp [forms, Fin.sum_univ_succ] at e0 e1 e2
  apply hz
  clear hz
  rcases h with ((h | h) | h)
  · obtain ⟨_, hA⟩ := coordinates_of_membership h
    change ∀ t ∉ ({6,7,8} : Finset (Fin 9)), z t = 0 at hA
    have h0 := hA 0 (by decide)
    have h1 := hA 1 (by decide)
    have h2 := hA 2 (by decide)
    have h3 := hA 3 (by decide)
    have h4 := hA 4 (by decide)
    have h5 := hA 5 (by decide)
    simp only [h0, h1, h2, h3, h4, h5, add_zero, zero_add] at e0 e1 e2
    funext t
    fin_cases t <;> assumption
  · obtain ⟨hm,hA⟩ := coordinates_of_membership h
    change ∀ t ∉ ({0,1,3,4} : Finset (Fin 9)), z t = 0 at hA
    have h2 := hA 2 (by decide)
    have h5 := hA 5 (by decide)
    have h6 := hA 6 (by decide)
    have h7 := hA 7 (by decide)
    have h8 := hA 8 (by decide)
    have m := hm 0 0 1 1
    change z 0 * z 4 = z 1 * z 3 at m
    simp only [h2, h5, h6, h7, h8, add_zero, zero_add] at e0 e1 e2
    simp only [e0, zero_mul, zero_eq_mul] at m
    have h1 : z 1 = 0 := by rcases m with h1 | h3 <;> simp_all
    have h3 : z 3 = 0 := by simpa [h1] using e1
    funext t
    fin_cases t <;> assumption
  · obtain ⟨_,hA⟩ := coordinates_of_membership h
    change ∀ t ∉ ({2,5,8} : Finset (Fin 9)), z t = 0 at hA
    have h0 := hA 0 (by decide)
    have h1 := hA 1 (by decide)
    have h3 := hA 3 (by decide)
    have h4 := hA 4 (by decide)
    have h6 := hA 6 (by decide)
    have h7 := hA 7 (by decide)
    simp only [h0, h1, h3, h4, h6, h7, add_zero, zero_add] at e0 e1 e2
    funext t
    fin_cases t <;> assumption

end OMA.SegreGeometry

namespace OMA.SegreGeometry

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

/-- The projector-coordinate realization of the complex projective plane. -/
def projectorPlane : Set (HSpace 2) :=
  {x | ∃ u : Fin 3 → ℂ, u ≠ 0 ∧ projPt u = x}

private def row (t : Fin 9) : Fin 3 := ⟨t.val / 3, by omega⟩
private def col (t : Fin 9) : Fin 3 := ⟨t.val % 3, Nat.mod_lt _ (by decide)⟩
private theorem row_entry : ∀ i j : Fin 3, row (entry i j) = i := by decide
private theorem col_entry : ∀ i j : Fin 3, col (entry i j) = j := by decide
private theorem entry_row_col : ∀ t : Fin 9, entry (row t) (col t) = t := by decide

private def entryEquiv : Fin 3 × Fin 3 ≃ Fin 9 where
  toFun ij := entry ij.1 ij.2
  invFun t := (row t, col t)
  left_inv := by decide
  right_inv := entry_row_col

private theorem sum_entries (f : Fin 9 → ℂ) :
    (∑ t, f t) = ∑ i : Fin 3, ∑ j : Fin 3, f (entry i j) := by
  rw [← Fintype.sum_prod_type']
  exact (entryEquiv.sum_comp f).symm

/-- The nine homogeneous coordinates of a decomposable tensor, in row-major order. -/
noncomputable def segreVector (u v : Fin 3 → ℂ) (t : Fin 9) : ℂ := u (row t) * v (col t)

theorem segreVector_entry (u v : Fin 3 → ℂ) (i j : Fin 3) :
    segreVector u v (entry i j) = u i * v j := by
  simp only [segreVector, row_entry, col_entry]

theorem segreVector_ne_zero {u v : Fin 3 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    segreVector u v ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra! h; exact hu (funext h)
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by by_contra! h; exact hv (funext h)
  intro he
  exact mul_ne_zero hi hj (by simpa [segreVector_entry] using congrFun he (entry i j))

private theorem segreVector_denominator (u v : Fin 3 → ℂ) :
    (∑ t, segreVector u v t * star (segreVector u v t)) =
      (∑ i, u i * star (u i)) * (∑ j, v j * star (v j)) := by
  rw [sum_entries, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [segreVector_entry, star_mul]
  ac_rfl

/-- Kronecker product of the two three-by-three matrices, indexed as in segreFourfold. -/
noncomputable def projectorTensor (x y : HSpace 2) : HSpace 8 :=
  fun ij => x (row ij.1, row ij.2) * y (col ij.1, col ij.2)

theorem projPt_segreVector (u v : Fin 3 → ℂ) :
    projPt (segreVector u v) = projectorTensor (projPt u) (projPt v) := by
  funext ij
  change segreVector u v ij.1 * star (segreVector u v ij.2) /
      (∑ t, segreVector u v t * star (segreVector u v t)) =
    (u (row ij.1) * star (u (row ij.2)) / (∑ i, u i * star (u i))) *
    (v (col ij.1) * star (v (col ij.2)) / (∑ j, v j * star (v j)))
  rw [segreVector_denominator, div_mul_div_comm]
  congr 1
  simp only [segreVector, star_mul]
  ac_rfl

theorem tensor_mem_segreFourfold {x y : HSpace 2} (hx : x ∈ projectorPlane)
    (hy : y ∈ projectorPlane) : projectorTensor x y ∈ segreFourfold := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  have hz := segreVector_ne_zero hu hv
  exact ⟨segreVector u v, hz, projPt_segreVector u v,
    (minors_iff_outer_product _ hz).mpr ⟨u, v, segreVector_entry u v⟩, by simp⟩

theorem segreFourfold_tensor_factors {x : HSpace 8} (hx : x ∈ segreFourfold) :
    ∃ a ∈ projectorPlane, ∃ b ∈ projectorPlane, projectorTensor a b = x := by
  obtain ⟨z, hz, rfl, hm, _⟩ := hx
  obtain ⟨u, v, h⟩ := (minors_iff_outer_product z hz).mp hm
  have he : z = segreVector u v := by
    funext t
    rw [← entry_row_col t, h, segreVector_entry]
  have hu : u ≠ 0 := by
    intro h0
    apply hz
    rw [he, h0]
    funext t
    simp [segreVector]
  have hv : v ≠ 0 := by
    intro h0
    apply hz
    rw [he, h0]
    funext t
    simp [segreVector]
  exact ⟨projPt u, ⟨u, hu, rfl⟩, projPt v, ⟨v, hv, rfl⟩,
    he.symm ▸ (projPt_segreVector u v).symm⟩

theorem projectorPlane_trace_one {x : HSpace 2} (hx : x ∈ projectorPlane) :
    (∑ i, x (i, i)) = 1 := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra! h; exact hu (funext h)
  have hpos : 0 < ∑ j, Complex.normSq (u j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (u j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  have hden : (∑ j, u j * star (u j)) ≠ 0 := by
    simpa only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum,
      ne_eq, Complex.ofReal_eq_zero] using hpos.ne'
  unfold projPt
  rw [← Finset.sum_div, div_self hden]

noncomputable def partialTraceLeft (x : HSpace 8) : HSpace 2 :=
  fun ij => ∑ j : Fin 3, x (entry ij.1 j, entry ij.2 j)

noncomputable def partialTraceRight (x : HSpace 8) : HSpace 2 :=
  fun ij => ∑ i : Fin 3, x (entry i ij.1, entry i ij.2)

theorem partialTraceLeft_tensor (x : HSpace 2) {y : HSpace 2} (hy : y ∈ projectorPlane) :
    partialTraceLeft (projectorTensor x y) = x := by
  funext ij
  simp only [partialTraceLeft, projectorTensor, row_entry, col_entry,
    ← Finset.mul_sum, projectorPlane_trace_one hy, mul_one]

theorem partialTraceRight_tensor {x : HSpace 2} (hx : x ∈ projectorPlane) (y : HSpace 2) :
    partialTraceRight (projectorTensor x y) = y := by
  funext ij
  simp only [partialTraceRight, projectorTensor, row_entry, col_entry,
    ← Finset.sum_mul, projectorPlane_trace_one hx, one_mul]

theorem segre_partialTraces {x : HSpace 8} (hx : x ∈ segreFourfold) :
    partialTraceLeft x ∈ projectorPlane ∧ partialTraceRight x ∈ projectorPlane ∧
      projectorTensor (partialTraceLeft x) (partialTraceRight x) = x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := segreFourfold_tensor_factors hx
  rw [partialTraceLeft_tensor a hb, partialTraceRight_tensor ha b]
  exact ⟨ha, hb, rfl⟩

theorem continuous_projectorTensor :
    Continuous (fun xy : HSpace 2 × HSpace 2 => projectorTensor xy.1 xy.2) := by
  unfold projectorTensor
  fun_prop

theorem continuous_partialTraceLeft : Continuous partialTraceLeft := by
  unfold partialTraceLeft
  fun_prop

theorem continuous_partialTraceRight : Continuous partialTraceRight := by
  unfold partialTraceRight
  fun_prop

/-- The product of the two planes in projector coordinates is the actual Segre carrier. -/
noncomputable def segreHomeomorph : (↥projectorPlane × ↥projectorPlane) ≃ₜ ↥segreFourfold where
  toFun xy := ⟨projectorTensor xy.1.val xy.2.val, tensor_mem_segreFourfold xy.1.property xy.2.property⟩
  invFun x := (⟨partialTraceLeft x.val, (segre_partialTraces x.property).1⟩,
    ⟨partialTraceRight x.val, (segre_partialTraces x.property).2.1⟩)
  left_inv := by
    rintro ⟨x, y⟩
    exact Prod.ext (Subtype.ext (partialTraceLeft_tensor x.val y.property))
      (Subtype.ext (partialTraceRight_tensor x.property y.val))
  right_inv x := Subtype.ext (segre_partialTraces x.property).2.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_projectorTensor.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    apply Continuous.prodMk
    · exact (continuous_partialTraceLeft.comp continuous_subtype_val).subtype_mk _
    · exact (continuous_partialTraceRight.comp continuous_subtype_val).subtype_mk _

theorem segreHomeomorph_apply (xy : ↥projectorPlane × ↥projectorPlane) :
    (segreHomeomorph xy).val = projectorTensor xy.1.val xy.2.val := rfl

/-- The projective coordinate subspace spanned by the specified homogeneous coordinates. -/
def planeCoordinates (I : Finset (Fin 3)) : Set (HSpace 2) :=
  {x | ∃ u : Fin 3 → ℂ, u ≠ 0 ∧ projPt u = x ∧ ∀ i ∉ I, u i = 0}

theorem tensor_mem_rectangle_iff {x y : HSpace 2} (hx : x ∈ projectorPlane)
    (hy : y ∈ projectorPlane) (A : Finset (Fin 9)) (I J : Finset (Fin 3))
    (hr : ∀ i j, entry i j ∈ A ↔ i ∈ I ∧ j ∈ J) :
    projectorTensor x y ∈ segreCarrier A ↔ x ∈ planeCoordinates I ∧ y ∈ planeCoordinates J := by
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    obtain ⟨w, hw, hwe, _, hwA⟩ := h
    obtain ⟨r, hrw⟩ := OMA.HodgeFourCycles.scalar_multiple_of_projPt_eq hw
      ((projPt_segreVector u v).trans hwe.symm)
    have hA : ∀ t ∉ A, segreVector u v t = 0 := by
      intro t ht
      rw [hrw]
      simp [Pi.smul_apply, hwA t ht]
    obtain ⟨huI, hvJ⟩ := (rectangle_iff_factors hu hv (segreVector_entry u v) A I J hr).mp hA
    exact ⟨⟨u, hu, rfl, huI⟩, ⟨v, hv, rfl, hvJ⟩⟩
  · rintro ⟨⟨u, hu, rfl, huI⟩, ⟨v, hv, rfl, hvJ⟩⟩
    have hz := segreVector_ne_zero hu hv
    exact ⟨segreVector u v, hz, projPt_segreVector u v,
      (minors_iff_outer_product _ hz).mpr ⟨u, v, segreVector_entry u v⟩,
      (rectangle_iff_factors hu hv (segreVector_entry u v) A I J hr).mpr ⟨huI, hvJ⟩⟩

/-- Under the homeomorphism the three actual carriers are respectively point × plane,
line × line, and plane × point, expressed by their homogeneous coordinate subspaces. -/
theorem segreHomeomorph_surface_carriers (xy : ↥projectorPlane × ↥projectorPlane) :
    ((segreHomeomorph xy).val ∈ rowFiber ↔
      xy.1.val ∈ planeCoordinates {2} ∧ xy.2.val ∈ planeCoordinates Finset.univ) ∧
    ((segreHomeomorph xy).val ∈ middleQuadric ↔
      xy.1.val ∈ planeCoordinates {0, 1} ∧ xy.2.val ∈ planeCoordinates {0, 1}) ∧
    ((segreHomeomorph xy).val ∈ columnFiber ↔
      xy.1.val ∈ planeCoordinates Finset.univ ∧ xy.2.val ∈ planeCoordinates {2}) := by
  exact ⟨tensor_mem_rectangle_iff xy.1.property xy.2.property _ _ _ surface_rectangles.1,
    tensor_mem_rectangle_iff xy.1.property xy.2.property _ _ _ surface_rectangles.2.1,
    tensor_mem_rectangle_iff xy.1.property xy.2.property _ _ _ surface_rectangles.2.2⟩

end OMA.SegreGeometry

namespace OMA.SegreGeometry
open OMA.HodgeFourCycles OMA.S_wp_hodge_conjecture

private def splitProjectors :
    (projectorPlane ×ˢ projectorPlane : Set (HSpace 2 × HSpace 2)) ≃ₜ
      (↥projectorPlane × ↥projectorPlane) where
  toFun x := (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
  invFun x := ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.fst.subtype_mk _).prodMk
    (continuous_subtype_val.snd.subtype_mk _)
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- The actual supported homology of the product of projective planes is
identified with the homology of the Segre locus in the official ambient space. -/
noncomputable def segreFourHomologyEquiv :
    FourHomology (projectorPlane ×ˢ projectorPlane) ≃ₗ[ℚ] FourHomology segreFourfold :=
  fourHomologyOfHomeomorph (splitProjectors.trans segreHomeomorph)

end OMA.SegreGeometry

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

namespace OMA.SegreGeometry

private theorem supportedByUnion {A : Set (HSpace 8)} (hA : A ⊆ surfaceUnion)
    (hX : A ⊆ segreFourfold) (u : FourHomology A) :
    includeFourHomology hX u ∈ LinearMap.range (includeFourHomology surfaceUnion_subset) := by
  obtain ⟨a, rfl⟩ := (fourBoundaries A).mkQ_surjective u
  exact ⟨fourCycleClass surfaceUnion (includeFourCycles hA a), rfl⟩

/-- Any three supported input classes have a common geometric carrier for their
signed rational combination, even before identifying them as fundamental classes. -/
theorem segre_signed_support
    (a : FourHomology rowFiber) (b : FourHomology middleQuadric) (d : FourHomology columnFiber)
    (c : fourCycles segreFourfold) (t : ℚ)
    (ht : fourCycleClass _ c = t •
      (includeFourHomology (segreCarrier_subset _) a - includeFourHomology (segreCarrier_subset _) b +
        includeFourHomology (segreCarrier_subset _) d)) :
    c.val ∈ supportedRepresentatives segreFourfold surfaceUnion := by
  apply (mem_supportedRepresentatives_iff_class_in_range surfaceUnion_subset c).mpr
  rw [ht]
  let U := LinearMap.range (includeFourHomology surfaceUnion_subset)
  exact U.smul_mem t (U.add_mem (U.sub_mem
    (supportedByUnion (fun _ h => Or.inl (Or.inl h)) (segreCarrier_subset _) a)
    (supportedByUnion (fun _ h => Or.inl (Or.inr h)) (segreCarrier_subset _) b))
    (supportedByUnion (fun _ h => Or.inr h) (segreCarrier_subset _) d))

/-- For three geometric input classes and the three indicated cap computations,
every primitive representative has an explicit signed class supported on the fixed
union. The final equality is the bounding-chain requirement of the official problem. -/
theorem primitive_segre_witness
    (φ : Simplex 2 (HSpace 8) → ℚ) (hφ : IsTwoCocycleOn segreFourfold φ)
    (a : FourHomology rowFiber) (b : FourHomology middleQuadric) (d : FourHomology columnFiber)
    (p q : TwoHomology segreFourfold)
    (hspan : Submodule.span ℚ (Set.range
      ![includeFourHomology (segreCarrier_subset _) a, includeFourHomology (segreCarrier_subset _) b,
        includeFourHomology (segreCarrier_subset _) d]) = ⊤)
    (hind : LinearIndependent ℚ ![p, q])
    (ha : capFourHomology _ φ hφ (includeFourHomology (segreCarrier_subset _) a) = p)
    (hb : capFourHomology _ φ hφ (includeFourHomology (segreCarrier_subset _) b) = p + q)
    (hd : capFourHomology _ φ hφ (includeFourHomology (segreCarrier_subset _) d) = q)
    (c : fourCycles segreFourfold) (hc : capFourHomology _ φ hφ (fourCycleClass _ c) = 0) :
    (∃ t : ℚ, fourCycleClass _ c = t •
      (includeFourHomology (segreCarrier_subset _) a - includeFourHomology (segreCarrier_subset _) b +
        includeFourHomology (segreCarrier_subset _) d)) ∧
    SmallSupport 8 2 surfaceUnion ∧ surfaceUnion ⊆ segreFourfold ∧
    ∃ z : Chain 4 (HSpace 8), ChainIn surfaceUnion z ∧ IsCycle z ∧
      ∃ e : Chain 5 (HSpace 8), ChainIn segreFourfold e ∧ boundary 4 e = c.val - z := by
  obtain ⟨t, ht⟩ := (segre_mem_cap_kernel_iff _ _ _ _ _ _ hspan hind ha hb hd _).mp hc
  exact ⟨⟨t, ht⟩, surfaceUnion_smallSupport, surfaceUnion_subset,
    mem_supportedRepresentatives.mp (segre_signed_support a b d c t ht)⟩

end OMA.SegreGeometry
