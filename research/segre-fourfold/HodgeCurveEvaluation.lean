import HodgeNormalizeTwo

namespace OMA.SegreChains
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

noncomputable def readTwo (φ : Simplex 2 E → ℚ) : Chain 2 E →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ φ

theorem readTwo_single (φ : Simplex 2 E → ℚ) (s : Simplex 2 E) (q : ℚ) :
    readTwo φ (Finsupp.single s q) = q * φ s := by simp [readTwo, smul_eq_mul]

theorem readTwo_boundary {X : Set E} {φ : Simplex 2 E → ℚ}
    (hφ : IsTwoCocycleOn X φ) (c : Chain 3 E) (hc : ChainIn X c) :
    readTwo φ (boundary 2 c) = 0 := by
  classical
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  rw [← he, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [boundary_single, map_sum]
  simp only [readTwo_single, mul_assoc, ← Finset.mul_sum]
  rw [hφ s (hc s (Finsupp.mem_support_iff.mp hs)), mul_zero]

/-- Evaluation of a closed two-cochain on the official supported homology. -/
noncomputable def curveEvaluation {X : Set E} {φ : Simplex 2 E → ℚ}
    (hφ : IsTwoCocycleOn X φ) : TwoHomology X →ₗ[ℚ] ℚ :=
  (twoBoundaries X).liftQ ((readTwo φ).comp (twoCycles X).subtype) (by
    intro c hc
    obtain ⟨b,hb,he⟩ := (mem_twoBoundaries c).mp hc
    change readTwo φ c.val = 0
    rw [← he]
    exact readTwo_boundary hφ b hb)

noncomputable def pullTriangle (f : C(E,F)) (φ : Simplex 2 F → ℚ) (s : Simplex 2 E) : ℚ :=
  φ (f.comp s)

theorem pullTriangle_closed {X : Set E} {Y : Set F} (f : C(E,F)) (hf : Set.MapsTo f X Y)
    {φ : Simplex 2 F → ℚ} (hφ : IsTwoCocycleOn Y φ) : IsTwoCocycleOn X (pullTriangle f φ) :=
  fun s hs => hφ (f.comp s) (fun t => hf (hs t))

private noncomputable def send (f : C(E,F)) (k : ℕ) : Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single (f.comp s) 1)

private theorem read_send (φ : Simplex 2 F → ℚ) (f : C(E,F)) (c : Chain 2 E) :
    readTwo φ (send f 2 c) = readTwo (pullTriangle f φ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single s q => simp [send, Finsupp.smul_single, readTwo_single, pullTriangle]

private theorem normalized_const (φ : Simplex 2 E → ℚ) (x : E) :
    normalizeTwo φ (ContinuousMap.const _ x) = 0 := sub_self _

private theorem read_zero (c : Chain 2 E) : readTwo (fun _ => 0) c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single s q => simp [readTwo_single]

/-- A pair of projected cochain evaluations detecting distinct rulings proves
independence directly in singular homology. The two tests may be used on the
embedded Segre variety as well as the product. -/
theorem independent_of_dual_curves {V : Type*} [AddCommGroup V] [Module ℚ V]
    (u v : V) (D T : V →ₗ[ℚ] ℚ) (hu : D u = 1) (hv : D v = 0)
    (tu : T u = 0) (tv : T v = 1) : LinearIndependent ℚ ![u,v] := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  have h' : c 0 • u + c 1 • v = 0 := by simpa [Fin.sum_univ_succ] using h
  have h0 := congrArg D h'
  have h1 := congrArg T h'
  simp [hu,hv] at h0
  simp [tu,tv] at h1
  fin_cases i <;> assumption

variable {X : Set E} {Y : Set F}

/-- For cycles in the two fibers the tests above are supplied by the two projections.
Only the evaluation on the input factor cycles is assumed. -/
theorem independent_rulings (x : E) (y : F) (a : Chain 2 E) (b : Chain 2 F)
    (U V : twoCycles (X ×ˢ Y))
    (hU : U.val = Finsupp.linearCombination ℚ
      (fun s : Simplex 2 F => Finsupp.single (((ContinuousMap.const F x).prodMk
        (ContinuousMap.id F)).comp s) 1) b)
    (hV : V.val = Finsupp.linearCombination ℚ
      (fun s : Simplex 2 E => Finsupp.single (((ContinuousMap.id E).prodMk
        (ContinuousMap.const E y)).comp s) 1) a)
    {α : Simplex 2 E → ℚ} {β : Simplex 2 F → ℚ}
    (hα : IsTwoCocycleOn X α) (hβ : IsTwoCocycleOn Y β)
    (ha : readTwo (normalizeTwo α) a = 1) (hb : readTwo (normalizeTwo β) b = 1) :
    LinearIndependent ℚ ![twoCycleClass _ U, twoCycleClass _ V] := by
  let A := pullTriangle (ContinuousMap.fst : C(E × F,E)) (normalizeTwo α)
  let B := pullTriangle (ContinuousMap.snd : C(E × F,F)) (normalizeTwo β)
  have hA : IsTwoCocycleOn (X ×ˢ Y) A :=
    pullTriangle_closed _ (fun _ h => h.1) (normalizeTwo_closed hα)
  have hB : IsTwoCocycleOn (X ×ˢ Y) B :=
    pullTriangle_closed _ (fun _ h => h.2) (normalizeTwo_closed hβ)
  let insX := (ContinuousMap.id E).prodMk (ContinuousMap.const E y)
  let insY := (ContinuousMap.const F x).prodMk (ContinuousMap.id F)
  change U.val = send insY 2 b at hU
  change V.val = send insX 2 a at hV
  have hBA : pullTriangle insX B = fun _ => 0 := by
    funext s
    exact normalized_const β y
  have hAB : pullTriangle insY A = fun _ => 0 := by
    funext s
    exact normalized_const α x
  apply independent_of_dual_curves _ _ (curveEvaluation hB) (curveEvaluation hA)
  · change readTwo B U.val = 1
    rw [hU, read_send]
    exact hb
  · change readTwo B V.val = 0
    rw [hV, read_send, hBA, read_zero]
  · change readTwo A U.val = 0
    rw [hU, read_send, hAB, read_zero]
  · change readTwo A V.val = 1
    rw [hV, read_send]
    exact ha

end OMA.SegreChains
