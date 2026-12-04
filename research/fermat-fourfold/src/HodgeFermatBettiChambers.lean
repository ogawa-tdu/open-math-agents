import HodgeFermatBetti

/-! # The top simplicial cycles of the fivefold join of three-point sets

Order the vertices by their five factors. A maximal simplex chooses a phase
in each factor; its face opposite factor `k` forgets that phase. Deleting
the `k`th vertex contributes the sign `(-1)^k`. We compute the kernel of
this boundary, with the signed binary Pham translates as an explicit basis.
-/

namespace OMA.FermatFourfold.Pham.Join

noncomputable section

abbrev Label := Fin 5 → Fin 3
abbrev BinaryLabel := Fin 5 → Fin 2

/-- Canonical encoding of a face: the forgotten phase is stored as zero. -/
abbrev Face := (k : Fin 5) × {a : Label // a k = 0}

/-- The oriented simplicial boundary on the 243 maximal simplices. -/
def boundaryMap : (Label → ℚ) →ₗ[ℚ] (Face → ℚ) where
  toFun x f := (-1 : ℚ) ^ f.1.val * ∑ q : Fin 3, x (Function.update f.2.val f.1 q)
  map_add' x y := by funext f; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r x := by funext f; simp [← Finset.mul_sum, mul_left_comm]

abbrev TopCycles := LinearMap.ker boundaryMap

theorem mem_topCycles (x : Label → ℚ) : x ∈ TopCycles ↔
    ∀ k : Fin 5, ∀ a : Label, ∑ q : Fin 3, x (Function.update a k q) = 0 := by
  constructor
  · intro hx k a
    have he := congrFun (LinearMap.mem_ker.mp hx) ⟨k, ⟨Function.update a k 0, by simp⟩⟩
    change (-1 : ℚ) ^ k.val * ∑ q, x (Function.update (Function.update a k 0) k q) = 0 at he
    rw [mul_eq_zero] at he
    simpa only [Function.update_idem] using he.resolve_left (pow_ne_zero _ (by norm_num))
  · intro hx
    apply LinearMap.mem_ker.mpr
    funext f
    change (-1 : ℚ) ^ f.1.val * ∑ q, x (Function.update f.2.val f.1 q) = 0
    rw [hx, mul_zero]

/-- Coefficients of the two neighboring differences on phases `0,1,2`. -/
def edge (b : Fin 2) (q : Fin 3) : ℚ := !![1, -1, 0; 0, 1, -1] b q

/-- Tensor of the five differences; each column is a signed sum of 32 simplices. -/
def coefficient (b : BinaryLabel) (a : Label) : ℚ := ∏ i, edge (b i) (a i)

private theorem edge_sum (b : Fin 2) : ∑ q, edge b q = 0 := by
  fin_cases b <;> norm_num [edge, Fin.sum_univ_succ]

theorem coefficient_cycle (b : BinaryLabel) : coefficient b ∈ TopCycles := by
  apply (mem_topCycles _).mpr
  intro k a
  have h (q : Fin 3) : coefficient b (Function.update a k q) =
      edge (b k) q * ∏ i ∈ Finset.univ.erase k, edge (b i) (a i) := by
    rw [coefficient, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [h, ← Finset.sum_mul, edge_sum, zero_mul]

def signedChamber (b : BinaryLabel) : TopCycles := ⟨coefficient b, coefficient_cycle b⟩

private def outerPhase : Fin 2 → Fin 3 := ![0, 2]
private def outerSign : Fin 2 → ℚ := ![1, -1]

private def corner (b : BinaryLabel) : Label := fun i => outerPhase (b i)
private def sign (b : BinaryLabel) : ℚ := ∏ i, outerSign (b i)

private theorem sign_nonzero (b : BinaryLabel) : sign b ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  generalize b i = t
  fin_cases t <;> norm_num [outerSign]

private theorem coefficient_corner (b c : BinaryLabel) :
    coefficient b (corner c) = if b = c then sign c else 0 := by
  by_cases he : b = c
  · subst b
    rw [if_pos rfl]
    apply Finset.prod_congr rfl
    intro i _
    change edge (c i) (outerPhase (c i)) = outerSign (c i)
    generalize c i = j
    fin_cases j <;> rfl
  · rw [if_neg he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    change edge (b i) (outerPhase (c i)) = 0
    generalize b i = s at hi ⊢
    generalize c i = t at hi ⊢
    fin_cases s <;> fin_cases t <;> first | rfl | exact (hi rfl).elim

private theorem zero_of_corner (x : TopCycles) (hz : ∀ b, x.val (corner b) = 0) : x = 0 := by
  have marg := (mem_topCycles _).mp x.property
  have vanish (s : Finset (Fin 5)) : ∀ a : Label, (∀ k, a k = 1 → k ∈ s) → x.val a = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro a ha
      let b : BinaryLabel := fun i => if a i = 0 then 0 else 1
      have he : a = corner b := by
        funext i
        have hne : a i ≠ 1 := fun h => Finset.notMem_empty _ (ha i h)
        change a i = outerPhase (if a i = 0 then 0 else 1)
        generalize a i = q at hne ⊢
        fin_cases q <;> first | rfl | exact (hne rfl).elim
      rw [he, hz]
    | insert k s hks ih =>
      intro a ha
      have restrict (i) (hi : i ≠ k) (h : a i = 1) : i ∈ s := (Finset.mem_insert.mp (ha i h)).resolve_left hi
      by_cases hk : a k = 1
      · have hv (q : Fin 3) (hne : q ≠ 1) : x.val (Function.update a k q) = 0 := by
          apply ih
          intro i hi
          by_cases hik : i = k
          · subst i; simp [hne] at hi
          · exact restrict i hik (by simpa [Function.update_of_ne hik] using hi)
        have he := marg k a
        have hs : Function.update a k 1 = a := hk ▸ Function.update_eq_self k a
        simpa [Fin.sum_univ_succ, hv 0 (by decide), hv 2 (by decide), hs] using he
      · exact ih a (fun i hi => restrict i (fun e => hk (e ▸ hi)) hi)
  apply Subtype.ext
  funext a
  exact vanish Finset.univ a (fun i _ => Finset.mem_univ i)

/-- Synthesize an oriented top cycle from the 32 signed chamber translates. -/
def synthesis : (BinaryLabel → ℚ) →ₗ[ℚ] TopCycles :=
  ∑ b : BinaryLabel, (LinearMap.proj b : (BinaryLabel → ℚ) →ₗ[ℚ] ℚ).smulRight (signedChamber b)

private def evaluateCorner (b : BinaryLabel) : TopCycles →ₗ[ℚ] ℚ :=
  (LinearMap.proj (corner b)).comp (LinearMap.ker boundaryMap).subtype

private theorem synthesis_corner (a : BinaryLabel → ℚ) (c : BinaryLabel) :
    evaluateCorner c (synthesis a) = a c * sign c := by
  classical
  have he (b : BinaryLabel) : evaluateCorner c (signedChamber b) = if b = c then sign c else 0 :=
    coefficient_corner _ _
  simp [synthesis, LinearMap.sum_apply, he, mul_ite]

/-- The signed translates give all simplicial top cycles with unique coefficients. -/
def signedChamberEquiv : (BinaryLabel → ℚ) ≃ₗ[ℚ] TopCycles :=
  LinearEquiv.ofBijective synthesis <| by
    constructor
    · intro a b he
      funext c
      have h := congrArg (evaluateCorner c) he
      rwa [synthesis_corner, synthesis_corner, mul_left_inj' (sign_nonzero c)] at h
    · intro x
      let a : BinaryLabel → ℚ := fun c => evaluateCorner c x / sign c
      refine ⟨a, sub_eq_zero.mp (zero_of_corner (synthesis a - x) ?_)⟩
      intro c
      change evaluateCorner c (synthesis a - x) = 0
      rw [map_sub, synthesis_corner, sub_eq_zero]
      exact div_mul_cancel₀ _ (sign_nonzero c)

@[simp] theorem signedChamberEquiv_single (b : BinaryLabel) :
    signedChamberEquiv (Pi.single b 1) = signedChamber b := by
  classical
  change synthesis _ = _
  simp [synthesis, LinearMap.sum_apply, Pi.single_apply, ite_smul]

/-- The outer corners read off the signed chamber coordinates up to a unit sign. -/
theorem signedChamberEquiv_coordinates_integral (w : BinaryLabel → ℚ)
    (h : ∀ a : Label, ∃ n : ℤ, (signedChamberEquiv w).val a = n) (b : BinaryLabel) :
    ∃ n : ℤ, w b = n := by
  obtain ⟨n,hn⟩ := h (corner b)
  have hc := synthesis_corner w b
  change (signedChamberEquiv w).val (corner b) = w b * sign b at hc
  have signs (s : Finset (Fin 5)) :
      (∏ i ∈ s, outerSign (b i)) = 1 ∨ (∏ i ∈ s, outerSign (b i)) = -1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have hsign : outerSign (b i) = 1 ∨ outerSign (b i) = -1 := by
        generalize b i = u
        fin_cases u <;> decide
      rcases hsign with hp | hp <;> rcases ih with ht | ht <;> simp [hp,ht]
  rcases signs Finset.univ with h₁ | h₁
  · exact ⟨n,by simpa only [(show sign b = 1 from h₁),mul_one] using hc.symm.trans hn⟩
  · refine ⟨-n,?_⟩
    rw [hn,(show sign b = -1 from h₁),mul_neg_one] at hc
    simpa using (congrArg Neg.neg hc).symm

theorem topCycles_finrank : Module.finrank ℚ TopCycles = 32 := by
  rw [← signedChamberEquiv.finrank_eq]
  simp [BinaryLabel]

end
end OMA.FermatFourfold.Pham.Join
