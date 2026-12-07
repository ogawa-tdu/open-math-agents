import HodgeFermatPhamSecondSwapOrientationPrism

/-! The alternating Pham chain changes sign under each transposition of its
five barycentric vertices. The bounding chains remain on the Fermat cubic. -/
namespace OMA.FermatFourfold.Pham.RowSwap
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains
open SecondSwap
noncomputable section

private abbrev Adj := Fin 4
private abbrev Perm := Equiv.Perm (Fin 5)
private def adjacent (j : Adj) : Perm := Equiv.swap j.castSucc j.succ

/-- Traversing a neighboring edge and then returning adds one vertex to the list. -/
private def repeated (j : Adj) : Fin 6 → Fin 5 :=
  ![![0,1,0,2,3,4],![0,1,2,1,3,4],![0,1,2,3,2,4],![0,1,2,3,4,3]] j
private def first (j : Adj) : Fin 6 := ⟨j.val, by omega⟩
private def last (j : Adj) : Fin 6 := ⟨j.val+2, by omega⟩

private theorem adjacent_boundary (r : Bool) (p : Perm) (j : Adj) :
    boundary 4 (sheets r (p ∘ repeated j)) = ((-1 : ℚ)^(first j).val) •
      (sheets r ((adjacent j).trans p) + sheets r p) := by
  have fl : ∀ k : Adj, first k ≠ last k := by decide
  have left : ∀ k : Adj, repeated k ∘ (first k).succAbove = adjacent k := by decide
  have right : ∀ k : Adj, repeated k ∘ (last k).succAbove = id := by decide
  have other : ∀ (k : Adj) (i : Fin 6), i ≠ first k → i ≠ last k →
      ∃ m : Fin 5, ∀ u, repeated k (i.succAbove u) ≠ m := by decide
  have parity : ∀ k : Adj, (-1 : ℚ)^(last k).val = (-1 : ℚ)^(first k).val := by decide
  rw [sheets_boundary]
  have term (i : Fin 6) : ((-1 : ℚ)^i.val) • sheets r ((p ∘ repeated j) ∘ i.succAbove) =
      (if i = first j then ((-1 : ℚ)^(first j).val) • sheets r ((adjacent j).trans p) else 0) +
      (if i = last j then ((-1 : ℚ)^(first j).val) • sheets r p else 0) := by
    by_cases h₁ : i = first j
    · subst i
      have e : (p ∘ repeated j) ∘ (first j).succAbove = (adjacent j).trans p :=
        congrArg (fun f : Fin 5 → Fin 5 => p ∘ f) (left j)
      simp [e,fl]
    by_cases h₂ : i = last j
    · subst i
      have e : (p ∘ repeated j) ∘ (last j).succAbove = p :=
        congrArg (fun f : Fin 5 → Fin 5 => p ∘ f) (right j)
      simp [e,h₁,parity]
    obtain ⟨m,hm⟩ := other j i h₁ h₂
    have e := miss r ((p ∘ repeated j) ∘ i.succAbove) (p m) (fun u e => hm u (p.injective e))
    simp [e,h₁,h₂]
  rw [Finset.sum_congr rfl (fun i _ => term i),Finset.sum_add_distrib]
  simp [smul_add]

private abbrev boundaries := (chainsIn cubic 5).map (boundary 4)
private def orientation (r : Bool) (p : Perm) := boundaries.mkQ (sheets r p)

private theorem reverse_adjacent (r : Bool) (p : Perm) (j : Adj) :
    orientation r ((adjacent j).trans p) = -(orientation r p) := by
  have hz : boundaries.mkQ (boundary 4 (sheets r (p ∘ repeated j))) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, sheets_supported r _, rfl⟩
  rw [adjacent_boundary,map_smul,map_add] at hz
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by norm_num)))

private def composeWord (p : Perm) : List Adj → Perm
  | [] => p
  | j :: js => composeWord ((adjacent j).trans p) js

private theorem word_orientation (r : Bool) (p : Perm) (w : List Adj) :
    orientation r (composeWord p w) = ((-1 : ℚ)^w.length) • orientation r p := by
  induction w generalizing p with
  | nil => simp [composeWord]
  | cons j js ih =>
    rw [composeWord,ih,reverse_adjacent,List.length_cons,pow_succ,mul_smul,neg_one_smul]

/-- March from the smaller index to the larger, then return without
repeating the final adjacent exchange. -/
private def swapWord (a b : Fin 5) : List Adj :=
  let path := (List.finRange 4).filter fun j => min a.val b.val ≤ j.val ∧ j.val < max a.val b.val
  path ++ path.reverse.tail

private theorem transposition_orientation (r : Bool) (a b : Fin 5) (hab : a ≠ b) :
    orientation r (Equiv.swap a b) = -(orientation r (Equiv.refl _)) := by
  have realize : ∀ i j : Fin 5, composeWord (Equiv.refl _) (swapWord i j) = Equiv.swap i j := by decide
  have parity : ∀ i k : Fin 5, i ≠ k → (-1 : ℚ)^(swapWord i k).length = -1 := by decide
  rw [← realize,word_orientation,parity a b hab,neg_one_smul]

/-- For either chamber cycle, an arbitrary transposition of parameters gives
the negative chain modulo boundaries supported inside the actual cubic. -/
theorem parameter_swap_bounds (r : Bool) (a b : Fin 5) (hab : a ≠ b) :
    ∃ c : Chain 5 (HSpace 5), ChainIn cubic c ∧
      boundary 4 c = sheets r (Equiv.swap a b) + sheets r (id : Fin 5 → Fin 5) := by
  have he := add_eq_zero_iff_eq_neg.mpr (transposition_orientation r a b hab)
  change boundaries.mkQ (sheets r (Equiv.swap a b)) + boundaries.mkQ (sheets r (id : Fin 5 → Fin 5)) = 0 at he
  rw [← map_add] at he
  exact (Submodule.Quotient.mk_eq_zero _).mp he

end
end OMA.FermatFourfold.Pham.RowSwap
