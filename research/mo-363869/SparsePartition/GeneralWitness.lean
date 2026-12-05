import Mathlib

namespace SparsePartition

/-- Distribute three consecutive blocks over at most two copies of the same
row interval. Each block is injective and no row occurs in all three. -/
private theorem pack_three_blocks {R : ℕ} (n : Fin 3 → ℕ)
    (hcap : ∀ i, n i ≤ R) (htotal : n 0 + n 1 + n 2 ≤ 2 * R) :
    ∃ g : (i : Fin 3) → Fin (n i) → Fin R,
      (∀ i, Function.Injective (g i)) ∧
      ∀ r, ¬ ∀ i, r ∈ Set.range (g i) := by
  let off : Fin 3 → ℕ := ![0, n 0, n 0 + n 1]
  let wrap (a : ℕ) := if a < R then a else a - R
  have bound (i : Fin 3) (x : Fin (n i)) : off i + x.val < 2 * R := by
    have hx := x.isLt
    fin_cases i <;> simp [off] at * <;> omega
  have step (a : ℕ) (ha : a < 2 * R) : wrap a < R := by
    dsimp [wrap]
    split <;> omega
  let g (i : Fin 3) (x : Fin (n i)) : Fin R :=
    ⟨wrap (off i + x.val), step _ (bound i x)⟩
  refine ⟨g, ?_, ?_⟩
  · intro i x y he
    have e := congrArg Fin.val he
    change wrap (off i + x.val) = wrap (off i + y.val) at e
    have hx := x.isLt
    have hy := y.isLt
    have hn := hcap i
    apply Fin.ext
    dsimp [wrap] at e
    split_ifs at e <;> omega
  · intro r hit
    obtain ⟨x, hx⟩ := hit 0
    obtain ⟨y, hy⟩ := hit 1
    obtain ⟨z, hz⟩ := hit 2
    have eqr (i : Fin 3) (a : Fin (n i)) (he : g i a = r) :
        off i + a.val = r.val ∨ off i + a.val = r.val + R := by
      have e := congrArg Fin.val he
      change wrap (off i + a.val) = r.val at e
      dsimp [wrap] at e
      split_ifs at e <;> omega
    have ex := eqr 0 x hx
    have ey := eqr 1 y hy
    have ez := eqr 2 z hz
    have bx := x.isLt
    have by' := y.isLt
    simp [off] at ex ey ez
    omega

private theorem card_by_membership {d : ℕ} (U : Finset (Fin d)) :
    U.card = ∑ j : Fin d, (if j ∈ U then 1 else 0) := by simp

/-- Simultaneously realize three supports as coordinate subspaces. Each
support uses different rows internally. A row used by all three comes
from one actual common coordinate. -/
theorem exists_triple_row_embedding {k m d : ℕ} (hm : 0 < m) (hsize : 3*k ≤ 2*m)
    (S : Fin 3 → Finset (Fin d)) (hc : ∀ i, (S i).card = k)
    (hov : ∀ i j, i ≠ j → (S i ∩ S j).card + k ≤ m) :
    ∃ f : Fin d → Fin m, (∀ i, Set.InjOn f (↑(S i))) ∧
      ∀ j : Fin m, (∀ i, j ∈ (S i).image f) →
        ∃ v, (∀ i, v ∈ S i) ∧ f v = j := by
  classical
  let H := (S 0 ∩ S 1) ∪ (S 0 ∩ S 2) ∪ (S 1 ∩ S 2)
  let P (i : Fin 3) := S i \ H
  let a : Fin 3 → Fin 3 := ![1, 2, 0]
  let b : Fin 3 → Fin 3 := ![2, 0, 1]
  have private_cap (i : Fin 3) : H.card + (P i).card ≤ m := by
    have count : H.card + (P i).card ≤ (S i).card + (S (a i) ∩ S (b i)).card := by
      simp only [card_by_membership, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro v _
      fin_cases i <;> by_cases h0 : v ∈ S 0 <;> by_cases h1 : v ∈ S 1 <;>
        by_cases h2 : v ∈ S 2 <;> simp [H, P, a, b, h0, h1, h2]
    have hab : a i ≠ b i := by fin_cases i <;> decide
    have hover := hov (a i) (b i) hab
    rw [hc] at count
    omega
  have total : 2 * H.card + (P 0).card + (P 1).card + (P 2).card ≤
      (S 0).card + (S 1).card + (S 2).card := by
    simp only [two_mul, card_by_membership, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    by_cases h0 : v ∈ S 0 <;> by_cases h1 : v ∈ S 1 <;> by_cases h2 : v ∈ S 2 <;>
      simp [H, P, h0, h1, h2]
  simp only [hc] at total
  let R := m - H.card
  have hH : H.card ≤ m := by have := private_cap 0; omega
  have cap (i : Fin 3) : (P i).card ≤ R := by have := private_cap i; dsimp [R]; omega
  have lim : (P 0).card + (P 1).card + (P 2).card ≤ 2 * R := by dsimp [R]; omega
  obtain ⟨g, ginj, gmiss⟩ := pack_three_blocks (fun i => (P i).card) cap lim
  let number (T : Finset (Fin d)) : T ≃ Fin T.card := Fintype.equivFinOfCardEq (by simp)
  let sharedRow (v : H) : Fin m := ⟨(number H v).val, lt_of_lt_of_le (number H v).isLt hH⟩
  let tailRow (r : Fin R) : Fin m := ⟨H.card + r.val, by have hr := r.isLt; dsimp [R] at hr; omega⟩
  have shared_inj : Function.Injective sharedRow := by
    intro v w h
    apply (number H).injective
    exact Fin.ext (congrArg (fun r : Fin m => r.val) h)
  have tail_inj : Function.Injective tailRow := by
    intro v w h
    have he := congrArg Fin.val h
    change H.card + v.val = H.card + w.val at he
    exact Fin.ext (Nat.add_left_cancel he)
  have disjoint_rows (v : H) (r : Fin R) : sharedRow v ≠ tailRow r := by
    intro h
    have he := congrArg Fin.val h
    change (number H v).val = H.card + r.val at he
    have hv := (number H v).isLt
    omega
  have shared_of_two (i j : Fin 3) (hne : i ≠ j) (v : Fin d)
      (hi : v ∈ S i) (hj : v ∈ S j) : v ∈ H := by
    fin_cases i <;> fin_cases j <;> simp_all [H]
  let f (v : Fin d) : Fin m := if hv : v ∈ H then sharedRow ⟨v,hv⟩
    else if h : ∃ i, v ∈ P i then
      tailRow (g h.choose (number _ ⟨v,h.choose_spec⟩))
    else ⟨0, hm⟩
  have onShared (v : H) : f v.val = sharedRow v := by simp [f, v.property]
  have onPrivate (i : Fin 3) (v : P i) : f v.val = tailRow (g i (number _ v)) := by
    have hv := Finset.mem_sdiff.mp v.property
    have ex : ∃ j, v.val ∈ P j := ⟨i,v.property⟩
    simp only [f, dif_neg hv.2, dif_pos ex]
    have ej : ex.choose = i := by
      by_contra h
      exact hv.2 (shared_of_two _ _ h _ (Finset.mem_sdiff.mp ex.choose_spec).1 hv.1)
    have congr_index (p q : Fin 3) (w : Fin d) (hp : w ∈ P p) (hq : w ∈ P q) (epq : p = q) :
        tailRow (g p (number _ ⟨w,hp⟩)) = tailRow (g q (number _ ⟨w,hq⟩)) := by
      subst q
      rfl
    exact congr_index _ _ v.val ex.choose_spec v.property ej
  have lookup (i : Fin 3) (v : Fin d) (hv : v ∈ S i) :
      (∃ h : v ∈ H, f v = sharedRow ⟨v,h⟩) ∨
        (∃ h : v ∈ P i, f v = tailRow (g i (number _ ⟨v,h⟩))) := by
    by_cases h : v ∈ H
    · exact Or.inl ⟨h,onShared ⟨v,h⟩⟩
    · have hp : v ∈ P i := Finset.mem_sdiff.mpr ⟨hv,h⟩
      exact Or.inr ⟨hp, onPrivate i ⟨v,hp⟩⟩
  refine ⟨f, ?_, ?_⟩
  · intro i v hv w hw he
    rcases lookup i v hv with ⟨hv',ev⟩ | ⟨hv',ev⟩ <;>
      rcases lookup i w hw with ⟨hw',ew⟩ | ⟨hw',ew⟩ <;> rw [ev, ew] at he
    · exact congrArg Subtype.val (shared_inj he)
    · exact False.elim (disjoint_rows _ _ he)
    · exact False.elim (disjoint_rows _ _ he.symm)
    · exact congrArg Subtype.val ((number _).injective (ginj i (tail_inj he)))
  · intro j hit
    choose v hv he using fun i => Finset.mem_image.mp (hit i)
    rcases lookup 0 (v 0) (hv 0) with ⟨h0, e0⟩ | ⟨h0, e0⟩
    · refine ⟨v 0, fun i => ?_, he 0⟩
      have eq := (he i).trans (he 0).symm
      rw [e0] at eq
      rcases lookup i (v i) (hv i) with ⟨hi, ei⟩ | ⟨hi, ei⟩ <;> rw [ei] at eq
      · have same : v i = v 0 := congrArg Subtype.val (shared_inj eq)
        exact same ▸ hv i
      · exact False.elim (disjoint_rows _ _ eq.symm)
    · exfalso
      apply gmiss (g 0 (number _ ⟨v 0,h0⟩))
      intro i
      have eq := (he i).trans (he 0).symm
      rw [e0] at eq
      rcases lookup i (v i) (hv i) with ⟨hi, ei⟩ | ⟨hi, ei⟩ <;> rw [ei] at eq
      · exact False.elim (disjoint_rows _ _ eq)
      · exact ⟨_, tail_inj eq⟩

end SparsePartition
