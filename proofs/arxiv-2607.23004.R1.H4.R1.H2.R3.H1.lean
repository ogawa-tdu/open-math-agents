import OMAReductions.R_arxiv_2607_23004_R1_H4_R1_H2_R3

-- Step arxiv-2607.23004.R1.H4.R1.H2.R3.H1
-- Credit: @ogawa-tdu

/-! Encoding and bit planes adapted from @ogawa-tdu's earlier 13-point proof.
Source: https://github.com/ogawa-tdu/open-math-agents/blob/77382275dd2900c95d3f2d761ccb87fbd885fa2a/erdos-272-min4-lean.zip
Each bit of a plane corresponds to a subset of {1,...,13}.  The kernel
checks both the list of progressions and the coordinate planes. -/

namespace Erdos272
namespace GraphBridge

open OMA.S_arxiv_2607_23004

def listMask : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2 ^ (x - 1) ||| listMask xs

def mask (S : Finset ℕ) : ℕ := listMask S.sort

def decode (m : ℕ) : Finset ℕ := (Finset.Icc 1 13).filter (fun i => m.testBit (i - 1))

lemma listMask_testBit (xs : List ℕ) (k : ℕ) :
    (listMask xs).testBit k = true ↔ ∃ x ∈ xs, x - 1 = k := by
  induction xs with
  | nil => simp [listMask]
  | cons x xs ih => simp [listMask, Nat.testBit_two_pow, ih]

lemma mask_testBit (S : Finset ℕ) (k : ℕ) :
    (mask S).testBit k = true ↔ ∃ x ∈ S, x - 1 = k := by
  simp [mask, listMask_testBit, Finset.mem_sort]

lemma decode_mask {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 13) : decode (mask S) = S := by
  ext i
  simp only [decode, Finset.mem_filter, mask_testBit, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo, _⟩, x, hx, hi⟩
    have hlow := (Finset.mem_Icc.mp (hS hx)).1
    have : x = i := by omega
    simpa [this] using hx
  · intro hi
    exact ⟨Finset.mem_Icc.mp (hS hi), i, hi, rfl⟩

lemma listMask_lt (xs : List ℕ) (h : ∀ x ∈ xs, x ≤ 13) : listMask xs < 8192 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    apply Nat.or_lt_two_pow (n := 13)
    · have hx := h x (List.mem_cons_self ..)
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

lemma mask_lt {S : Finset ℕ} (h : S ⊆ Finset.Icc 1 13) : mask S < 8192 :=
  listMask_lt _ (fun _ hx => (Finset.mem_Icc.mp (h (by simpa only [Finset.mem_sort] using hx))).2)

def progressions : Finset (Finset ℕ) :=
  (Finset.Icc 1 13).biUnion fun a =>
    (Finset.Icc 1 13).biUnion fun d =>
      (Finset.Icc 1 13).image fun k => (Finset.range k).image (fun i => a + i * d)

lemma mem_progressions {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 13) (hap : IsAP S) :
    S ∈ progressions := by
  obtain ⟨a, d, k, hk, hd, rfl⟩ := hap
  have point (i : ℕ) (hi : i < k) : a + i * d ∈ Finset.Icc 1 13 :=
    hS (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  have ha : a ∈ Finset.Icc 1 13 := by simpa using point 0 hk
  by_cases hk1 : k = 1
  · subst k
    apply Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩
    apply Finset.mem_biUnion.mpr ⟨1, by decide, ?_⟩
    exact Finset.mem_image.mpr ⟨1, by decide, by simp [Finset.range_add_one]⟩
  have hc : a + d ≤ 13 := by simpa using (Finset.mem_Icc.mp (point 1 (by omega))).2
  have hlast := (Finset.mem_Icc.mp (point (k - 1) (by omega))).2
  have hle : k - 1 ≤ (k - 1) * d := by nlinarith [Nat.mul_le_mul_left (k - 1) hd]
  have ha1 := (Finset.mem_Icc.mp ha).1
  apply Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩
  apply Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd, by omega⟩, ?_⟩
  exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, by omega⟩, rfl⟩

lemma mask_inter {S T : Finset ℕ} (hS : S ⊆ Finset.Icc 1 13) (hT : T ⊆ Finset.Icc 1 13) :
    mask (S ∩ T) = mask S &&& mask T := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_and, Bool.and_eq_true, mask_testBit]
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨⟨x, (Finset.mem_inter.mp hx).1, he⟩, x, (Finset.mem_inter.mp hx).2, he⟩
  · rintro ⟨⟨x, hx, hxe⟩, y, hy, hye⟩
    have hx1 := (Finset.mem_Icc.mp (hS hx)).1
    have hy1 := (Finset.mem_Icc.mp (hT hy)).1
    have he : x = y := by omega
    exact ⟨x, Finset.mem_inter.mpr ⟨hx, he ▸ hy⟩, hxe⟩

def apMasks : Finset ℕ :=
  (progressions.filter (fun S => S ⊆ Finset.Icc 1 13)).image mask

def maskEdge (x y : ℕ) : Bool := decide ((x &&& y) ∈ apMasks)

lemma compatible_maskEdge {S T : Finset ℕ} (hS : S ⊆ Finset.Icc 1 13)
    (hT : T ⊆ Finset.Icc 1 13) (h : IsAP (S ∩ T)) : maskEdge (mask S) (mask T) = true := by
  have hsub : S ∩ T ⊆ Finset.Icc 1 13 := Finset.Subset.trans Finset.inter_subset_left hS
  simp only [maskEdge, decide_eq_true_eq, ←mask_inter hS hT]
  exact Finset.mem_image.mpr ⟨S ∩ T, Finset.mem_filter.mpr ⟨mem_progressions hsub h, hsub⟩, rfl⟩

lemma encode_family {A : Finset (Finset ℕ)} (hA : IsArithInterFamily 13 A) :
    (A.image mask).card = A.card ∧ A.image mask ⊆ Finset.range 8192 ∧
      ∀ x ∈ A.image mask, ∀ y ∈ A.image mask, x ≠ y → maskEdge x y = true := by
  have hsub {S : Finset ℕ} (h : S ∈ A) := Finset.mem_powerset.mp (hA.1 h)
  refine ⟨Finset.card_image_of_injOn (fun S hS T hT he => ?_), ?_, ?_⟩
  · simpa [decode_mask (hsub hS), decode_mask (hsub hT)] using congrArg decode he
  · intro x hx
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (mask_lt (hsub hS))
  · intro x hx y hy hxy
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hy
    exact compatible_maskEdge (hsub hS) (hsub hT)
      (hA.2 S hS T hT (fun he => hxy (congrArg mask he)))

end GraphBridge

namespace CliqueCheck

def Clique (edge : ℕ → ℕ → Bool) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → edge x y = true

end CliqueCheck

namespace MaskRows

def Sub (a b : ℕ) : Prop := a &&& b = a

instance (a b : ℕ) : Decidable (Sub a b) := inferInstanceAs (Decidable (a &&& b = a))

lemma sub_trans {a b c : ℕ} (h : Sub a b) (k : Sub b c) : Sub a c := by
  change a &&& b = a at h
  change b &&& c = b at k
  change a &&& c = a
  calc
    a &&& c = (a &&& b) &&& c := congrArg (fun q => q &&& c) h.symm
    _ = a &&& (b &&& c) := Nat.and_assoc ..
    _ = a := by rw [k, h]

lemma sub_inter {a x y : ℕ} (hx : Sub a x) (hy : Sub a y) : Sub a (x &&& y) := by
  change a &&& x = a at hx
  change a &&& y = a at hy
  change a &&& (x &&& y) = a
  rw [←Nat.and_assoc, hx, hy]

lemma sub_inter_left (x y : ℕ) : Sub (x &&& y) x := by
  simp [Sub, Nat.and_comm]

lemma sub_inter_right (x y : ℕ) : Sub (x &&& y) y := by
  simp [Sub, Nat.and_comm, Nat.and_left_comm]

inductive Row where
  | triple (required hull extra : ℕ)
  | explicit (members : List ℕ)

def accepts : Row → ℕ → Bool
  | .triple t h e, x => decide (Sub t x ∧ (¬ Sub h x ∨ x = e))
  | .explicit xs, x => xs.contains x

def valid (aps : List ℕ) : Row → Bool
  | .triple t h _ => decide (∀ m ∈ aps, Sub t m → Sub h m)
  | .explicit xs => decide (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → x &&& y ∉ aps)

lemma independent {aps : List ℕ} (cover : ∀ p ∈ GraphBridge.apMasks, p ∈ aps)
    (r : Row) (hv : valid aps r = true) {x y : ℕ}
    (hx : accepts r x = true) (hy : accepts r y = true) (hne : x ≠ y) :
    GraphBridge.maskEdge x y = false := by
  by_contra! he
  have ht : GraphBridge.maskEdge x y = true := by cases h : GraphBridge.maskEdge x y <;> simp_all
  have hmem := cover (x &&& y) (of_decide_eq_true ht)
  cases r with
  | explicit xs =>
    have h : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → x &&& y ∉ aps := of_decide_eq_true hv
    exact h x (by simpa [accepts] using hx) y (by simpa [accepts] using hy) hne hmem
  | triple t h e =>
    have hAll : ∀ m ∈ aps, Sub t m → Sub h m := of_decide_eq_true hv
    have hx' : Sub t x ∧ (¬ Sub h x ∨ x = e) := of_decide_eq_true hx
    have hy' : Sub t y ∧ (¬ Sub h y ∨ y = e) := of_decide_eq_true hy
    have hsub := hAll _ hmem (sub_inter hx'.1 hy'.1)
    rcases hx'.2 with hm | he
    · exact hm (sub_trans hsub (sub_inter_left ..))
    rcases hy'.2 with hm | he'
    · exact hm (sub_trans hsub (sub_inter_right ..))
    exact hne (he.trans he'.symm)

end MaskRows

namespace DataThirteen

def coordinate : ℕ → ℕ
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
  | 7 => 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000
  | 8 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000
  | 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 10 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 12 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

def apCodes : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21, 24, 28, 30, 31, 32, 33, 34, 36, 40, 42, 48, 56, 60, 62, 63, 64, 65, 66, 68, 72, 73, 80, 84, 85, 96, 112, 120, 124, 126, 127, 128, 129, 130, 132, 136, 144, 146, 160, 168, 170, 192, 224, 240, 248, 252, 254, 255, 256, 257, 258, 260, 264, 272, 273, 288, 292, 320, 336, 340, 341, 384, 448, 480, 496, 504, 508, 510, 511, 512, 513, 514, 516, 520, 528, 544, 546, 576, 584, 585, 640, 672, 680, 682, 768, 896, 960, 992, 1008, 1016, 1020, 1022, 1023, 1024, 1025, 1026, 1028, 1032, 1040, 1056, 1057, 1088, 1092, 1152, 1168, 1170, 1280, 1344, 1360, 1364, 1365, 1536, 1792, 1920, 1984, 2016, 2032, 2040, 2044, 2046, 2047, 2048, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2114, 2176, 2184, 2304, 2336, 2340, 2560, 2688, 2720, 2728, 2730, 3072, 3584, 3840, 3968, 4032, 4064, 4080, 4088, 4092, 4094, 4095, 4096, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4161, 4224, 4228, 4352, 4368, 4369, 4608, 4672, 4680, 4681, 5120, 5376, 5440, 5456, 5460, 5461, 6144, 7168, 7680, 7936, 8064, 8128, 8160, 8176, 8184, 8188, 8190, 8191]

def apFlag : ℕ := 0xd101000100000001000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310001000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000301000000000000000100000000000000000000000000000000000000000000000000000000000300010000000000000000000000000000001100000000000000030000000100010117d1010001000000010000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000501000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000011000000010000000000000000000000000000010100000000000000050000000100010117d101000100000001000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000031000100000000000000010000000000000000000000000005000100000000000000110000000300010117d1010001000000010000000000000001000000000000000000000000000000010000000000000000000005010000000100000000000003010000000500010117d101000100000001000000000000000100000000003100010000001100030117d1010001000000010000050100050117d101000100310317d1010517d137d7fe

end DataThirteen

namespace GeoFacts

open DataThirteen GraphBridge

def generated (a d k : ℕ) : ℕ := listMask ((List.range k).map (fun i => a + i * d))

lemma generated_spec (a d k : ℕ) :
    mask ((Finset.range k).image (fun i => a + i * d)) = generated a d k := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [mask_testBit, generated, listMask_testBit]
  simp only [Finset.mem_image, Finset.mem_range, List.mem_map, List.mem_range]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma all_parameters : ∀ a ∈ Finset.Icc 1 13, ∀ d ∈ Finset.Icc 1 13,
    ∀ k ∈ Finset.Icc 1 13, a + (k - 1) * d ≤ 13 →
      generated a d k ∈ apCodes := by decide +kernel

lemma covers_aps : ∀ m ∈ apMasks, m ∈ apCodes := by
  intro m hm
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hpr, hdom⟩ := Finset.mem_filter.mp hS
  obtain ⟨a, ha, hds⟩ := Finset.mem_biUnion.mp hpr
  obtain ⟨d, hd, hks⟩ := Finset.mem_biUnion.mp hds
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hks
  have hl := (Finset.mem_Icc.mp hk).1
  have hlast := hdom (Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩)
  rw [generated_spec]
  exact all_parameters a ha d hd k hk (Finset.mem_Icc.mp hlast).2

end GeoFacts

namespace BitmapRows


open MaskRows DataThirteen

def full : ℕ := 2 ^ 8192 - 1

def explicitBits : List ℕ → ℕ
  | [] => 0
  | v :: vs => 2^v ||| explicitBits vs

lemma explicitBits_spec (xs : List ℕ) (v : ℕ) :
    (explicitBits xs).testBit v = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [explicitBits]
  | cons x xs ih =>
    simp only [explicitBits, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    rw [eq_comm (a := x) (b := v)]

def coordOk (v : ℕ) := (List.range 13).all fun i => (coordinate i).testBit v == v.testBit i

def required (indices : List ℕ) (t : ℕ) : ℕ :=
  indices.foldr (fun i acc => if t.testBit i then coordinate i &&& acc else acc) full

def rowBits : MaskRows.Row → ℕ
  | .explicit xs => explicitBits xs
  | .triple t h e =>
    required (List.range 13) t &&& ((full ^^^ required (List.range 13) h) ||| 2^e)

lemma full_spec {v : ℕ} (hv : v < 8192) : full.testBit v = true := by
  rw [full, Nat.testBit_two_pow_sub_one]
  simp [hv]

lemma required_spec {v t : ℕ} (hv : v < 8192) (hc : coordOk v = true)
    (indices : List ℕ) (hIndices : ∀ i ∈ indices, i < 13) :
    (required indices t).testBit v = true ↔
      ∀ i ∈ indices, t.testBit i = true → v.testBit i = true := by
  induction indices with
  | nil => simp [required, full_spec hv]
  | cons i is ih =>
    have hi := hIndices i (List.mem_cons_self ..)
    have hspec : (coordinate i).testBit v = v.testBit i :=
      beq_iff_eq.mp (List.all_eq_true.mp hc i (List.mem_range.mpr hi))
    have hind := ih (fun j hj => hIndices j (List.mem_cons_of_mem _ hj))
    by_cases ht : t.testBit i = true
    · simpa [required, ht, hspec, List.mem_cons, hind] using
        (show v.testBit i = true ∧ (required is t).testBit v = true ↔
          v.testBit i = true ∧ ∀ j ∈ is, t.testBit j = true → v.testBit j = true by rw [hind])
    · simpa [required, ht, List.mem_cons] using hind

lemma sub_spec {t v : ℕ} (ht : t < 8192) :
    Sub t v ↔ ∀ i ∈ List.range 13, t.testBit i = true → v.testBit i = true := by
  constructor
  · intro hs i hi hbit
    have he := congrArg (fun w : ℕ => w.testBit i) hs
    simpa [Nat.testBit_and, hbit] using he
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 13
    · by_cases hbit : t.testBit i = true
      · simp [Nat.testBit_and, hbit, h i (List.mem_range.mpr hi) hbit]
      · simp [Nat.testBit_and, Bool.eq_false_of_not_eq_true hbit]
    · have hí : 13 ≤ i := by omega
      have hp : 2^13 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) hí
      have hz := Nat.testBit_lt_two_pow (ht.trans_le hp)
      simp [Nat.testBit_and, hz]

def bounded : Row → Bool
  | .triple t h _ => decide (t < 8192 ∧ h < 8192)
  | .explicit _ => true

lemma rowBits_spec (r : Row) {v : ℕ} (hv : v < 8192) (hc : coordOk v = true)
    (hbound : bounded r = true) : (rowBits r).testBit v = accepts r v := by
  cases r with
  | explicit xs =>
    apply Bool.eq_iff_iff.mpr
    simpa [rowBits, accepts] using explicitBits_spec xs v
  | triple t h e =>
    have hR : t < 8192 ∧ h < 8192 := of_decide_eq_true hbound
    have require (w : ℕ) (hw : w < 8192) :
        (required (List.range 13) w).testBit v = decide (Sub w v) := by
      apply Bool.eq_iff_iff.mpr
      rw [required_spec hv hc _ (fun _ hi => List.mem_range.mp hi), decide_eq_true_eq, sub_spec hw]
    simp [rowBits, accepts, Nat.testBit_xor, Nat.testBit_two_pow, full_spec hv, require t hR.1,
      require h hR.2, eq_comm]

end BitmapRows

namespace CoordProof

def gen : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i =>
    if i = n then (2 ^ (2^n) - 1) <<< (2^n)
    else gen n i ||| ((gen n i) <<< (2^n))

lemma gen_lt (n i : ℕ) : gen n i < 2 ^ (2^n) := by
  induction n with
  | zero => simp [gen]
  | succ n ih =>
    have hp : 0 < 2^(2^n) := Nat.two_pow_pos _
    have hshift (p : ℕ) (h : p < 2^(2^n)) : p <<< (2^n) < 2^(2^n + 2^n) := by
      rw [Nat.shiftLeft_eq, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right h hp
    have hdbl : 2^(n+1) = 2^n + 2^n := by rw [pow_succ, Nat.mul_two]
    simp only [gen, hdbl]
    split
    · exact hshift _ (by omega)
    · apply Nat.or_lt_two_pow
      · exact ih.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _))
      · exact hshift _ ih

lemma spec (n i v : ℕ) (hi : i < n) (hv : v < 2^n) :
    (gen n i).testBit v = v.testBit i := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    have hdbl : 2^(n+1) = 2^n + 2^n := by rw [pow_succ, Nat.mul_two]
    rw [hdbl] at hv
    by_cases hlo : v < 2^n
    · have hnot : ¬ 2^n ≤ v := by omega
      by_cases hin : i = n
      · subst i
        simp [gen, Nat.testBit_shiftLeft, hnot, Nat.testBit_lt_two_pow hlo]
      · have hprev := ih v (by omega) hlo
        simp [gen, hin, Nat.testBit_shiftLeft, hnot, hprev]
    · have hhi : 2^n ≤ v := by omega
      let u := v - 2^n
      have hu : u < 2^n := by dsimp [u]; omega
      have he : v = 2^n + u := by dsimp [u]; omega
      by_cases hin : i = n
      · subst i
        rw [he]
        simp [gen, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hu,
          Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hu]
      · have hin' : i < n := by omega
        have hz : (gen n i).testBit v = false :=
          Nat.testBit_lt_two_pow ((gen_lt n i).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hhi))
        simp only [gen, if_neg hin, Nat.testBit_or, hz, Bool.false_or, Nat.testBit_shiftLeft]
        have hprev := ih u hin' hu
        have hright : v.testBit i = u.testBit i := he ▸ Nat.testBit_two_pow_add_gt hin' u
        simpa [hhi, u] using hprev.trans hright.symm

set_option maxRecDepth 8192 in
lemma literal : ∀ i ∈ List.range 13, DataThirteen.coordinate i = gen 13 i := by decide +kernel

lemma coord_all {v : ℕ} (hv : v < 8192) : BitmapRows.coordOk v = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply beq_iff_eq.mpr
  rw [literal i hi]
  exact spec 13 i v (List.mem_range.mp hi) hv

end CoordProof

namespace FastRows

open MaskRows DataThirteen

def check : Row → Bool
  | .triple t h _ => apCodes.all (fun m => !decide (Sub t m) || decide (Sub h m))
  | .explicit xs => xs.all (fun x => xs.all (fun y => x == y || !(apFlag.testBit (x &&& y))))

set_option maxRecDepth 8192 in
lemma flags : (apCodes.all (fun m => apFlag.testBit m)) = true := by rfl

lemma sound (r : Row) (h : check r = true) : valid apCodes r = true := by
  cases r with
  | triple t hull e =>
    apply decide_eq_true
    intro m hm htm
    have hs := List.all_eq_true.mp h m hm
    by_contra hn
    simp [htm, hn] at hs
  | explicit xs =>
    apply decide_eq_true
    intro x hx y hy hxy hm
    have hrow := List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy
    have hflag := List.all_eq_true.mp flags (x &&& y) hm
    simp [hxy, hflag] at hrow

end FastRows

end Erdos272

-- The kernel checks the full cover and the cost of each packet below.
namespace Erdos272.Centered

inductive Packet where
  | triple (required hull representative : ℕ)
  | group (head : ℕ) (others : List ℕ)

def packets : ℕ → List Packet
  | 1 => [
      .triple 7 7 7, .triple 11 15 8191, .triple 13 15 15,
      .triple 19 31 4095, .triple 21 21 21, .triple 25 31 31,
      .triple 35 63 2047, .triple 37 63 1023, .triple 41 63 511,
      .triple 49 63 63, .triple 67 127 255, .triple 69 85 127,
      .triple 73 73 73, .triple 81 85 85, .triple 97 127 0,
      .triple 131 255 0, .triple 133 255 0, .triple 137 255 0,
      .triple 145 255 0, .triple 161 255 0, .triple 193 255 0,
      .triple 259 511 0, .triple 261 341 5461, .triple 265 511 0,
      .triple 273 273 273, .triple 289 511 0, .triple 321 341 341,
      .triple 385 511 0, .triple 515 1023 0, .triple 517 1023 0,
      .triple 521 585 4681, .triple 529 1023 0, .triple 545 1023 0,
      .triple 577 585 585, .triple 641 1023 0, .triple 769 1023 0,
      .triple 1027 2047 0, .triple 1029 1365 1365, .triple 1033 2047 0,
      .triple 1041 1365 0, .triple 1057 1057 1057, .triple 1089 1365 0,
      .triple 1153 2047 0, .triple 1281 1365 0, .triple 1537 2047 0,
      .triple 2051 4095 0, .triple 2053 4095 0, .triple 2057 4095 0,
      .triple 2065 4095 0, .triple 2081 4095 0, .triple 2113 4095 0,
      .triple 2177 4095 0, .triple 2305 4095 0, .triple 2561 4095 0,
      .triple 3073 4095 0, .triple 4099 8191 0, .triple 4101 5461 0,
      .triple 4105 4681 0, .triple 4113 4369 4369, .triple 4129 8191 0,
      .triple 4161 4161 4161, .triple 4225 8191 0, .triple 4353 4369 0,
      .triple 4609 4681 0, .triple 5121 5461 0, .triple 6145 8191 0,
      .group 1 [3, 5, 9, 17, 33, 65, 129, 257, 513, 1025, 2049, 4097]]
  | 2 => [
      .triple 7 7 7, .triple 11 15 15, .triple 14 14 14,
      .triple 19 31 8191, .triple 22 30 31, .triple 26 30 30,
      .triple 35 63 63, .triple 38 62 8190, .triple 42 42 42,
      .triple 50 62 62, .triple 67 127 4095, .triple 70 126 2047,
      .triple 74 126 4094, .triple 82 126 127, .triple 98 126 126,
      .triple 131 255 1023, .triple 134 254 254, .triple 138 170 2046,
      .triple 146 146 146, .triple 162 170 170, .triple 194 254 255,
      .triple 259 511 511, .triple 262 510 1022, .triple 266 510 510,
      .triple 274 510 0, .triple 290 510 0, .triple 322 510 0,
      .triple 386 510 0, .triple 515 1023 0, .triple 518 1022 0,
      .triple 522 682 2730, .triple 530 1022 0, .triple 546 546 546,
      .triple 578 1022 0, .triple 642 682 682, .triple 770 1022 0,
      .triple 1027 2047 0, .triple 1030 2046 0, .triple 1034 2046 0,
      .triple 1042 1170 1170, .triple 1058 2046 0, .triple 1090 2046 0,
      .triple 1154 1170 0, .triple 1282 2046 0, .triple 1538 2046 0,
      .triple 2051 4095 0, .triple 2054 4094 0, .triple 2058 2730 0,
      .triple 2066 4094 0, .triple 2082 2730 0, .triple 2114 2114 2114,
      .triple 2178 2730 0, .triple 2306 4094 0, .triple 2562 2730 0,
      .triple 3074 4094 0, .triple 4099 8191 0, .triple 4102 8190 0,
      .triple 4106 8190 0, .triple 4114 8190 0, .triple 4130 8190 0,
      .triple 4162 8190 0, .triple 4226 8190 0, .triple 4354 8190 0,
      .triple 4610 8190 0, .triple 5122 8190 0, .triple 6146 8190 0,
      .group 2 [3, 6, 10, 18, 34, 66, 130, 258, 514, 1026, 2050, 4098]]
  | 3 => [
      .triple 7 7 7, .triple 13 15 15, .triple 14 14 14,
      .triple 21 21 21, .triple 22 30 30, .triple 28 28 28,
      .triple 37 63 8191, .triple 38 62 63, .triple 44 60 62,
      .triple 52 60 60, .triple 69 85 85, .triple 70 126 127,
      .triple 76 124 126, .triple 84 84 84, .triple 100 124 124,
      .triple 133 255 511, .triple 134 254 8190, .triple 140 252 255,
      .triple 148 252 8188, .triple 164 252 254, .triple 196 252 252,
      .triple 261 341 4095, .triple 262 510 510, .triple 268 508 4094,
      .triple 276 340 341, .triple 292 292 292, .triple 324 340 340,
      .triple 388 508 508, .triple 517 1023 2047, .triple 518 1022 2046,
      .triple 524 1020 1022, .triple 532 1020 4092, .triple 548 1020 1023,
      .triple 580 1020 1020, .triple 644 1020 2044, .triple 772 1020 0,
      .triple 1029 1365 5461, .triple 1030 2046 0, .triple 1036 2044 0,
      .triple 1044 1364 1365, .triple 1060 2044 0, .triple 1092 1092 1092,
      .triple 1156 2044 0, .triple 1284 1364 1364, .triple 1540 2044 0,
      .triple 2053 4095 0, .triple 2054 4094 0, .triple 2060 4092 0,
      .triple 2068 4092 0, .triple 2084 2340 2340, .triple 2116 4092 0,
      .triple 2180 4092 0, .triple 2308 2340 0, .triple 2564 4092 0,
      .triple 3076 4092 0, .triple 4101 5461 0, .triple 4102 8190 0,
      .triple 4108 8188 0, .triple 4116 5460 5460, .triple 4132 8188 0,
      .triple 4164 5460 0, .triple 4228 4228 4228, .triple 4356 5460 0,
      .triple 4612 8188 0, .triple 5124 5460 0, .triple 6148 8188 0,
      .group 31 [5, 6, 12], .group 4 [20, 36, 68, 132, 260, 516, 1028, 2052, 4100]]
  | 4 => [
      .triple 11 15 8191, .triple 13 15 15, .triple 14 14 14,
      .triple 25 31 31, .triple 26 30 30, .triple 28 28 28,
      .triple 41 63 63, .triple 42 42 42, .triple 44 60 60,
      .triple 56 56 56, .triple 73 73 73, .triple 74 126 127,
      .triple 76 124 126, .triple 88 120 124, .triple 104 120 120,
      .triple 137 255 255, .triple 138 170 170, .triple 140 252 254,
      .triple 152 248 252, .triple 168 168 168, .triple 200 248 248,
      .triple 265 511 511, .triple 266 510 8190, .triple 268 508 2047,
      .triple 280 504 8188, .triple 296 504 510, .triple 328 504 508,
      .triple 392 504 504, .triple 521 585 585, .triple 522 682 1022,
      .triple 524 1020 1023, .triple 536 1016 1016, .triple 552 680 682,
      .triple 584 584 584, .triple 648 680 680, .triple 776 1016 1020,
      .triple 1033 2047 4095, .triple 1034 2046 2046, .triple 1036 2044 4092,
      .triple 1048 2040 8184, .triple 1064 2040 4094, .triple 1096 2040 2044,
      .triple 1160 2040 4088, .triple 1288 2040 2040, .triple 1544 2040 0,
      .triple 2057 4095 0, .triple 2058 2730 2730, .triple 2060 4092 0,
      .triple 2072 4088 0, .triple 2088 2728 2728, .triple 2120 4088 0,
      .triple 2184 2184 2184, .triple 2312 4088 0, .triple 2568 2728 0,
      .triple 3080 4088 0, .triple 4105 4681 4681, .triple 4106 8190 0,
      .triple 4108 8188 0, .triple 4120 8184 0, .triple 4136 8184 0,
      .triple 4168 4680 4680, .triple 4232 8184 0, .triple 4360 8184 0,
      .triple 4616 4680 0, .triple 5128 8184 0, .triple 6152 8184 0,
      .group 62 [10, 12, 24], .group 8 [9, 40, 72, 136, 264, 520, 1032, 2056, 4104]]
  | 5 => [
      .triple 19 31 511, .triple 21 21 21, .triple 22 30 31,
      .triple 25 31 127, .triple 26 30 30, .triple 28 28 28,
      .triple 49 63 63, .triple 50 62 62, .triple 52 60 60,
      .triple 56 56 56, .triple 81 85 85, .triple 82 126 126,
      .triple 84 84 84, .triple 88 120 120, .triple 112 112 112,
      .triple 145 255 255, .triple 146 146 146, .triple 148 252 254,
      .triple 152 248 252, .triple 176 240 248, .triple 208 240 240,
      .triple 273 273 273, .triple 274 510 510, .triple 276 340 340,
      .triple 280 504 508, .triple 304 496 504, .triple 336 336 336,
      .triple 400 496 496, .triple 529 1023 8191, .triple 530 1022 1023,
      .triple 532 1020 8190, .triple 536 1016 1022, .triple 560 1008 2044,
      .triple 592 1008 1020, .triple 656 1008 1016, .triple 784 1008 1008,
      .triple 1041 1365 1365, .triple 1042 1170 1170, .triple 1044 1364 2046,
      .triple 1048 2040 2047, .triple 1072 2032 2032, .triple 1104 1360 1364,
      .triple 1168 1168 1168, .triple 1296 1360 1360, .triple 1552 2032 2040,
      .triple 2065 4095 4095, .triple 2066 4094 4094, .triple 2068 4092 8188,
      .triple 2072 4088 4092, .triple 2096 4080 8184, .triple 2128 4080 4088,
      .triple 2192 4080 8176, .triple 2320 4080 4080, .triple 2576 4080 0,
      .triple 3088 4080 0, .triple 4113 4369 4369, .triple 4114 8190 0,
      .triple 4116 5460 5461, .triple 4120 8184 0, .triple 4144 8176 0,
      .triple 4176 5456 5460, .triple 4240 8176 0, .triple 4368 4368 4368,
      .triple 4624 8176 0, .triple 5136 5456 5456, .triple 6160 8176 0,
      .group 124 [20, 24, 48], .group 341 [17, 80, 272], .group 16 [18, 144, 528, 1040, 2064, 4112]]
  | 6 => [
      .triple 35 63 8191, .triple 37 63 4095, .triple 38 62 1022,
      .triple 41 63 2047, .triple 42 42 42, .triple 44 60 254,
      .triple 49 63 63, .triple 50 62 62, .triple 52 60 60,
      .triple 56 56 56, .triple 97 127 127, .triple 98 126 126,
      .triple 100 124 124, .triple 104 120 120, .triple 112 112 112,
      .triple 161 255 255, .triple 162 170 170, .triple 164 252 252,
      .triple 168 168 168, .triple 176 240 240, .triple 224 224 224,
      .triple 289 511 511, .triple 290 510 510, .triple 292 292 292,
      .triple 296 504 508, .triple 304 496 504, .triple 352 480 496,
      .triple 416 480 480, .triple 545 1023 1023, .triple 546 546 546,
      .triple 548 1020 1020, .triple 552 680 680, .triple 560 1008 1016,
      .triple 608 992 1008, .triple 672 672 672, .triple 800 992 992,
      .triple 1057 1057 1057, .triple 1058 2046 8190, .triple 1060 2044 2046,
      .triple 1064 2040 8188, .triple 1072 2032 4092, .triple 1120 2016 2044,
      .triple 1184 2016 2040, .triple 1312 2016 2032, .triple 1568 2016 2016,
      .triple 2081 4095 0, .triple 2082 2730 2730, .triple 2084 2340 2340,
      .triple 2088 2728 4088, .triple 2096 4080 4094, .triple 2144 4064 4064,
      .triple 2208 2720 2728, .triple 2336 2336 2336, .triple 2592 2720 2720,
      .triple 3104 4064 4080, .triple 4129 8191 0, .triple 4130 8190 0,
      .triple 4132 8188 0, .triple 4136 8184 8184, .triple 4144 8176 8176,
      .triple 4192 8160 8160, .triple 4256 8160 0, .triple 4384 8160 0,
      .triple 4640 8160 0, .triple 5152 8160 0, .triple 6176 8160 0,
      .group 248 [40, 48, 96], .group 682 [34, 160, 544], .group 32 [33, 36, 288, 1056, 2080, 4128]]
  | 7 => [
      .triple 67 127 8191, .triple 69 85 2047, .triple 70 126 1023,
      .triple 73 73 73, .triple 74 126 8190, .triple 76 124 2044,
      .triple 81 85 85, .triple 82 126 127, .triple 84 84 84,
      .triple 88 120 508, .triple 97 127 255, .triple 98 126 126,
      .triple 100 124 124, .triple 104 120 120, .triple 112 112 112,
      .triple 193 255 511, .triple 194 254 254, .triple 196 252 252,
      .triple 200 248 248, .triple 208 240 240, .triple 224 224 224,
      .triple 321 341 341, .triple 322 510 510, .triple 324 340 340,
      .triple 328 504 504, .triple 336 336 336, .triple 352 480 480,
      .triple 448 448 448, .triple 577 585 585, .triple 578 1022 1022,
      .triple 580 1020 1020, .triple 584 584 584, .triple 592 1008 1016,
      .triple 608 992 1008, .triple 704 960 992, .triple 832 960 960,
      .triple 1089 1365 1365, .triple 1090 2046 2046, .triple 1092 1092 1092,
      .triple 1096 2040 2040, .triple 1104 1360 1360, .triple 1120 2016 2032,
      .triple 1216 1984 2016, .triple 1344 1344 1344, .triple 1600 1984 1984,
      .triple 2113 4095 4095, .triple 2114 2114 2114, .triple 2116 4092 4094,
      .triple 2120 4088 8188, .triple 2128 4080 4092, .triple 2144 4064 8184,
      .triple 2240 4032 4088, .triple 2368 4032 4080, .triple 2624 4032 4064,
      .triple 3136 4032 4032, .triple 4161 4161 4161, .triple 4162 8190 0,
      .triple 4164 5460 5461, .triple 4168 4680 4680, .triple 4176 5456 5460,
      .triple 4192 8160 8176, .triple 4288 8128 8160, .triple 4416 5440 5456,
      .triple 4672 4672 4672, .triple 5184 5440 5440, .triple 6208 8128 8128,
      .group 496 [80, 96, 192], .group 1364 [68, 320, 1088], .group 4681 [65, 72, 576],
      .group 64 [66, 2112, 4160]]
  | 8 => [
      .triple 131 255 8191, .triple 133 255 2047, .triple 134 254 1023,
      .triple 137 255 511, .triple 138 170 8190, .triple 140 252 4094,
      .triple 145 255 4095, .triple 146 146 146, .triple 148 252 510,
      .triple 152 248 4088, .triple 161 255 255, .triple 162 170 170,
      .triple 164 252 2046, .triple 168 168 168, .triple 176 240 1016,
      .triple 193 255 0, .triple 194 254 254, .triple 196 252 252,
      .triple 200 248 248, .triple 208 240 240, .triple 224 224 224,
      .triple 385 511 0, .triple 386 510 1022, .triple 388 508 508,
      .triple 392 504 504, .triple 400 496 496, .triple 416 480 480,
      .triple 448 448 448, .triple 641 1023 0, .triple 642 682 682,
      .triple 644 1020 1020, .triple 648 680 680, .triple 656 1008 1008,
      .triple 672 672 672, .triple 704 960 960, .triple 896 896 896,
      .triple 1153 2047 0, .triple 1154 1170 1170, .triple 1156 2044 2044,
      .triple 1160 2040 2040, .triple 1168 1168 1168, .triple 1184 2016 2032,
      .triple 1216 1984 2016, .triple 1408 1920 1984, .triple 1664 1920 1920,
      .triple 2177 4095 0, .triple 2178 2730 2730, .triple 2180 4092 4092,
      .triple 2184 2184 2184, .triple 2192 4080 4080, .triple 2208 2720 2720,
      .triple 2240 4032 4064, .triple 2432 3968 4032, .triple 2688 2688 2688,
      .triple 3200 3968 3968, .triple 4225 8191 0, .triple 4226 8190 0,
      .triple 4228 4228 4228, .triple 4232 8184 8188, .triple 4240 8176 8184,
      .triple 4256 8160 8176, .triple 4288 8128 8160, .triple 4480 8064 8128,
      .triple 4736 8064 8064, .triple 5248 8064 0, .triple 6272 8064 0,
      .group 992 [160, 192, 384], .group 2728 [136, 640, 2176], .group 128 [129, 130, 132, 144, 1152, 4224]]
  | 9 => [
      .triple 259 511 8191, .triple 261 341 511, .triple 262 510 2047,
      .triple 265 511 4095, .triple 266 510 8190, .triple 268 508 1023,
      .triple 273 273 273, .triple 274 510 4094, .triple 276 340 5461,
      .triple 280 504 8188, .triple 289 511 0, .triple 290 510 1022,
      .triple 292 292 292, .triple 296 504 508, .triple 304 496 8176,
      .triple 321 341 341, .triple 322 510 510, .triple 324 340 340,
      .triple 328 504 4092, .triple 336 336 336, .triple 352 480 2032,
      .triple 385 511 0, .triple 386 510 2046, .triple 388 508 2044,
      .triple 392 504 504, .triple 400 496 496, .triple 416 480 480,
      .triple 448 448 448, .triple 769 1023 0, .triple 770 1022 0,
      .triple 772 1020 1020, .triple 776 1016 1016, .triple 784 1008 1008,
      .triple 800 992 992, .triple 832 960 960, .triple 896 896 896,
      .triple 1281 1365 1365, .triple 1282 2046 0, .triple 1284 1364 1364,
      .triple 1288 2040 2040, .triple 1296 1360 1360, .triple 1312 2016 2016,
      .triple 1344 1344 1344, .triple 1408 1920 1920, .triple 1792 1792 1792,
      .triple 2305 4095 0, .triple 2306 4094 0, .triple 2308 2340 2340,
      .triple 2312 4088 4088, .triple 2320 4080 4080, .triple 2336 2336 2336,
      .triple 2368 4032 4064, .triple 2432 3968 4032, .triple 2816 3840 3968,
      .triple 3328 3840 3840, .triple 4353 4369 4369, .triple 4354 8190 0,
      .triple 4356 5460 5460, .triple 4360 8184 8184, .triple 4368 4368 4368,
      .triple 4384 8160 8160, .triple 4416 5440 5440, .triple 4480 8064 8128,
      .triple 4864 7936 8064, .triple 5376 5376 5376, .triple 6400 7936 7936,
      .group 1984 [320, 384, 768], .group 5456 [272, 1280, 4352], .group 256 [257, 258, 260, 264, 288, 2304]]
  | 10 => [
      .triple 515 1023 8191, .triple 517 1023 1023, .triple 518 1022 4095,
      .triple 521 585 2047, .triple 522 682 8190, .triple 524 1020 2046,
      .triple 529 1023 0, .triple 530 1022 4094, .triple 532 1020 1022,
      .triple 536 1016 8188, .triple 545 1023 0, .triple 546 546 546,
      .triple 548 1020 1020, .triple 552 680 4092, .triple 560 1008 2044,
      .triple 577 585 585, .triple 578 1022 0, .triple 580 1020 0,
      .triple 584 584 584, .triple 592 1008 8184, .triple 608 992 1016,
      .triple 641 1023 0, .triple 642 682 682, .triple 644 1020 0,
      .triple 648 680 680, .triple 656 1008 4088, .triple 672 672 672,
      .triple 704 960 4064, .triple 769 1023 0, .triple 770 1022 0,
      .triple 772 1020 0, .triple 776 1016 2040, .triple 784 1008 1008,
      .triple 800 992 992, .triple 832 960 960, .triple 896 896 896,
      .triple 1537 2047 0, .triple 1538 2046 0, .triple 1540 2044 0,
      .triple 1544 2040 0, .triple 1552 2032 2032, .triple 1568 2016 2016,
      .triple 1600 1984 1984, .triple 1664 1920 1920, .triple 1792 1792 1792,
      .triple 2561 4095 0, .triple 2562 2730 2730, .triple 2564 4092 0,
      .triple 2568 2728 2728, .triple 2576 4080 4080, .triple 2592 2720 2720,
      .triple 2624 4032 4032, .triple 2688 2688 2688, .triple 2816 3840 3840,
      .triple 3584 3584 3584, .triple 4609 4681 4681, .triple 4610 8190 0,
      .triple 4612 8188 0, .triple 4616 4680 4680, .triple 4624 8176 8176,
      .triple 4640 8160 8160, .triple 4672 4672 4672, .triple 4736 8064 8128,
      .triple 4864 7936 8064, .triple 5632 7680 7936, .triple 6656 7680 7680,
      .group 3968 [640, 768, 1536], .group 512 [513, 514, 516, 520, 528, 544, 576, 2560, 4608]]
  | 11 => [
      .triple 1027 2047 8191, .triple 1029 1365 4095, .triple 1030 2046 2047,
      .triple 1033 2047 0, .triple 1034 2046 8190, .triple 1036 2044 4094,
      .triple 1041 1365 1365, .triple 1042 1170 2046, .triple 1044 1364 4092,
      .triple 1048 2040 8188, .triple 1057 1057 1057, .triple 1058 2046 0,
      .triple 1060 2044 2044, .triple 1064 2040 8184, .triple 1072 2032 2040,
      .triple 1089 1365 5461, .triple 1090 2046 0, .triple 1092 1092 1092,
      .triple 1096 2040 4088, .triple 1104 1360 4080, .triple 1120 2016 8176,
      .triple 1153 2047 0, .triple 1154 1170 1170, .triple 1156 2044 0,
      .triple 1160 2040 0, .triple 1168 1168 1168, .triple 1184 2016 2032,
      .triple 1216 1984 8160, .triple 1281 1365 0, .triple 1282 2046 0,
      .triple 1284 1364 1364, .triple 1288 2040 0, .triple 1296 1360 1360,
      .triple 1312 2016 4064, .triple 1344 1344 1344, .triple 1408 1920 8128,
      .triple 1537 2047 0, .triple 1538 2046 0, .triple 1540 2044 0,
      .triple 1544 2040 0, .triple 1552 2032 0, .triple 1568 2016 2016,
      .triple 1600 1984 1984, .triple 1664 1920 1920, .triple 1792 1792 1792,
      .triple 3073 4095 0, .triple 3074 4094 0, .triple 3076 4092 0,
      .triple 3080 4088 0, .triple 3088 4080 0, .triple 3104 4064 0,
      .triple 3136 4032 4032, .triple 3200 3968 3968, .triple 3328 3840 3840,
      .triple 3584 3584 3584, .triple 5121 5461 0, .triple 5122 8190 0,
      .triple 5124 5460 5460, .triple 5128 8184 0, .triple 5136 5456 5456,
      .triple 5152 8160 0, .triple 5184 5440 5440, .triple 5248 8064 8064,
      .triple 5376 5376 5376, .triple 5632 7680 7680, .triple 7168 7168 7168,
      .group 7936 [1280, 1536, 3072], .group 1024 [1025, 1026, 1028, 1032, 1040, 1056, 1088, 1152, 5120]]
  | 12 => [
      .triple 2051 4095 8191, .triple 2053 4095 4095, .triple 2054 4094 8190,
      .triple 2057 4095 0, .triple 2058 2730 4094, .triple 2060 4092 8188,
      .triple 2065 4095 0, .triple 2066 4094 0, .triple 2068 4092 4092,
      .triple 2072 4088 8184, .triple 2081 4095 0, .triple 2082 2730 2730,
      .triple 2084 2340 2340, .triple 2088 2728 4088, .triple 2096 4080 8176,
      .triple 2113 4095 0, .triple 2114 2114 2114, .triple 2116 4092 0,
      .triple 2120 4088 0, .triple 2128 4080 4080, .triple 2144 4064 4064,
      .triple 2177 4095 0, .triple 2178 2730 0, .triple 2180 4092 0,
      .triple 2184 2184 2184, .triple 2192 4080 0, .triple 2208 2720 2728,
      .triple 2240 4032 8160, .triple 2305 4095 0, .triple 2306 4094 0,
      .triple 2308 2340 0, .triple 2312 4088 0, .triple 2320 4080 0,
      .triple 2336 2336 2336, .triple 2368 4032 8128, .triple 2432 3968 4032,
      .triple 2561 4095 0, .triple 2562 2730 0, .triple 2564 4092 0,
      .triple 2568 2728 0, .triple 2576 4080 0, .triple 2592 2720 2720,
      .triple 2624 4032 0, .triple 2688 2688 2688, .triple 2816 3840 8064,
      .triple 3073 4095 0, .triple 3074 4094 0, .triple 3076 4092 0,
      .triple 3080 4088 0, .triple 3088 4080 0, .triple 3104 4064 0,
      .triple 3136 4032 0, .triple 3200 3968 3968, .triple 3328 3840 3840,
      .triple 3584 3584 3584, .triple 6145 8191 0, .triple 6146 8190 0,
      .triple 6148 8188 0, .triple 6152 8184 0, .triple 6160 8176 0,
      .triple 6176 8160 0, .triple 6208 8128 0, .triple 6272 8064 0,
      .triple 6400 7936 7936, .triple 6656 7680 7680, .triple 7168 7168 7168,
      .group 2048 [2049, 2050, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3072, 6144]]
  | 13 => [
      .triple 4099 8191 8191, .triple 4101 5461 5461, .triple 4102 8190 8190,
      .triple 4105 4681 4681, .triple 4106 8190 0, .triple 4108 8188 8188,
      .triple 4113 4369 4369, .triple 4114 8190 0, .triple 4116 5460 5460,
      .triple 4120 8184 8184, .triple 4129 8191 0, .triple 4130 8190 0,
      .triple 4132 8188 0, .triple 4136 8184 0, .triple 4144 8176 8176,
      .triple 4161 4161 4161, .triple 4162 8190 0, .triple 4164 5460 0,
      .triple 4168 4680 4680, .triple 4176 5456 5456, .triple 4192 8160 8160,
      .triple 4225 8191 0, .triple 4226 8190 0, .triple 4228 4228 4228,
      .triple 4232 8184 0, .triple 4240 8176 0, .triple 4256 8160 0,
      .triple 4288 8128 8128, .triple 4353 4369 0, .triple 4354 8190 0,
      .triple 4356 5460 0, .triple 4360 8184 0, .triple 4368 4368 4368,
      .triple 4384 8160 0, .triple 4416 5440 5440, .triple 4480 8064 8064,
      .triple 4609 4681 0, .triple 4610 8190 0, .triple 4612 8188 0,
      .triple 4616 4680 0, .triple 4624 8176 0, .triple 4640 8160 0,
      .triple 4672 4672 4672, .triple 4736 8064 0, .triple 4864 7936 7936,
      .triple 5121 5461 0, .triple 5122 8190 0, .triple 5124 5460 0,
      .triple 5128 8184 0, .triple 5136 5456 0, .triple 5152 8160 0,
      .triple 5184 5440 0, .triple 5248 8064 0, .triple 5376 5376 5376,
      .triple 5632 7680 7680, .triple 6145 8191 0, .triple 6146 8190 0,
      .triple 6148 8188 0, .triple 6152 8184 0, .triple 6160 8176 0,
      .triple 6176 8160 0, .triple 6208 8128 0, .triple 6272 8064 0,
      .triple 6400 7936 0, .triple 6656 7680 0, .triple 7168 7168 7168,
      .group 4096 [4097, 4098, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 5120, 6144]]
  | _ => []

end Erdos272.Centered

/-! A certificate for the 13-point instance of Alp Albayrak's degree bound
(https://doi.org/10.5281/zenodo.24780738). The proof here uses a finite
cover of the members containing a fixed center, checked by the Lean kernel.

Each triple class contributes at most one member: if two were present,
their intersection would contain the triple and hence its AP hull.
The exceptional five-term APs each share a group with three pairs.
An avoider of the center rules out simultaneous membership of the whole
group. The same test handles the singleton center with the unused pairs. -/

namespace Erdos272.Centered

open GraphBridge MaskRows BitmapRows DataThirteen Finset OMA.S_arxiv_2607_23004

def bits : Packet → ℕ
  | .triple t h e => rowBits (.triple t h e)
  | .group s xs => explicitBits (s :: xs)

def cost : Packet → ℕ
  | .triple _ _ _ => 1
  | .group _ xs => xs.length

/-- For a group, try every possible trace m of the avoider on its head.
For some pair inside the head the trace would have to be incompatible. -/
def checkPacket (c : ℕ) : Packet → Bool
  | .triple t h e => bounded (.triple t h e) && FastRows.check (.triple t h e)
  | .group s xs => apCodes.all fun m =>
      m.testBit (c - 1) || !decide (Sub m s) ||
      xs.any fun p => decide (Sub p s) && !apFlag.testBit (p &&& m)

def unionBits : List Packet → ℕ
  | [] => 0
  | p :: ps => bits p ||| unionBits ps

def checkCenter (c : ℕ) : Bool :=
  let ps := packets c
  ps.all (checkPacket c) && ((ps.map cost).sum == 78) &&
    ((coordinate (c - 1) &&& unionBits ps) == coordinate (c - 1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked : ∀ c ∈ Icc 1 13, checkCenter c = true := by decide +kernel

variable {c q : ℕ} {V : Finset ℕ}

private lemma group_missing (hq : q.testBit (c - 1) = false)
    (hmeet : ∀ v ∈ V, v &&& q ∈ apCodes)
    {s : ℕ} {xs : List ℕ} (ok : checkPacket c (.group s xs) = true) :
    ¬ (s :: xs).toFinset ⊆ V := by
  intro all
  have hs : s ∈ V := all (by simp)
  have test := List.all_eq_true.mp ok (s &&& q) (hmeet s hs)
  have hm := sub_inter_left s q
  simp only [Nat.testBit_and, hq, Bool.and_false, Bool.false_or, hm,
    decide_true, Bool.not_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at test
  obtain ⟨p, hp, hsub, hbad⟩ := test
  have hpV : p ∈ V := all (by simp [hp])
  have hyes := List.all_eq_true.mp FastRows.flags (p &&& q) (hmeet p hpV)
  change p &&& s = p at hsub
  simp [← Nat.and_assoc, hsub, hyes] at hbad

private lemma packet_bound (cl : CliqueCheck.Clique maskEdge V)
    (pool : V ⊆ range 8192) (hq : q.testBit (c - 1) = false)
    (hmeet : ∀ v ∈ V, v &&& q ∈ apCodes)
    (p : Packet) (ok : checkPacket c p = true) :
    (V.filter (fun v => (bits p).testBit v = true)).card ≤ cost p := by
  cases p with
  | triple t h e =>
    let r := Row.triple t h e
    simp only [checkPacket, Bool.and_eq_true] at ok
    obtain ⟨hb, hc⟩ := ok
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxV, hx'⟩ := mem_filter.mp hx
    obtain ⟨hyV, hy'⟩ := mem_filter.mp hy
    have accepts_of {v : ℕ} (hv : v ∈ V) (hbit : (rowBits r).testBit v = true) :
        accepts r v = true := by
      have hv' := mem_range.mp (pool hv)
      rwa [← rowBits_spec r hv' (CoordProof.coord_all hv') hb]
    by_contra hne
    have bad := independent GeoFacts.covers_aps r (FastRows.sound r hc)
      (accepts_of hxV hx') (accepts_of hyV hy') hne
    exact Bool.noConfusion ((cl x hxV y hyV hne).symm.trans bad)
  | group s xs =>
    let F := V.filter (fun v => (explicitBits (s :: xs)).testBit v = true)
    have hlt : F ⊂ (s :: xs).toFinset := by
      refine ⟨?_, fun h => group_missing hq hmeet ok (h.trans (filter_subset _ _))⟩
      intro v hv
      exact List.mem_toFinset.mpr ((explicitBits_spec _ _).mp (mem_filter.mp hv).2)
    have h := (card_lt_card hlt).trans_le (List.toFinset_card_le (s :: xs))
    exact Nat.le_of_lt_succ h

private lemma cover_bound (cl : CliqueCheck.Clique maskEdge V)
    (pool : V ⊆ range 8192) (hq : q.testBit (c - 1) = false)
    (hmeet : ∀ v ∈ V, v &&& q ∈ apCodes)
    (ps : List Packet) (ok : ps.all (checkPacket c) = true) :
    (V.filter (fun v => (unionBits ps).testBit v = true)).card ≤ (ps.map cost).sum := by
  induction ps with
  | nil => simp [unionBits]
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨hp, hps⟩ := ok
    have h := packet_bound cl pool hq hmeet p hp
    have hu := card_union_le (V.filter (fun v => (bits p).testBit v = true))
      (V.filter (fun v => (unionBits ps).testBit v = true))
    rw [List.map_cons, List.sum_cons]
    refine le_trans (card_le_card ?_) (hu.trans (Nat.add_le_add h (ih hps)))
    intro v hv
    simp only [mem_filter, unionBits, Nat.testBit_or, Bool.or_eq_true] at hv
    exact mem_union.mpr (hv.2.imp (fun ht => mem_filter.mpr ⟨hv.1, ht⟩)
      (fun ht => mem_filter.mpr ⟨hv.1, ht⟩))

/-- Every point in a non-starred arithmetic-intersection family on [13]
occurs in at most 78 members. -/
theorem degree_le_78 {A : Finset (Finset ℕ)} (hA : IsArithInterFamily 13 A)
    (nonstar : ¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) (hc : c ∈ Icc 1 13) :
    (A.filter (fun S => c ∈ S)).card ≤ 78 := by
  obtain ⟨Q, hQ, hcQ⟩ : ∃ Q ∈ A, c ∉ Q := by
    by_contra! h
    exact nonstar ⟨c, h⟩
  let B := A.filter (fun S => c ∈ S)
  have hB := OMA.R_arxiv_2607_23004_R1_H4_R1.hereditary hA (show B ⊆ A from filter_subset _ _)
  obtain ⟨hcB, pool, cl⟩ := encode_family hB
  have qdom := mem_powerset.mp (hA.1 hQ)
  have hq : (mask Q).testBit (c - 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hbit
    obtain ⟨x, hx, he⟩ := (mask_testBit _ _).mp hbit
    have hx1 := (mem_Icc.mp (qdom hx)).1
    have hc1 := (mem_Icc.mp hc).1
    exact hcQ ((show x = c by omega) ▸ hx)
  have hmeet : ∀ v ∈ B.image mask, v &&& mask Q ∈ apCodes := by
    intro v hv
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hv
    obtain ⟨hsA, hcs⟩ := mem_filter.mp hs
    have hi := hA.2 S hsA Q hQ (by rintro rfl; contradiction)
    exact GeoFacts.covers_aps _ (of_decide_eq_true
      (compatible_maskEdge (mem_powerset.mp (hA.1 hsA)) qdom hi))
  have check := checked c hc
  simp only [checkCenter, Bool.and_eq_true, beq_iff_eq] at check
  obtain ⟨⟨ok, budget⟩, covered⟩ := check
  have hbound := cover_bound cl pool hq hmeet (packets c) ok
  rw [budget, filter_true_of_mem, hcB] at hbound
  · exact hbound
  · intro v hv
    have hcoord : (coordinate (c - 1)).testBit v = true := by
      have hi : c - 1 ∈ List.range 13 := List.mem_range.mpr (by have := mem_Icc.mp hc; omega)
      rw [CoordProof.literal _ hi, CoordProof.spec 13 _ v (List.mem_range.mp hi)
        (mem_range.mp (pool hv))]
      obtain ⟨S, hs, rfl⟩ := mem_image.mp hv
      exact (mask_testBit _ _).mpr ⟨c, (mem_filter.mp hs).2, rfl⟩
    have he := congrArg (fun m : ℕ => m.testBit v) covered
    simpa [Nat.testBit_and, hcoord] using he

end Erdos272.Centered

theorem OMA.solution : OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R3.H1 := by
  intro A hA nonstar c hc
  exact Erdos272.Centered.degree_le_78 hA nonstar hc
