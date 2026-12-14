import OMAReductions.R_arxiv_2607_23004_R1_H4_R1

-- Reduction arxiv-2607.23004.R1.H4.R1.H2.R3 of step arxiv-2607.23004.R1.H4.R1.H2
-- Credit: @ogawa-tdu

/-!
On thirteen points, a non-starred family of size at least 83 would have
at least five members avoiding each point by the degree bound of
Alp Albayrak (https://doi.org/10.5281/zenodo.24780738).
Ten distinct pairs would force a center with at most four avoiders.
This leaves a mixed case with both a cap on pairs and a minimum
number of avoiders at every point.
-/

namespace OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R3

open Finset OMA.S_arxiv_2607_23004

variable {N : ℕ} {A : Finset (Finset ℕ)}

private lemma meet (hA : IsArithInterFamily N A)
    {S T : Finset ℕ} (hs : S ∈ A) (ht : T ∈ A) (hne : S ≠ T) :
    ∃ x ∈ S, x ∈ T := by
  obtain ⟨a, d, k, hk, _, heq⟩ := hA.2 S hs T ht hne
  have ha : a ∈ S ∩ T := by
    rw [heq]
    exact mem_image.mpr ⟨0, mem_range.mpr hk, by simp⟩
  exact ⟨a, mem_inter.mp ha⟩

private lemma pair_at {S : Finset ℕ} {c : ℕ} (h : S.card = 2) (hc : c ∈ S) :
    ∃ x, x ≠ c ∧ S = {c, x} := by
  obtain ⟨x, hx⟩ := card_eq_one.mp (show (S.erase c).card = 1 by
    rw [card_erase_of_mem hc, h])
  have hxc : x ≠ c := (mem_erase.mp (show x ∈ S.erase c by simp [hx])).1
  exact ⟨x, hxc, by rw [← hx, insert_erase hc]⟩

private lemma pair_unique {S : Finset ℕ} {x y : ℕ} (card : S.card = 2)
    (hne : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) : S = {x, y} := by
  exact (eq_of_subset_of_card_le (show ({x,y} : Finset ℕ) ⊆ S by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hx
      · exact (mem_singleton.mp hz).symm ▸ hy)
    (by simp [card, hne])).symm

private lemma forced_leaf (hA : IsArithInterFamily N A)
    {c x : ℕ} (hp : ({c, x} : Finset ℕ) ∈ A)
    {S : Finset ℕ} (hs : S ∈ A) (hc : c ∉ S) : x ∈ S := by
  obtain ⟨y, hy, hys⟩ := meet hA hp hs (by rintro rfl; simp at hc)
  rcases mem_insert.mp hy with rfl | hy
  · exact (hc hys).elim
  · exact (mem_singleton.mp hy) ▸ hys

/-- Four or more two-element members necessarily form a star. -/
lemma common_center (hA : IsArithInterFamily N A)
    (hnum : 4 ≤ (A.filter (fun S => S.card = 2)).card) :
    ∃ c ∈ Icc 1 N, ∀ S ∈ A, S.card = 2 → c ∈ S := by
  let P := A.filter (fun S => S.card = 2)
  obtain ⟨S, hS, T, hT, hne⟩ := one_lt_card.mp (show 1 < P.card from by
    dsimp [P]; omega)
  obtain ⟨hs, cs⟩ := mem_filter.mp hS
  obtain ⟨ht, ct⟩ := mem_filter.mp hT
  obtain ⟨c, hcs, hct⟩ := meet hA hs ht hne
  refine ⟨c, mem_powerset.mp (hA.1 hs) hcs, ?_⟩
  obtain ⟨a, hac, rfl⟩ := pair_at cs hcs
  obtain ⟨b, hbc, rfl⟩ := pair_at ct hct
  have hab : a ≠ b := by rintro rfl; exact hne rfl
  intro U hu cu
  by_contra hcu
  have ua := forced_leaf hA hs hu hcu
  have ub := forced_leaf hA ht hu hcu
  have triangle : P ⊆ ({ {c,a}, {c,b}, {a,b} } : Finset (Finset ℕ)) := by
    intro V hv
    obtain ⟨hvA, cv⟩ := mem_filter.mp hv
    by_cases hcv : c ∈ V
    · obtain ⟨x, hxu, hxv⟩ := meet hA hu hvA (by rintro rfl; contradiction)
      rw [pair_unique cu hab ua ub] at hxu
      simp only [mem_insert, mem_singleton] at hxu
      rcases hxu with rfl | rfl
      · simp [pair_unique cv hac.symm hcv hxv]
      · simp [pair_unique cv hbc.symm hcv hxv]
    · have eq := pair_unique cv hab (forced_leaf hA hs hvA hcv) (forced_leaf hA ht hvA hcv)
      simp [eq]
  have bound : P.card ≤ 3 := by
    apply (card_le_card triangle).trans
    apply (card_insert_le _ _).trans
    have h := card_insert_le ({c,b} : Finset ℕ) ({{a,b}} : Finset (Finset ℕ))
    rw [card_singleton] at h
    omega
  exact (by change 4 ≤ P.card at hnum; omega)

/-- With d distinct pairs at c, at most N - 1 - d ground points remain optional
in any member avoiding c. -/
lemma avoider_bound (hA : IsArithInterFamily N A)
    {c : ℕ} (hc : c ∈ Icc 1 N) (hcenter : ∀ S ∈ A, S.card = 2 → c ∈ S) :
    (A.filter (fun S => c ∉ S)).card ≤
      2 ^ (N - 1 - (A.filter (fun S => S.card = 2)).card) := by
  let U := (Icc 1 N).erase c
  let L := U.filter (fun x => ({c, x} : Finset ℕ) ∈ A)
  have hLU : L ⊆ U := filter_subset _ _
  have hcount : (A.filter (fun S => S.card = 2)).card ≤ L.card := by
    apply le_trans _ (card_image_le (s := L) (f := fun x => ({c, x} : Finset ℕ)))
    apply card_le_card
    intro S hS
    obtain ⟨hs, cs⟩ := mem_filter.mp hS
    obtain ⟨x, hxc, rfl⟩ := pair_at cs (hcenter S hs cs)
    have hx : x ∈ Icc 1 N := mem_powerset.mp (hA.1 hs) (by simp)
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hxc, hx⟩, hs⟩, rfl⟩
  have forced : ∀ S ∈ A.filter (fun S => c ∉ S), L ⊆ S := by
    intro S hS x hx
    obtain ⟨hs, hcs⟩ := mem_filter.mp hS
    exact forced_leaf hA (mem_filter.mp hx).2 hs hcs
  have cover : A.filter (fun S => c ∉ S) ⊆
      (U \ L).powerset.image (fun T => L ∪ T) := by
    intro S hS
    obtain ⟨hs, hcs⟩ := mem_filter.mp hS
    have hSU : S ⊆ U := by
      intro x hx
      exact mem_erase.mpr ⟨by rintro rfl; contradiction, mem_powerset.mp (hA.1 hs) hx⟩
    refine mem_image.mpr ⟨S \ L, mem_powerset.mpr ?_, union_sdiff_of_subset (forced S hS)⟩
    exact fun x hx => mem_sdiff.mpr ⟨hSU (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  apply (card_le_card cover).trans
  apply card_image_le.trans
  rw [card_powerset, card_sdiff_of_subset hLU]
  have cu : U.card = N - 1 := by simp [U, card_erase_of_mem hc, Nat.card_Icc]
  rw [cu]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hcount _)

/-- The ten-pair case on thirteen points leaves at most four avoiders. -/
lemma ten_pairs (hA : IsArithInterFamily 13 A)
    (hnum : 10 ≤ (A.filter (fun S => S.card = 2)).card) :
    ∃ c ∈ Icc 1 13, (∀ S ∈ A, S.card = 2 → c ∈ S) ∧
      (A.filter (fun S => c ∉ S)).card ≤ 4 := by
  obtain ⟨c, hc, hstar⟩ := common_center hA (by omega)
  refine ⟨c, hc, hstar, (avoider_bound hA hc hstar).trans ?_⟩
  apply le_trans _ (show 2^2 ≤ (4 : ℕ) by decide)
  exact Nat.pow_le_pow_right (by decide) (by omega)

def H1 : Prop :=
  ∀ A : Finset (Finset ℕ), IsArithInterFamily 13 A →
    (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
    ∀ c ∈ Finset.Icc 1 13, (A.filter (fun S => c ∈ S)).card ≤ 78

def H2 : Prop :=
  ∀ A : Finset (Finset ℕ), IsArithInterFamily 13 A →
    (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
    4 ≤ (A.filter (fun S => S.card ≤ 3)).card →
    (A.filter (fun S => S.card = 2)).card ≤ 9 →
    (∀ c ∈ Finset.Icc 1 13, 5 ≤ (A.filter (fun S => c ∉ S)).card) →
    A.card ≤ 82

theorem main : H1 → H2 → OMA.R_arxiv_2607_23004_R1_H4_R1.H2 := by
  intro degree residual A hA nonstar small
  by_contra! big
  have many : ∀ c ∈ Finset.Icc 1 13, 5 ≤ (A.filter (fun S => c ∉ S)).card := by
    intro c hc
    have hd := degree A hA nonstar c hc
    have sum := Finset.card_filter_add_card_filter_not (s := A) (fun S => c ∈ S)
    omega
  have few : (A.filter (fun S => S.card = 2)).card ≤ 9 := by
    by_contra! hp
    obtain ⟨c, hc, _, upper⟩ := ten_pairs hA (by omega)
    exact (many c hc).not_gt (by omega)
  exact big.not_ge (residual A hA nonstar small few many)

end OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R3
