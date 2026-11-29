import OMAStatements.S_arxiv_2607_23004

-- Credit: @ogawa-tdu
-- The lower construction is Szabó's. Yang's computation covers N ≤ 12.
-- The first uncomputed base case can be decided by excluding a clique of
-- exactly 83 members. Beyond that base, only successive growth is needed.

namespace OMA.R_arxiv_2607_23004_R1

open OMA.S_arxiv_2607_23004

def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ A : Finset (Finset ℕ), IsArithInterFamily N A ∧
    A.card = N.choose 2 + 1 + (N - 1) / 4

def H2 : Prop :=
  ∀ N : ℕ, 1 ≤ N → N ≤ 12 → ∀ A : Finset (Finset ℕ), IsArithInterFamily N A →
    A.card ≤ N.choose 2 + 1 + (N - 1) / 4

def H3 : Prop :=
  ¬ ∃ A : Finset (Finset ℕ), IsArithInterFamily 13 A ∧ A.card = 83

def H4 : Prop :=
  ∀ N : ℕ, 13 ≤ N → ∀ A : Finset (Finset ℕ), IsArithInterFamily (N + 1) A →
    ∃ B : Finset (Finset ℕ), IsArithInterFamily N B ∧
      A.card + (N - 1) / 4 ≤ B.card + N + N / 4

lemma hereditary {N : ℕ} {A B : Finset (Finset ℕ)}
    (hA : IsArithInterFamily N A) (hBA : B ⊆ A) : IsArithInterFamily N B :=
  ⟨fun _ h => hA.1 (hBA h), fun S hS T hT => hA.2 S (hBA hS) T (hBA hT)⟩

lemma upper_thirteen (no83 : H3) (A : Finset (Finset ℕ))
    (hA : IsArithInterFamily 13 A) : A.card ≤ 82 := by
  by_contra! h
  obtain ⟨B, hBA, hcard⟩ := Finset.exists_subset_card_eq (s := A) (n := 83) h
  exact no83 ⟨B, hereditary hA hBA, hcard⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2607_23004.main := by
  intro lower small no83 growth
  have upper (N : ℕ) : 1 ≤ N → ∀ A : Finset (Finset ℕ), IsArithInterFamily N A →
      A.card ≤ N.choose 2 + 1 + (N - 1) / 4 := by
    induction N with
    | zero => omega
    | succ n ih =>
      intro hpos A hA
      by_cases hs : n + 1 ≤ 12
      · exact small (n + 1) hpos hs A hA
      by_cases he : n + 1 = 13
      · rw [he] at hA ⊢
        exact upper_thirteen no83 A hA
      obtain ⟨B, hB, hstep⟩ := growth n (by omega) A hA
      have hprev := ih (by omega) B hB
      have hchoose : (n + 1).choose 2 = n.choose 1 + n.choose 2 :=
        Nat.choose_succ_succ n 1
      rw [Nat.choose_one_right] at hchoose
      rw [hchoose]
      omega
  intro N hN
  exact ⟨lower N hN, upper N hN⟩

end OMA.R_arxiv_2607_23004_R1
