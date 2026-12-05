import SparsePartition.ThreeBasic
import SparsePartition.FiberColoring

namespace SparsePartition

/-- Supports of all exactly three-sparse signals consistent with the observation. -/
noncomputable abbrev threeCandidates {d : ℕ} (A : Matrix (Fin 4) (Fin d) ℝ) (y : Fin 4 → ℝ) :
    Finset (Finset (Fin d)) := candidateSupports 3 A y

theorem mem_threeCandidates {d : ℕ} {A : Matrix (Fin 4) (Fin d) ℝ} {y : Fin 4 → ℝ}
    {S : Finset (Fin d)} : S ∈ threeCandidates A y ↔
    ∃ x : Fin d → ℝ, (supportFin x).card = 3 ∧ A.mulVec x = y ∧ supportFin x = S :=
  mem_candidateSupports

private abbrev Family (d : ℕ) := Finset (Finset (Fin d))

-- A vertex is shared precisely when some two-element subfamily contains it in both edges.
private noncomputable def shared {d : ℕ} (F : Family d) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun i => ∃ P ∈ F.powersetCard 2, ∀ S ∈ P, i ∈ S

private theorem mem_shared {d : ℕ} {F : Family d} {i : Fin d} :
    i ∈ shared F ↔ ∃ P ∈ F.powersetCard 2, ∀ S ∈ P, i ∈ S := by
  classical
  simp [shared]

private theorem shared_of_two {d : ℕ} {F : Family d} {S T : Finset (Fin d)} {i : Fin d}
    (hS : S ∈ F) (hT : T ∈ F) (hne : S ≠ T) (hi : i ∈ S) (hj : i ∈ T) : i ∈ shared F := by
  classical
  apply mem_shared.mpr
  refine ⟨{S,T}, Finset.mem_powersetCard.mpr ⟨?_, by simp [hne]⟩, ?_⟩
  · intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl <;> assumption
  · intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl <;> assumption

private theorem pair_common_unique {d : ℕ} {F : Family d}
    (hinter : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card ≤ 1)
    {P : Family d} (hP : P ∈ F.powersetCard 2) {i j : Fin d}
    (hi : ∀ S ∈ P, i ∈ S) (hj : ∀ S ∈ P, j ∈ S) : i = j := by
  classical
  obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hP
  obtain ⟨S, T, hst, rfl⟩ := Finset.card_eq_two.mp hc
  have hs : S ∈ ({S,T} : Family d) := by simp
  have ht : T ∈ ({S,T} : Family d) := by simp
  apply Finset.card_le_one_iff.mp (hinter S (hsub hs) T (hsub ht) hst)
  · exact Finset.mem_inter.mpr ⟨hi S hs, hi T ht⟩
  · exact Finset.mem_inter.mpr ⟨hj S hs, hj T ht⟩

private theorem shared_card_le_three {d : ℕ} (F : Family d)
    (hfour : ∀ S : Fin 4 ↪ Finset (Fin d), (∀ i, S i ∈ F) → ∃ v, ∀ i, v ∈ S i)
    (hinter : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card ≤ 1) :
    (shared F).card ≤ 3 := by
  classical
  by_cases hsmall : F.card ≤ 3
  · -- Two different shared vertices cannot be witnessed by the same pair of edges.
    have witnesses (i : shared F) := mem_shared.mp i.property
    choose P hP hi using witnesses
    let f (i : shared F) : ↥(F.powersetCard 2) := ⟨P i, hP i⟩
    have hinj : Function.Injective f := by
      intro i j he
      apply Subtype.ext
      have h : P i = P j := congrArg Subtype.val he
      exact pair_common_unique hinter (hP j) (h ▸ hi i) (hi j)
    have hbound := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_coe, Finset.card_powersetCard] at hbound
    exact hbound.trans (show F.card.choose 2 ≤ 3 from Nat.choose_le_choose 2 hsmall)
  · -- Extend two witnessing pairs to four edges. Their common vertex is the unique
    -- common vertex of each witnessing pair, so all shared vertices coincide.
    suffices (shared F).card ≤ 1 by omega
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    obtain ⟨P, hp, hip⟩ := mem_shared.mp hi
    obtain ⟨Q, hq, hjq⟩ := mem_shared.mp hj
    obtain ⟨hpF, hpc⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨hqF, hqc⟩ := Finset.mem_powersetCard.mp hq
    have hu : (P ∪ Q).card ≤ 4 := by simpa [hpc,hqc] using Finset.card_union_le P Q
    obtain ⟨W, hsub, hWF, hWc⟩ := Finset.exists_subsuperset_card_eq
      (Finset.union_subset hpF hqF) hu (by omega : 4 ≤ F.card)
    let e : Fin 4 ≃ W := Fintype.equivOfCardEq (by simp [hWc])
    let edges : Fin 4 ↪ Finset (Fin d) := e.toEmbedding.trans (Function.Embedding.subtype _)
    obtain ⟨v, hv⟩ := hfour edges (fun t => hWF (e t).property)
    have hw (S) (hS : S ∈ W) : v ∈ S := by
      obtain ⟨t, he⟩ := e.surjective ⟨S, hS⟩
      have he' : edges t = S := congrArg Subtype.val he
      simpa only [he'] using hv t
    have hi' : i = v := pair_common_unique hinter hp hip fun S hS =>
      hw S (hsub (Finset.mem_union_left _ hS))
    have hj' : j = v := pair_common_unique hinter hq hjq fun S hS =>
      hw S (hsub (Finset.mem_union_right _ hS))
    exact hi'.trans hj'.symm

/-- A triple can be bijectively colored while preserving the prescribed distinct
colors of its shared vertices. -/
private theorem extend_colors {d : ℕ} (S R : Finset (Fin d)) (hS : S.card = 3)
    (tag : R ↪ Fin 3) : ∃ e : S ≃ Fin 3, ∀ (v : S) (h : v.val ∈ R),
      e v = tag ⟨v.val,h⟩ := by
  classical
  let plain : S ≃ Fin 3 := Fintype.equivOfCardEq (by simp [hS])
  let f (v : ↥(S ∩ R : Finset (Fin d))) := plain ⟨v.val,(Finset.mem_inter.mp v.property).1⟩
  let g (v : ↥(S ∩ R : Finset (Fin d))) := tag ⟨v.val,(Finset.mem_inter.mp v.property).2⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (congrArg (fun i : S => i.val) (plain.injective h))
  have hg : Function.Injective g := by
    intro a b h
    exact Subtype.ext (congrArg (fun i : R => i.val) (tag.injective h))
  obtain ⟨perm, hp⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨plain.trans perm, fun v h => hp ⟨v.val, Finset.mem_inter.mpr ⟨v.property,h⟩⟩⟩

/-- In a linear family of triples, if every four distinct edges intersect,
one coloring splits every edge into all three colors. -/
theorem three_color_family {d : ℕ} (F : Finset (Finset (Fin d)))
    (hcard : ∀ S ∈ F, S.card = 3)
    (hfour : ∀ S : Fin 4 ↪ Finset (Fin d), (∀ i, S i ∈ F) → ∃ v, ∀ i, v ∈ S i)
    (hinter : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card ≤ 1) :
    ∃ c : Fin d → Fin 3, ∀ (S : F), Function.Bijective (fun i : S.val => c i.val) := by
  classical
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using shared_card_le_three F hfour hinter : Fintype.card (shared F) ≤ Fintype.card (Fin 3))
  have local_colors (S : F) := extend_colors S.val (shared F) (hcard S.val S.property) tag
  choose e he using local_colors
  let c (i : Fin d) : Fin 3 :=
    if h : ∃ S : F, i ∈ S.val then e (Classical.choose h) ⟨i,Classical.choose_spec h⟩ else 0
  refine ⟨c, ?_⟩
  intro S
  have agree (i : S.val) : c i.val = e S i := by
    have hi : ∃ T : F, i.val ∈ T.val := ⟨S,i.property⟩
    simp only [c, dif_pos hi]
    let T := Classical.choose hi
    have hiT : i.val ∈ T.val := Classical.choose_spec hi
    by_cases hST : T = S
    · have eq_of_edge (U : F) (hu : i.val ∈ U.val) (eq : U = S) : e U ⟨i.val,hu⟩ = e S i := by
        subst U
        rfl
      exact eq_of_edge T hiT hST
    · have shared' := shared_of_two T.property S.property (fun h => hST (Subtype.ext h)) hiT i.property
      exact (he T ⟨i.val,hiT⟩ shared').trans (he S i shared').symm
  have hfun : (fun i : S.val => c i.val) = e S := funext agree
  rw [hfun]
  exact (e S).bijective

/-- Turn simultaneous rainbow colorings of candidate supports into one
decoder that depends only on the observed vector. -/
theorem three_feasible_of_candidates {d : ℕ} (A : Matrix (Fin 4) (Fin d) ℝ)
    (hfour : ∀ y (S : Fin 4 ↪ Finset (Fin d)),
      (∀ i, S i ∈ threeCandidates A y) → ∃ v, ∀ i, v ∈ S i)
    (hinter : ∀ (y : Fin 4 → ℝ) (S : Finset (Fin d)), S ∈ threeCandidates A y → ∀ T ∈ threeCandidates A y,
      S ≠ T → (S ∩ T).card ≤ 1) : ThreeGroupsFeasible d 4 := by
  classical
  have good (y : Fin 4 → ℝ) := three_color_family (threeCandidates A y)
    (fun S hS => by
      obtain ⟨x,hc,_,rfl⟩ := mem_threeCandidates.mp hS
      exact hc) (hfour y) (hinter y)
  choose c hc using good
  refine ⟨A,c,?_⟩
  intro x hx b
  let y := A.mulVec x
  have hS : supportFin x ∈ threeCandidates A y := mem_threeCandidates.mpr ⟨x,hx,rfl,rfl⟩
  obtain ⟨i, hcolor, huniq⟩ := (hc y ⟨supportFin x,hS⟩).existsUnique b
  refine ⟨i.val, ⟨by simpa [supportFin] using i.property, hcolor⟩, ?_⟩
  rintro j ⟨hj,hcj⟩
  have hj' : j ∈ supportFin x := by simpa [supportFin] using hj
  exact congrArg Subtype.val (huniq ⟨j,hj'⟩ hcj)

end SparsePartition
