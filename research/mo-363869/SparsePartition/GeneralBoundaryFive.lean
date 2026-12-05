import SparsePartition.FiberColoring
import SparsePartition.GeneralFiveMatrix

namespace SparsePartition

private abbrev Positions := Fin 10

private def visible : Finset Positions := Finset.univ.filter fun i => i.val < 8

/-- Coordinates that vanish on the eight measured columns. -/
private def mask (S : Finset Positions) := visible \ S

/-- Active coordinates in the two zero columns. -/
private def hidden (S : Finset Positions) := S \ visible

private theorem vis_count : visible.card = 8 := by decide
private theorem invisible_count : visibleᶜ.card = 2 := by decide

private theorem mask_count {S : Finset Positions} (hc : S.card = 5) :
    (mask S).card = 3 + (hidden S).card := by
  have a := Finset.card_sdiff_add_card_inter visible S
  have b := Finset.card_sdiff_add_card_inter S visible
  rw [vis_count, Finset.inter_comm] at a
  rw [hc] at b
  unfold mask hidden
  omega

private theorem hidden_le (S : Finset Positions) : hidden S ⊆ visibleᶜ :=
  fun _ hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2

private theorem visible_agree {S T : Finset Positions} (he : mask S = mask T)
    {j : Positions} (hj : j ∈ visible) : j ∈ S ↔ j ∈ T := by
  have eq : j ∈ mask S ↔ j ∈ mask T := he ▸ Iff.rfl
  simpa [mask, hj] using not_congr eq

/-- For every observation, either both hidden positions can keep separate
labels, or they can be identified. Every support remains injectively labeled. -/
private theorem boundary_projection (F : Finset (Finset Positions))
    (hc : ∀ S ∈ F, S.card = 5)
    (hd : ∀ S ∈ F, ∀ T ∈ F, mask S ≠ mask T → Disjoint (mask S) (mask T)) :
    ∃ f : Positions → Positions, (∀ S ∈ F, Set.InjOn f (↑S)) ∧
      ∀ S ∈ F, ∀ T ∈ F, mask S = mask T → S.image f = T.image f := by
  classical
  have max_hidden (S) : (hidden S).card ≤ 2 := (Finset.card_le_card (hidden_le S)).trans_eq invisible_count
  by_cases big : ∃ S ∈ F, (hidden S).card = 2
  · obtain ⟨B, hB, two⟩ := big
    have size_cases (S) (hS : S ∈ F) : (hidden S).card ≠ 1 := by
      intro hone
      have cb := mask_count (hc B hB)
      have cs := mask_count (hc S hS)
      have hn : mask B ≠ mask S := fun he => by rw [he] at cb; omega
      have lim := Finset.card_le_card (show mask B ∪ mask S ⊆ visible from
        Finset.union_subset Finset.sdiff_subset Finset.sdiff_subset)
      rw [Finset.card_union_of_disjoint (hd B hB S hS hn), vis_count] at lim
      omega
    have classify (S) (hS : S ∈ F) :
        hidden S = if (hidden S).card = 0 then ∅ else visibleᶜ := by
      by_cases h : (hidden S).card = 0
      · simp [Finset.card_eq_zero.mp h]
      · rw [if_neg h]
        apply Finset.eq_of_subset_of_card_le (hidden_le S)
        have ho := size_cases S hS
        rw [invisible_count]
        omega
    refine ⟨id, fun _ _ => Function.injective_id.injOn, ?_⟩
    intro S hS T hT he
    have cs := mask_count (hc S hS)
    have ct := mask_count (hc T hT)
    rw [he] at cs
    have eq_size : (hidden S).card = (hidden T).card := by omega
    have eq_hidden : hidden S = hidden T := by
      calc
        _ = _ := classify S hS
        _ = _ := by rw [eq_size]
        _ = _ := (classify T hT).symm
    simp only [Finset.image_id]
    ext j
    by_cases hj : j ∈ visible
    · exact visible_agree he hj
    · have eq : j ∈ hidden S ↔ j ∈ hidden T := eq_hidden ▸ Iff.rfl
      simpa [hidden, hj] using eq
  · let f (j : Positions) : Positions := if j ∈ visible then j else 8
    have eight : (8 : Positions) ∉ visible := by decide
    have small (S) (hS : S ∈ F) : (hidden S).card ≤ 1 := by
      have hn : (hidden S).card ≠ 2 := fun eq => big ⟨S,hS,eq⟩
      have hi := max_hidden S
      omega
    have inj (S) (hS : S ∈ F) : Set.InjOn f (↑S) := by
      intro i hi j hj he
      by_cases vi : i ∈ visible <;> by_cases vj : j ∈ visible
      · simpa [f,vi,vj] using he
      · have h8 : i = 8 := by simpa [f,vi,vj] using he
        exact (eight (h8 ▸ vi)).elim
      · have h8 : 8 = j := by simpa [f,vi,vj] using he
        exact (eight (h8 ▸ vj)).elim
      · exact Finset.card_le_one_iff.mp (small S hS) (Finset.mem_sdiff.mpr ⟨hi,vi⟩)
          (Finset.mem_sdiff.mpr ⟨hj,vj⟩)
    have push (S) (hS : S ∈ F) (T) (hT : T ∈ F) (he : mask S = mask T) :
        S.image f ⊆ T.image f := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      by_cases vi : i ∈ visible
      · exact Finset.mem_image.mpr ⟨i, (visible_agree he vi).mp hi, rfl⟩
      · have cs := mask_count (hc S hS)
        have ct := mask_count (hc T hT)
        rw [he] at cs
        have hspos := Finset.card_pos.mpr (show (hidden S).Nonempty from ⟨i,Finset.mem_sdiff.mpr ⟨hi,vi⟩⟩)
        obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < (hidden T).card)
        obtain ⟨ht,hvis⟩ := Finset.mem_sdiff.mp hv
        exact Finset.mem_image.mpr ⟨v,ht,by simp [f,vi,hvis]⟩
    exact ⟨f, inj, fun S hS T hT he => Finset.Subset.antisymm (push S hS T hT he)
      (push T hT S hS he.symm)⟩


private theorem projected_list_small (F : Finset (Finset Positions)) (hc : ∀ S ∈ F, S.card = 5)
    (hd : ∀ S ∈ F, ∀ T ∈ F, mask S ≠ mask T → Disjoint (mask S) (mask T))
    (f : Positions → Positions)
    (hp : ∀ S ∈ F, ∀ T ∈ F, mask S = mask T → S.image f = T.image f) :
    (F.image (fun S => S.image f)).card ≤ 2 := by
  classical
  by_contra! hbig
  obtain ⟨t, ht⟩ := Function.Embedding.exists_of_card_le_finset (show
    Fintype.card (Fin 3) ≤ (F.image (fun S => S.image f)).card by
      simp only [Fintype.card_fin]; omega)
  choose S hS he using fun i => Finset.mem_image.mp (ht ⟨i,rfl⟩)
  have dj (i j : Fin 3) (hn : i ≠ j) : Disjoint (mask (S i)) (mask (S j)) := by
    apply hd _ (hS i) _ (hS j)
    intro hmask
    exact hn (t.injective ((he i).symm.trans ((hp _ (hS i) _ (hS j) hmask).trans (he j))))
  have lim := Finset.card_le_card (show
    (mask (S 0) ∪ mask (S 1)) ∪ mask (S 2) ⊆ visible from
    Finset.union_subset (Finset.union_subset Finset.sdiff_subset Finset.sdiff_subset) Finset.sdiff_subset)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dj 0 2 (by decide),dj 1 2 (by decide)⟩),
    Finset.card_union_of_disjoint (dj 0 1 (by decide)), vis_count] at lim
  have h0 := mask_count (hc _ (hS 0))
  have h1 := mask_count (hc _ (hS 1))
  have h2 := mask_count (hc _ (hS 2))
  omega

/-- Seven rows suffice at the exceptional five-sparse boundary of ten coordinates.
Two zero columns carry the uncertainty left by the eight-column measurement line. -/
theorem five_sparse_ten_feasible_seven : SparseGroupsFeasible 5 10 7 := by
  classical
  obtain ⟨A, hA⟩ := exists_five_boundary_matrix
  apply sparse_feasible_iff_fiber_colorable.mpr
  refine ⟨A, fun y => ?_⟩
  let F := candidateSupports 5 A y
  have hc (S) (hS : S ∈ F) : S.card = 5 := by
    obtain ⟨x,hx,_,rfl⟩ := mem_candidateSupports.mp hS
    exact hx
  have hd (S) (hS : S ∈ F) (T) (hT : T ∈ F) (hne : mask S ≠ mask T) :
      Disjoint (mask S) (mask T) := by
    obtain ⟨x,_,hy,rfl⟩ := mem_candidateSupports.mp hS
    obtain ⟨z,_,hz,rfl⟩ := mem_candidateSupports.mp hT
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨hv,hx0⟩ := Finset.mem_sdiff.mp hi
    have hx : x i = 0 := by simpa [supportFin] using hx0
    have hz0 : z i = 0 := by simpa [supportFin] using (Finset.mem_sdiff.mp hj).2
    have rel (j : Positions) (hj : j ∈ visible) := hA x z (hy.trans hz.symm) j
      (show j.val < 8 by simpa [visible] using hj)
    have eq0 := rel i hv
    rw [hx,hz0,sub_self] at eq0
    apply hne
    ext j
    by_cases h : j ∈ visible
    · have he := rel j h
      have eq : x j = z j := by linarith
      simp [mask, supportFin,h,eq]
    · simp [mask,h]
  obtain ⟨f, hinj, hp⟩ := boundary_projection F hc hd
  let G := F.image (fun S => S.image f)
  have gc (T) (hT : T ∈ G) : T.card = 5 := by
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hT
    rw [Finset.card_image_of_injOn (hinj _ hS), hc _ hS]
  obtain ⟨c, hcolor⟩ := color_family_of_card_le_two (by decide : 0 < 5) G gc
    (projected_list_small F hc hd f hp)
  refine ⟨SimpleGraph.Coloring.mk (fun i => c (f i)) ?_⟩
  rintro i j ⟨hne,S,hS,hi,hj⟩ eq
  apply hne
  apply hinj S hS hi hj
  let T := S.image f
  have hT : T ∈ G := Finset.mem_image.mpr ⟨S,hS,rfl⟩
  exact congrArg Subtype.val (hcolor T hT (a₁ := ⟨f i, Finset.mem_image_of_mem f hi⟩)
    (a₂ := ⟨f j, Finset.mem_image_of_mem f hj⟩) eq)

end SparsePartition
