import SparsePartition.PartitionScheme

namespace SparsePartition

/-- Any observation can implement a task exactly when the admissible outputs
have a common element across every observation fiber. -/
theorem exists_decoder_iff_common_output {X Y Z : Type*} (observe : X → Y) (valid : X → Z → Prop) :
    (∃ dec : Y → Z, ∀ x, valid x (dec (observe x))) ↔
      ∀ y, ∃ out, ∀ x, observe x = y → valid x out := by
  constructor
  · rintro ⟨dec, h⟩ y
    exact ⟨dec y, fun x hx => hx ▸ h x⟩
  · intro h
    choose dec good using h
    exact ⟨dec, fun x => good (observe x) x rfl⟩

/-- All supports of exactly k nonzero entries compatible with one observation. -/
noncomputable def candidateSupports {d m : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin d) ℝ)
    (y : Fin m → ℝ) : Finset (Finset (Fin d)) := by
  classical
  exact Finset.univ.filter fun S =>
    ∃ x : Fin d → ℝ, (supportFin x).card = k ∧ A.mulVec x = y ∧ supportFin x = S

theorem mem_candidateSupports {k d m : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {y : Fin m → ℝ}
    {S : Finset (Fin d)} : S ∈ candidateSupports k A y ↔
    ∃ x : Fin d → ℝ, (supportFin x).card = k ∧ A.mulVec x = y ∧ supportFin x = S := by
  classical
  simp [candidateSupports]

/-- Two coordinates conflict if some signal compatible with y activates both of them. -/
def supportConflictGraph {d m : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ) :
    SimpleGraph (Fin d) where
  Adj i j := i ≠ j ∧ ∃ S ∈ candidateSupports k A y, i ∈ S ∧ j ∈ S
  symm := ⟨by rintro i j ⟨hne, S, hS, hi, hj⟩; exact ⟨hne.symm, S, hS, hj, hi⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

/-- A fixed matrix supports an observation-only decoder precisely when the
conflict graph in each fiber can be properly colored with k colors. -/
theorem decoder_exists_iff_fiber_colorable {k d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    (∃ c, SparseDecoder k A c) ↔ ∀ y, (supportConflictGraph k A y).Colorable k := by
  classical
  let valid (x : Fin d → ℝ) (out : Fin d → Fin k) : Prop :=
    (supportFin x).card = k → ∀ b : Fin k, ∃! i, x i ≠ 0 ∧ out i = b
  change (∃ dec : (Fin m → ℝ) → Fin d → Fin k, ∀ x, valid x (dec (A.mulVec x))) ↔ _
  rw [exists_decoder_iff_common_output]
  apply forall_congr'
  intro y
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    rintro i j ⟨hne, S, hS, hi, hj⟩ heq
    obtain ⟨x, hx, hxy, rfl⟩ := mem_candidateSupports.mp hS
    obtain ⟨p, _, unique⟩ := hc x hxy hx (c i)
    apply hne
    exact (unique i ⟨by simpa [supportFin] using hi, rfl⟩).trans
      (unique j ⟨by simpa [supportFin] using hj, heq.symm⟩).symm
  · rintro ⟨c⟩
    refine ⟨fun i => c i, ?_⟩
    intro x hxy hx b
    have hS : supportFin x ∈ candidateSupports k A y := mem_candidateSupports.mpr ⟨x,hx,hxy,rfl⟩
    have bij : Function.Bijective (fun i : supportFin x => c i.val) := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨?_, by simpa using hx⟩
      intro i j he
      apply Subtype.ext
      by_contra hne
      exact c.valid (show (supportConflictGraph k A y).Adj i.val j.val from
        ⟨hne,supportFin x,hS,i.property,j.property⟩) he
    obtain ⟨i, hi, hu⟩ := bij.existsUnique b
    refine ⟨i.val, ⟨by simpa [supportFin] using i.property, hi⟩, ?_⟩
    rintro j ⟨hj, hcolor⟩
    exact congrArg Subtype.val (hu ⟨j, by simpa [supportFin] using hj⟩ hcolor)

/-- The exact combinatorial criterion for the uniform partition problem. -/
theorem sparse_feasible_iff_fiber_colorable {k d m : ℕ} :
    SparseGroupsFeasible k d m ↔
      ∃ A : Matrix (Fin m) (Fin d) ℝ, ∀ y, (supportConflictGraph k A y).Colorable k :=
  exists_congr fun A => decoder_exists_iff_fiber_colorable A

/-- Two equally sized supports can be colored at the same time. The two
bijections to the colors are made to agree on their intersection. -/
private theorem color_pair {k d : ℕ} (hk : 0 < k) (S T : Finset (Fin d))
    (hS : S.card = k) (hT : T.card = k) :
    ∃ c : Fin d → Fin k, Function.Injective (fun i : S => c i.val) ∧
      Function.Injective (fun i : T => c i.val) := by
  classical
  let a : S ≃ Fin k := Fintype.equivOfCardEq (by simpa using hS)
  let b : T ≃ Fin k := Fintype.equivOfCardEq (by simpa using hT)
  let f (i : ↥(S ∩ T : Finset (Fin d))) := b ⟨i.val, (Finset.mem_inter.mp i.property).2⟩
  let g (i : ↥(S ∩ T : Finset (Fin d))) := a ⟨i.val, (Finset.mem_inter.mp i.property).1⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun i : T => i.val) (b.injective h))
  have hg : Function.Injective g := fun _ _ h =>
    Subtype.ext (congrArg (fun i : S => i.val) (a.injective h))
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let c (i : Fin d) : Fin k :=
    if hs : i ∈ S then a ⟨i,hs⟩ else if ht : i ∈ T then p (b ⟨i,ht⟩) else ⟨0,hk⟩
  have ca (i : S) : c i.val = a i := by simp [c, i.property]
  have cb (i : T) : c i.val = p (b i) := by
    by_cases hi : i.val ∈ S
    · simpa only [c, dif_pos hi] using (hp ⟨i.val, Finset.mem_inter.mpr ⟨hi,i.property⟩⟩).symm
    · simp [c, hi, i.property]
  exact ⟨c, fun i j h => a.injective ((ca i).symm.trans (h.trans (ca j))),
    fun i j h => b.injective (p.injective ((cb i).symm.trans (h.trans (cb j))))⟩

/-- A family consisting of at most two equally sized sets has a common
coloring that is one-to-one on every set in the family. -/
theorem color_family_of_card_le_two {k d : ℕ} (hk : 0 < k) (F : Finset (Finset (Fin d)))
    (hcard : ∀ S ∈ F, S.card = k) (hsmall : F.card ≤ 2) :
    ∃ c : Fin d → Fin k, ∀ S ∈ F, Function.Injective (fun i : S => c i.val) := by
  classical
  by_cases empty : F = ∅
  · exact ⟨fun _ => ⟨0,hk⟩, by simp [empty]⟩
  have cover : ∃ S ∈ F, ∃ T ∈ F, ∀ U ∈ F, U = S ∨ U = T := by
    by_cases htwo : F.card = 2
    · obtain ⟨S,T,_,he⟩ := Finset.card_eq_two.mp htwo
      exact ⟨S, by simp [he], T, by simp [he], fun U hU => by simpa [he] using hU⟩
    · obtain ⟨S,hs⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      exact ⟨S,hs,S,hs,fun U hu => Or.inl (Finset.card_le_one_iff.mp (by omega : F.card ≤ 1) hu hs)⟩
  obtain ⟨S, hS, T, hT, covers⟩ := cover
  obtain ⟨c, hs, ht⟩ := color_pair hk S T (hcard S hS) (hcard T hT)
  refine ⟨c, fun U hU => ?_⟩
  rcases covers U hU with rfl | rfl
  · exact hs
  · exact ht

/-- A list of at most two candidate supports in every observation fiber suffices. -/
theorem sparse_feasible_of_pair_list {k d m : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin d) ℝ)
    (h : ∀ x : Fin 3 → Fin d → ℝ, (∀ i, (supportFin (x i)).card = k) →
      (∀ i, A.mulVec (x i) = A.mulVec (x 0)) → ¬ Function.Injective (fun i => supportFin (x i))) :
    SparseGroupsFeasible k d m := by
  classical
  apply sparse_feasible_iff_fiber_colorable.mpr
  refine ⟨A, fun y => ?_⟩
  let F := candidateSupports k A y
  have small : F.card ≤ 2 := by
    by_contra! hlarge
    obtain ⟨t, ht⟩ := Function.Embedding.exists_of_card_le_finset
      (by simp only [Fintype.card_fin]; omega : Fintype.card (Fin 3) ≤ F.card)
    choose x hc hy hs using fun i => mem_candidateSupports.mp (ht ⟨i,rfl⟩)
    exact h x hc (fun i => (hy i).trans (hy 0).symm)
      (fun i j he => t.injective ((hs i).symm.trans (he.trans (hs j))))
  have size (U) (hU : U ∈ F) : U.card = k := by
    obtain ⟨x, hx, _, rfl⟩ := mem_candidateSupports.mp hU
    exact hx
  obtain ⟨c, hc⟩ := color_family_of_card_le_two hk F size small
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  rintro i j ⟨hne, U, hU, hi, hj⟩ he
  exact hne (congrArg Subtype.val (hc U hU (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) he))

end SparsePartition
