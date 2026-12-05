import SparsePartition.ThreeSupports
import SparsePartition.PartitionScheme

namespace SparsePartition

private theorem full_length_kernel {m n : ℕ} (hn : n = m + 1) (B : Matrix (Fin m) (Fin n) ℝ)
    (hfull : ∀ f : Fin m ↪ Fin n, Function.Injective (B.submatrix id f).mulVec) :
    ∃ h : Fin n → ℝ, B.mulVec h = 0 ∧ ∀ v, h v ≠ 0 := by
  classical
  have hnker : B.mulVecLin.ker ≠ ⊥ := by
    intro he
    have hd := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    simp at hd
    omega
  obtain ⟨h, hz, hnz⟩ := (Submodule.ne_bot_iff _).mp hnker
  have hk : B.mulVec h = 0 := hz
  have empty : supportFin (0 : Fin n → ℝ) = ∅ := by simp [supportFin]
  have diff : supportFin h ≠ supportFin (0 : Fin n → ℝ) := by
    rw [empty]
    intro hempty
    apply hnz
    funext a
    by_contra ha
    have ha' : a ∈ supportFin h := by simpa [supportFin] using ha
    simp [hempty] at ha'
  have big := full_spark_support_union (by omega) B hfull h 0 (by simpa using hk) diff
  rw [empty, Finset.union_empty] at big
  have hall : supportFin h = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by simp; omega)
  refine ⟨h,hk,fun v => ?_⟩
  have hmem : v ∈ supportFin h := by rw [hall]; simp
  simpa [supportFin] using hmem

/-- Given a full-support dependence on 3p+2 visible coordinates, choose two
points on its line with weights 2p−1 and 2p. -/
private theorem two_visible_signals {p : ℕ} (hp : 3 ≤ p)
    (B : Matrix (Fin (3*p+1)) (Fin (3*p+2)) ℝ)
    (hfull : ∀ f : Fin (3*p+1) ↪ Fin (3*p+2), Function.Injective (B.submatrix id f).mulVec) :
    ∃ u v : Fin (3*p+2) → ℝ, B.mulVec u = B.mulVec v ∧
      (supportFin u).card + 2 = 2*p+1 ∧ (supportFin v).card + 1 = 2*p+1 := by
  classical
  obtain ⟨h, hk, hall⟩ := full_length_kernel (by omega) B hfull
  obtain ⟨D, _, _, hD⟩ := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset (Finset.univ : Finset (Fin (3*p+2)))) (by simp : 0 ≤ p+3)
    (by simp; omega)
  obtain ⟨E, _, hsub, hE⟩ := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset Dᶜ) (by simp : 0 ≤ p+2)
    (by rw [Finset.card_compl,hD,Fintype.card_fin]; omega)
  let u (a : Fin (3*p+2)) : ℝ := if a ∈ D then 0 else if a ∈ E then -h a else h a
  let v := u + h
  have hu : supportFin u = Dᶜ := by
    ext a
    by_cases hd : a ∈ D <;> by_cases he : a ∈ E <;> simp [supportFin,u,hd,he,hall]
  have hv : supportFin v = Eᶜ := by
    ext a
    have hdE (he : a ∈ E) := Finset.mem_compl.mp (hsub he)
    by_cases hd : a ∈ D
    · have he : a ∉ E := fun h => hdE h hd
      simp [supportFin,v,u,hd,he,hall]
    · by_cases he : a ∈ E
      · simp [supportFin,v,u,hd,he]
      · have twice : h a + h a ≠ 0 := by intro hz; apply hall a; linarith
        simp [supportFin,v,u,hd,he,twice]
  refine ⟨u,v,by simp [v,Matrix.mulVec_add,hk],?_,?_⟩
  · rw [hu, Finset.card_compl,hD,Fintype.card_fin]
    omega
  · rw [hv, Finset.card_compl,hE,Fintype.card_fin]
    omega

/-- Extend a visible signal along the embedding and turn on an arbitrary
finite set of ignored zero columns. -/
private theorem augment_ignored {m n d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (e : Fin n ↪ Fin d)
    (x : Fin n → ℝ) (W : Finset (Fin d)) (haway : ∀ j ∈ W, j ∉ Set.range e)
    (hzero : ∀ j ∈ W, ∀ r, A r j = 0) :
    ∃ z : Fin d → ℝ, A.mulVec z = (A.submatrix id e).mulVec x ∧
      supportFin z = (supportFin x).map e ∪ W := by
  classical
  let vis (j : Fin d) : ℝ := if h : j ∈ Set.range e then x h.choose else 0
  have on (i : Fin n) : vis (e i) = x i := by
    have h : e i ∈ Set.range e := ⟨i,rfl⟩
    simp only [vis,dif_pos h]
    exact congrArg x (e.injective h.choose_spec)
  have out (j) (h : j ∉ Set.range e) : vis j = 0 := dif_neg h
  let mask (j : Fin d) : ℝ := if j ∈ W then 1 else 0
  have zero : A.mulVec mask = 0 := by
    funext r
    change (∑ j : Fin d, A r j * mask j) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases he : j ∈ W <;> simp [mask, he, hzero]
  have meas : A.mulVec vis = (A.submatrix id e).mulVec x := by
    rw [← mulVec_on_support A e vis (fun j hj => by by_contra h; exact hj (out j h))]
    simp only [on]
  refine ⟨vis + mask, by simp [Matrix.mulVec_add,zero,meas], ?_⟩
  ext j
  by_cases inrange : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := inrange
    have hW : e i ∉ W := fun hi => haway _ hi ⟨i,rfl⟩
    simp [supportFin, mask, hW, on]
  · have hmap : j ∉ (supportFin x).map e := by
      rintro hj
      obtain ⟨i,_,he⟩ := Finset.mem_map.mp hj
      exact inrange ⟨i,he⟩
    rw [Finset.mem_union]
    simp only [hmap, false_or]
    by_cases hW : j ∈ W <;> simp [supportFin, out j inrange, mask, hW]

/-- Two ignored zero columns can be active together, or can be exchanged in
an otherwise fixed signal. These two requirements conflict when the remaining
columns are full spark and p is at least three. -/
theorem odd_two_zero_obstruction {p d : ℕ} (hp : 3 ≤ p)
    (A : Matrix (Fin (3*p+1)) (Fin d) ℝ)
    (c : (Fin (3*p+1) → ℝ) → Fin d → Fin (2*p+1))
    (i j : Fin d) (e : Fin (3*p+2) ↪ Fin d) (hij : i ≠ j)
    (hi : ∀ r, A r i = 0) (hj : ∀ r, A r j = 0)
    (he : ∀ a, e a ≠ i ∧ e a ≠ j)
    (hfull : ∀ f : Fin (3*p+1) ↪ Fin (3*p+2),
      Function.Injective (((A.submatrix id e).submatrix id f).mulVec)) :
    ¬ SparseDecoder (2*p+1) A c := by
  classical
  intro decode
  let B := A.submatrix id e
  obtain ⟨u,v,hy,hU,hV⟩ := two_visible_signals hp B hfull
  let U := (supportFin u).map e
  let V := (supportFin v).map e
  have xi : i ∉ Set.range e := by rintro ⟨a,ha⟩; exact (he a).1 ha
  have xj : j ∉ Set.range e := by rintro ⟨a,ha⟩; exact (he a).2 ha
  have away (T : Finset (Fin (3*p+2))) (a : Fin d) (h : a ∉ Set.range e) : a ∉ T.map e := by
    intro hh
    obtain ⟨q,_,eq⟩ := Finset.mem_map.mp hh
    exact h ⟨q,eq⟩
  have iu : i ∉ U := away _ _ xi
  have ju : j ∉ U := away _ _ xj
  have iv : i ∉ V := away _ _ xi
  have jv : j ∉ V := away _ _ xj
  obtain ⟨z0, hz0, s0⟩ := augment_ignored A e u {i,j}
    (by intro a ha; simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption)
    (by intro a ha; simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption)
  obtain ⟨z1, hz1, s1⟩ := augment_ignored A e v {i}
    (by simpa using xi) (by simpa using hi)
  obtain ⟨z2, hz2, s2⟩ := augment_ignored A e v {j}
    (by simpa using xj) (by simpa using hj)
  change supportFin z0 = U ∪ {i,j} at s0
  change supportFin z1 = V ∪ {i} at s1
  change supportFin z2 = V ∪ {j} at s2
  have countU : U.card + 2 = 2*p+1 := by simpa [U] using hU
  have countV : V.card + 1 = 2*p+1 := by simpa [V] using hV
  have cards (T : Finset (Fin d)) (ht : i ∉ T) (ht' : j ∉ T) :
      (T ∪ {i,j}).card = T.card + 2 := by
    rw [Finset.union_comm]
    simp [ht,ht',hij,Finset.insert_union,Finset.singleton_union,Nat.add_assoc]
  have c0 : (supportFin z0).card = 2*p+1 := by rw [s0, cards U iu ju, countU]
  have c1 : (supportFin z1).card = 2*p+1 := by simpa [s1, Finset.union_comm,iv] using countV
  have c2 : (supportFin z2).card = 2*p+1 := by simpa [s2, Finset.union_comm,jv] using countV
  let y := B.mulVec v
  have obs0 : A.mulVec z0 = y := hz0.trans hy
  have obs1 : A.mulVec z1 = y := hz1
  have obs2 : A.mulVec z2 = y := hz2
  have separates (z : Fin d → ℝ) (hcard : (supportFin z).card = 2*p+1)
      (hobs : A.mulVec z = y) (a b : Fin d) (ha : a ∈ supportFin z) (hb : b ∈ supportFin z)
      (eq : c y a = c y b) : a = b := by
    obtain ⟨q,_,huq⟩ := decode z hcard (c y a)
    exact (huq a ⟨by simpa [supportFin] using ha, by rw [hobs]⟩).trans
      (huq b ⟨by simpa [supportFin] using hb, by rw [hobs]; exact eq.symm⟩).symm
  let Q := V ∪ {i,j}
  have inj : Function.Injective (fun a : Q => c y a.val) := by
    intro a b eq
    apply Subtype.ext
    have ha := a.property
    have hb := b.property
    have pair :
        (a.val ∈ supportFin z0 ∧ b.val ∈ supportFin z0) ∨
        (a.val ∈ supportFin z1 ∧ b.val ∈ supportFin z1) ∨
        (a.val ∈ supportFin z2 ∧ b.val ∈ supportFin z2) := by
      simp only [Q, s0,s1,s2,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at ha hb ⊢
      grind
    rcases pair with h | h | h
    · exact separates z0 c0 obs0 _ _ h.1 h.2 eq
    · exact separates z1 c1 obs1 _ _ h.1 h.2 eq
    · exact separates z2 c2 obs2 _ _ h.1 h.2 eq
  have bad := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_coe,Fintype.card_fin,Q,cards V iv jv] at bad
  omega

end SparsePartition
