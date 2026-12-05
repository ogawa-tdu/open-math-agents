import SparsePartition.ThreeSupports

namespace SparsePartition

/-- A nonzero dependence of a full-spark matrix on m+2 columns which
vanishes at one prescribed column vanishes nowhere else. -/
private theorem sole_zero {m n : ℕ} (hn : n = m + 2) (A : Matrix (Fin m) (Fin n) ℝ)
    (hfull : ∀ e : Fin m ↪ Fin n, Function.Injective (A.submatrix id e).mulVec)
    (z : Fin n → ℝ) (hz : A.mulVec z = 0) (hne : z ≠ 0) (v : Fin n) (hv : z v = 0) :
    ∀ w, z w = 0 ↔ w = v := by
  classical
  have hzero : supportFin (0 : Fin n → ℝ) = ∅ := by simp [supportFin]
  have hdiff : supportFin z ≠ supportFin (0 : Fin n → ℝ) := by
    rw [hzero]
    intro hempty
    apply hne
    funext i
    by_contra hi
    have hm : i ∈ supportFin z := by simpa [supportFin] using hi
    simp [hempty] at hm
  have hlarge := full_spark_support_union (by omega) A hfull z 0 (by simpa using hz) hdiff
  rw [hzero, Finset.union_empty] at hlarge
  intro w
  refine ⟨fun hw => ?_, fun e => e.symm ▸ hv⟩
  by_contra hne'
  have cover : supportFin z ⊆ ({w,v} : Finset (Fin n))ᶜ := by
    intro i hi
    apply Finset.mem_compl.mpr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hi' : z i ≠ 0 := by simpa [supportFin] using hi
    rintro (rfl | rfl) <;> contradiction
  have hcard := Finset.card_le_card cover
  simp [Finset.card_compl, hne'] at hcard
  omega

private theorem dependence_zero_at {m n : ℕ} (hn : n = m + 2)
    (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n) :
    ∃ z : Fin n → ℝ, A.mulVec z = 0 ∧ z ≠ 0 ∧ z v = 0 := by
  let coord : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj v
  let L := A.mulVecLin.prod coord
  have hk : L.ker ≠ ⊥ := by
    intro h
    have hd := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    simp [Module.finrank_prod] at hd
    omega
  obtain ⟨z, hz, hne⟩ := (Submodule.ne_bot_iff _).mp hk
  have he : L z = 0 := hz
  exact ⟨z,congrArg Prod.fst he,hne,congrArg Prod.snd he⟩

/-- Three prescribed supports occur in a common fiber whenever the only
coordinates missing from two of them are their three distinct singleton
vertices, and the matrix is full spark with two more columns than rows. -/
theorem exists_three_signals_of_singleton_gaps {m n : ℕ} (hn : n = m+2)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hfull : ∀ e : Fin m ↪ Fin n, Function.Injective (A.submatrix id e).mulVec)
    (U : Fin 3 → Finset (Fin n)) (a : Fin 3 ↪ Fin n)
    (ha : ∀ i t, a i ∈ U t ↔ i = t)
    (hpair : ∀ i j, i ≠ j → ∀ v, v ∉ U i → v ∉ U j → ∃ t, v = a t) :
    ∃ x : Fin 3 → Fin n → ℝ, (∀ i, supportFin (x i) = U i) ∧
      ∀ i, A.mulVec (x i) = A.mulVec (x 0) := by
  classical
  obtain ⟨u, hu, hun, hu1⟩ := dependence_zero_at hn A (a 1)
  obtain ⟨v, hv, hvn, hv2⟩ := dependence_zero_at hn A (a 2)
  have zu := sole_zero hn A hfull u hu hun _ hu1
  have zv := sole_zero hn A hfull v hv hvn _ hv2
  have u0 : u (a 0) ≠ 0 := fun h => (by decide : (0 : Fin 3) ≠ 1) (a.injective ((zu _).mp h))
  have v0 : v (a 0) ≠ 0 := fun h => (by decide : (0 : Fin 3) ≠ 2) (a.injective ((zv _).mp h))
  let f := u (a 0) • v
  let g := v (a 0) • u
  have fk : A.mulVec f = 0 := by simp [f, Matrix.mulVec_smul, hv]
  have gk : A.mulVec g = 0 := by simp [g, Matrix.mulVec_smul, hu]
  have fzero (w) : f w = 0 ↔ w = a 2 := by simp [f,u0,zv]
  have gzero (w) : g w = 0 ↔ w = a 1 := by simp [g,v0,zu]
  have diff : f - g ≠ 0 := by
    intro he
    have val := congrFun he (a 1)
    have fn : f (a 1) ≠ 0 := fun h => (by decide : (1 : Fin 3) ≠ 2) (a.injective ((fzero _).mp h))
    have gz := (gzero _).mpr rfl
    simp [gz,fn] at val
  have dz := sole_zero hn A hfull (f-g) (by simp [Matrix.mulVec_sub, fk, gk]) diff (a 0)
    (by simp [f,g,mul_comm])
  let q : Fin 3 → Fin n → ℝ := ![0,f,g]
  have kernels (i : Fin 3) : A.mulVec (q i) = 0 := by fin_cases i <;> simp [q,fk,gk]
  have gap (i j l : Fin 3) (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) (w : Fin n) :
      w ∉ U i ∧ w ∉ U j ↔ w = a l := by
    constructor
    · rintro ⟨hi,hj⟩
      obtain ⟨t,rfl⟩ := hpair i j hij w hi hj
      have hti : t ≠ i := fun e => hi ((ha t i).mpr e)
      have htj : t ≠ j := fun e => hj ((ha t j).mpr e)
      have all : ∀ a b c t : Fin 3, a ≠ b → c ≠ a → c ≠ b → t ≠ a → t ≠ b → t = c := by decide
      exact congrArg a (all i j l t hij hli hlj hti htj)
    · rintro rfl
      exact ⟨fun hi => hli ((ha l i).mp hi), fun hj => hlj ((ha l j).mp hj)⟩
  have pair_eq (i j : Fin 3) (hij : i ≠ j) (w : Fin n) :
      q i w = q j w ↔ w ∉ U i ∧ w ∉ U j := by
    have e01 : q 0 w = q 1 w ↔ w = a 2 := eq_comm.trans (fzero w)
    have e02 : q 0 w = q 2 w ↔ w = a 1 := eq_comm.trans (gzero w)
    have e12 : q 1 w = q 2 w ↔ w = a 0 := by
      change f w = g w ↔ _
      simpa only [Pi.sub_apply, sub_eq_zero] using dz w
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact e01.trans (gap 0 1 2 (by decide) (by decide) (by decide) w).symm
    · exact e02.trans (gap 0 2 1 (by decide) (by decide) (by decide) w).symm
    · exact eq_comm.trans (e01.trans (gap 1 0 2 (by decide) (by decide) (by decide) w).symm)
    · exact (hij rfl).elim
    · exact e12.trans (gap 1 2 0 (by decide) (by decide) (by decide) w).symm
    · exact eq_comm.trans (e02.trans (gap 2 0 1 (by decide) (by decide) (by decide) w).symm)
    · exact eq_comm.trans (e12.trans (gap 2 1 0 (by decide) (by decide) (by decide) w).symm)
    · exact (hij rfl).elim
  have fresh (w : Fin n) : ∃ s : ℝ, ∀ i, q i w ≠ s := by
    obtain ⟨s,hs⟩ := Infinite.exists_notMem_finset (Finset.univ.image (fun i => q i w))
    exact ⟨s, fun i e => hs (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩)⟩
  let shift (w : Fin n) := if h : ∃ t, w ∉ U t then q h.choose w else (fresh w).choose
  have active (i : Fin 3) (w : Fin n) : q i w ≠ shift w ↔ w ∈ U i := by
    dsimp [shift]
    split
    next h =>
      by_cases same : i = h.choose
      · subst i
        simp [h.choose_spec]
      · simp [pair_eq i h.choose same w,h.choose_spec]
    next h =>
      have hit : w ∈ U i := by by_contra miss; exact h ⟨i,miss⟩
      simp [hit, (fresh w).choose_spec i]
  refine ⟨fun i => q i - shift, ?_, ?_⟩
  · intro i
    ext w
    simp [supportFin, sub_ne_zero, active]
  · intro i
    simp [Matrix.mulVec_sub,kernels]

end SparsePartition
