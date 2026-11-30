import HodgeFourfold

namespace OMA.RectangularSegre

open OMA.S_wp_hodge_conjecture

def ambient (m n : ℕ) := (m+1)*(n+1)-1

def entryEquiv (m n : ℕ) : Fin (m+1) × Fin (n+1) ≃ Fin (ambient m n+1) :=
  finProdFinEquiv.trans (finCongr
    (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n))).symm)

variable {m n : ℕ}

def entry (i : Fin (m+1)) (j : Fin (n+1)) : Fin (ambient m n+1) :=
  entryEquiv m n (i,j)

theorem entries_cover (t : Fin (ambient m n+1)) :
    ∃ i j, entry i j = t := by
  obtain ⟨⟨i,j⟩,h⟩ := (entryEquiv m n).surjective t
  exact ⟨i,j,h⟩

def coordinateWeight (m n : ℕ) (t : Fin (ambient m n+1)) : ℕ :=
  let ij := (entryEquiv m n).symm t
  ij.1.val + ij.2.val

@[simp] theorem weight_entry (i : Fin (m+1)) (j : Fin (n+1)) :
    coordinateWeight m n (entry i j) = i.val + j.val := by simp [entry,coordinateWeight]

def segreVector (u : Fin (m+1) → ℂ) (v : Fin (n+1) → ℂ) (t : Fin (ambient m n+1)) : ℂ :=
  let ij := (entryEquiv m n).symm t
  u ij.1 * v ij.2

@[simp] theorem segreVector_entry (u : Fin (m+1) → ℂ) (v : Fin (n+1) → ℂ) (i j) :
    segreVector u v (entry i j) = u i * v j := by simp [entry,segreVector]

theorem segreVector_ne_zero {u : Fin (m+1) → ℂ} {v : Fin (n+1) → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    segreVector u v ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by by_contra! h; exact hu (funext h)
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by by_contra! h; exact hv (funext h)
  intro h
  exact mul_ne_zero hi hj (by simpa using congrFun h (entry i j))

def MinorsVanish (m n : ℕ) (z : Fin (ambient m n+1) → ℂ) : Prop :=
  ∀ (i r : Fin (m+1)) (j s : Fin (n+1)),
    z (entry i j) * z (entry r s) = z (entry i s) * z (entry r j)

theorem minors_iff_outer_product (m n : ℕ) (z : Fin (ambient m n+1) → ℂ) (hz : z ≠ 0) :
    MinorsVanish m n z ↔ ∃ (u : Fin (m+1) → ℂ) (v : Fin (n+1) → ℂ), z = segreVector u v := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ : ∃ t, z t ≠ 0 := by by_contra! hall; exact hz (funext hall)
    obtain ⟨r,s,rfl⟩ := entries_cover (m := m) (n := n) t
    refine ⟨fun i => z (entry i s), fun j => z (entry r j) / z (entry r s), ?_⟩
    funext t
    obtain ⟨i,j,rfl⟩ := entries_cover (m := m) (n := n) t
    rw [segreVector_entry,← mul_div_assoc,eq_div_iff ht]
    exact h i r j s
  · rintro ⟨u,v,rfl⟩ i r j s
    simp only [segreVector_entry]
    ring

/-- Rank-one projective matrices supported in the chosen homogeneous coordinates. -/
def coordinateCarrier (m n : ℕ) (A : Finset (Fin (ambient m n+1))) : Set (HSpace (ambient m n)) :=
  {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧ MinorsVanish m n z ∧ ∀ t ∉ A, z t = 0}

def carrier (m n : ℕ) : Set (HSpace (ambient m n)) := coordinateCarrier m n Finset.univ

def flagSupport (m n k : ℕ) : Set (HSpace (ambient m n)) :=
  coordinateCarrier m n (Finset.univ.filter fun t => coordinateWeight m n t ≤ k)

theorem flagSupport_subset (m n k : ℕ) : flagSupport m n k ⊆ carrier m n := by
  rintro _ ⟨z,hz,rfl,hm,_⟩
  exact ⟨z,hz,rfl,hm,by simp⟩

private noncomputable def minor (i r : Fin (m+1)) (j s : Fin (n+1)) :
    MvPolynomial (Fin (ambient m n+1)) ℂ :=
  MvPolynomial.X (entry i j) * MvPolynomial.X (entry r s) -
    MvPolynomial.X (entry i s) * MvPolynomial.X (entry r j)

theorem coordinateCarrier_projAlg (m n : ℕ) (A : Finset (Fin (ambient m n+1))) :
    ProjAlg (ambient m n) (coordinateCarrier m n A) := by
  let E : Set (MvPolynomial (Fin (ambient m n+1)) ℂ) :=
    {f | (∃ (i r : Fin (m+1)) (j s : Fin (n+1)), f = minor i r j s) ∨
         (∃ t ∉ A, f = MvPolynomial.X t)}
  refine ⟨E, ?_, ?_⟩
  · rintro f (⟨i,r,j,s,rfl⟩ | ⟨t,_,rfl⟩)
    · refine ⟨1+1, ?_⟩
      exact ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).sub
        ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))
    · exact ⟨1, MvPolynomial.isHomogeneous_X _ _⟩
  · intro x
    constructor
    · rintro ⟨z,hz,e,hm,hA⟩
      refine ⟨z,hz,e,?_⟩
      rintro f (⟨i,r,j,s,rfl⟩ | ⟨t,ht,rfl⟩)
      · simp [minor, hm i r j s]
      · simpa using hA t ht
    · rintro ⟨z,hz,e,h⟩
      refine ⟨z,hz,e,?_,?_⟩
      · intro i r j s
        simpa [minor, sub_eq_zero] using h (minor i r j s) (Or.inl ⟨i,r,j,s,rfl⟩)
      · intro t ht
        simpa using h (MvPolynomial.X t) (Or.inr ⟨t,ht,rfl⟩)

theorem projPt_segreVector_mem (u : Fin (m+1) → ℂ) (v : Fin (n+1) → ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    projPt (segreVector u v) ∈ carrier m n := by
  have hz := segreVector_ne_zero hu hv
  exact ⟨_,hz,rfl,(minors_iff_outer_product m n _ hz).mpr ⟨u,v,rfl⟩,by simp⟩

theorem carrier_iff (x : HSpace (ambient m n)) :
    x ∈ carrier m n ↔ ∃ (u : Fin (m+1) → ℂ) (v : Fin (n+1) → ℂ),
      u ≠ 0 ∧ v ≠ 0 ∧ projPt (segreVector u v) = x := by
  constructor
  · rintro ⟨z,hz,hx,hm,_⟩
    obtain ⟨u,v,rfl⟩ := (minors_iff_outer_product m n z hz).mp hm
    refine ⟨u,v,?_,?_,hx⟩
    · rintro rfl
      exact hz (by funext t; simp [segreVector])
    · rintro rfl
      exact hz (by funext t; simp [segreVector])
  · rintro ⟨u,v,hu,hv,rfl⟩
    exact projPt_segreVector_mem u v hu hv

theorem projPt_segreVector_mem_flag (u : Fin (m+1) → ℂ) (v : Fin (n+1) → ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0) {i : Fin (m+1)} {j : Fin (n+1)} {k : ℕ}
    (hd : i.val + j.val ≤ k) (zu : ∀ a, i < a → u a = 0) (zv : ∀ b, j < b → v b = 0) :
    projPt (segreVector u v) ∈ flagSupport m n k := by
  have hz := segreVector_ne_zero hu hv
  refine ⟨_,hz,rfl,(minors_iff_outer_product m n _ hz).mpr ⟨u,v,rfl⟩,?_⟩
  intro t ht
  obtain ⟨a,b,rfl⟩ := entries_cover (m := m) (n := n) t
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,weight_entry,not_le] at ht
  rw [segreVector_entry]
  by_cases ha : i < a
  · rw [zu _ ha,zero_mul]
  · have hb : j < b := by change ¬ i.val < a.val at ha; change j.val < b.val; omega
    rw [zv _ hb,mul_zero]

private theorem last_nonzero {N : ℕ} {u : Fin N → ℂ} (hu : ∃ i, u i ≠ 0) :
    ∃ i, u i ≠ 0 ∧ ∀ j, u j ≠ 0 → j ≤ i := by
  classical
  let S := Finset.univ.filter fun i => u i ≠ 0
  have hS : S.Nonempty := by simpa [S,Finset.Nonempty] using hu
  exact ⟨S.max' hS,(Finset.mem_filter.mp (S.max'_mem hS)).2,
    fun j hj => Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

private theorem top_entry {u : Fin (m+1) → ℂ} {v : Fin (n+1) → ℂ} {k : ℕ}
    (hw : segreVector u v ≠ 0)
    (ht : ∀ t ∉ Finset.univ.filter (fun t => coordinateWeight m n t ≤ k), segreVector u v t = 0) :
    ∃ (i : Fin (m+1)) (j : Fin (n+1)), i.val + j.val ≤ k ∧ u i ≠ 0 ∧ v j ≠ 0 ∧
      (∀ a, u a ≠ 0 → a ≤ i) ∧ (∀ b, v b ≠ 0 → b ≤ j) := by
  obtain ⟨t,ht0⟩ : ∃ t, segreVector u v t ≠ 0 := by by_contra! h; exact hw (funext h)
  obtain ⟨a,b,rfl⟩ := entries_cover (m := m) (n := n) t
  rw [segreVector_entry] at ht0
  obtain ⟨i,hi,hub⟩ := last_nonzero ⟨a,left_ne_zero_of_mul ht0⟩
  obtain ⟨j,hj,hvb⟩ := last_nonzero ⟨b,right_ne_zero_of_mul ht0⟩
  refine ⟨i,j,?_,hi,hj,hub,hvb⟩
  by_contra h
  exact mul_ne_zero hi hj (by simpa using ht (entry i j) (by simpa using h))

/-- A point of the truncated rank-one locus comes from two coordinate flags
whose complex dimensions sum to at most k. -/
theorem flagSupport_coordinates {k : ℕ} (x : HSpace (ambient m n)) (hx : x ∈ flagSupport m n k) :
    ∃ (i : Fin (m+1)) (j : Fin (n+1)) (u : Fin (m+1) → ℂ) (v : Fin (n+1) → ℂ),
      i.val + j.val ≤ k ∧ u ≠ 0 ∧ v ≠ 0 ∧ projPt (segreVector u v) = x ∧
        (∀ a, i < a → u a = 0) ∧ (∀ b, j < b → v b = 0) := by
  obtain ⟨w,hw,he,hm,ht⟩ := hx
  obtain ⟨u,v,rfl⟩ := (minors_iff_outer_product m n w hw).mp hm
  obtain ⟨i,j,hk,hi,hj,hub,hvb⟩ := top_entry hw ht
  exact ⟨i,j,u,v,hk,fun h => hi (congrFun h i),fun h => hj (congrFun h j),he,
    fun a ha => Classical.byContradiction fun h => (not_le_of_gt ha) (hub a h),
    fun b hb => Classical.byContradiction fun h => (not_le_of_gt hb) (hvb b h)⟩

/-- On a decomposable tensor the final occupied antidiagonal has a unique
nonzero term. Its sum is one of the first k+1 antidiagonal linear forms. -/
theorem flagSupport_smallSupport (m n k : ℕ) :
    SmallSupport (ambient m n) k (flagSupport m n k) := by
  classical
  let L (d : Fin (k+1)) (t : Fin (ambient m n+1)) : ℂ :=
    if coordinateWeight m n t = d.val then 1 else 0
  refine ⟨coordinateCarrier_projAlg m n _,L,?_⟩
  intro z hz hzS
  obtain ⟨w,hw,he,hm,ht⟩ := hzS
  obtain ⟨c,hc⟩ := OMA.HodgeFourCycles.scalar_multiple_of_projPt_eq hw he.symm
  have hc0 : c ≠ 0 := by rintro rfl; simp_all
  obtain ⟨u,v,rfl⟩ := (minors_iff_outer_product m n w hw).mp hm
  obtain ⟨i,j,hk,hi,hj,hub,hvb⟩ := top_entry hw ht
  have hn : segreVector u v (entry i j) ≠ 0 := by simpa using mul_ne_zero hi hj
  let d : Fin (k+1) := ⟨i.val+j.val,by omega⟩
  refine ⟨d,?_⟩
  rw [Finset.sum_eq_single (entry i j)]
  · simpa [L,d,hc] using mul_ne_zero hc0 hn
  · intro t _ ht'
    obtain ⟨a,b,rfl⟩ := entries_cover (m := m) (n := n) t
    by_cases hd : a.val+b.val = i.val+j.val
    · have hzero : u a * v b = 0 := by
        by_contra h
        have ha : a.val ≤ i.val := hub a (left_ne_zero_of_mul h)
        have hb : b.val ≤ j.val := hvb b (right_ne_zero_of_mul h)
        exact ht' (congrArg₂ entry (Fin.ext (by omega)) (Fin.ext (by omega)))
      simp [hc,hzero]
    · simp [L,d,hd]
  · simp

end OMA.RectangularSegre
