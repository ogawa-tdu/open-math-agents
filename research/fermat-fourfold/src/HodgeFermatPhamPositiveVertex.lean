import HodgeFermatPhamAnchorIntersection

/-! The complete set-theoretic intersection of the base Pham chambers with
Yang–Yu's first plane, in the chart with homogeneous coordinate zero equal to one. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains
noncomputable section

def positivePhase (s : Finset (Fin 5)) (j : Fin 5) : ℂ :=
  if j ∈ s then -cubicRoot else -cubicRoot ^ 2

def positiveVector (s : Finset (Fin 5)) (t : BarySimplex 4) : Fin 6 → ℂ :=
  Fin.cons 1 (fun j => positivePhase s j * (realCoordinates (affine t) j : ℂ))

theorem dsOrderedChamber_false_rep (s : Finset (Fin 5)) (t : BarySimplex 4) :
    dsOrderedChamber false s t = projPt (positiveVector s t) := by
  simp [dsOrderedChamber_rep, positiveVector, positivePhase]

theorem positiveChamber_mem_cubic (s : Finset (Fin 5)) (t : BarySimplex 4) :
    dsOrderedChamber false s t ∈ cubic := by
  rw [dsOrderedChamber_false_rep]
  refine ⟨positiveVector s t, fun e => one_ne_zero (congrFun e 0), rfl, ?_⟩
  have hp (j : Fin 5) : positivePhase s j ^ 3 = -1 := by
    have h₂ : (cubicRoot ^ 2) ^ 3 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, primitive_cubicRoot.pow_eq_one,one_pow]
    by_cases h : j ∈ s
    · simp only [positivePhase,if_pos h]
      linear_combination -primitive_cubicRoot.pow_eq_one
    · simp only [positivePhase,if_neg h]
      linear_combination -h₂
  have he : ∑ j, (realCoordinates (affine t) j : ℂ) ^ 3 = 1 := by
    exact_mod_cast realCoordinates_cubic (affine t)
  rw [Fin.sum_univ_succ]
  simp [positiveVector,mul_pow,hp,Finset.sum_neg_distrib,he]

def positiveVertex : HSpace 5 := projPt ![1,0,0,0,-cubicRoot ^ 2,0]

def positiveParameter : BarySimplex 4 := _root_.stdSimplex.vertex (3 : Fin 5)

theorem yangYu_zero_equations {v : Fin 6 → ℂ} (hv : v ≠ 0) :
    projPt v ∈ (yangYuPlane 0).carrier ↔
      cubicRoot ^ 2 * v 0 + v 4 = 0 ∧ cubicRoot ^ 2 * v 1 + v 3 = 0 ∧
      cubicRoot ^ 2 * v 2 + v 5 = 0 := by
  rw [PlaneData.carrier, projPt_mem_projectivized_iff hv, PlaneData.mem_range_iff]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h₀,h₁,h₂⟩ i
    fin_cases i
    exacts [h₀,h₁,h₂]

private theorem norm_positivePhase (s : Finset (Fin 5)) (j : Fin 5) :
    ‖positivePhase s j‖ = 1 := by
  by_cases h : j ∈ s <;>
    simp [positivePhase,h,norm_pow,primitive_cubicRoot.norm'_eq_one (by decide)]

private theorem radii_nonneg (t : BarySimplex 4) (j : Fin 5) :
    0 ≤ realCoordinates (affine t) j :=
  mul_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos (mass_pos _) _).le) (sq_nonneg _)

private theorem radii_vertex (j : Fin 5) :
    realCoordinates (affine positiveParameter) j = if j = 3 then 1 else 0 := by
  classical
  simp [realCoordinates, numerators, height, mass, bary_affine, positiveParameter,
    _root_.stdSimplex.vertex, Pi.single_apply]

theorem positiveChamber_at_vertex (s : Finset (Fin 5)) (hs : (3 : Fin 5) ∉ s) :
    dsOrderedChamber false s positiveParameter = positiveVertex := by
  rw [dsOrderedChamber_false_rep,positiveVertex]
  apply congrArg projPt
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    change positivePhase s j * (realCoordinates (affine positiveParameter) j : ℂ) = _
    rw [radii_vertex]
    by_cases hj : j = 3
    · subst j
      change positivePhase s 3 * ((if (3 : Fin 5) = 3 then 1 else 0 : ℝ) : ℂ) = -cubicRoot ^ 2
      simp [positivePhase,hs]
    · have ez : (![1,0,0,0,-cubicRoot ^ 2,0] : Fin 6 → ℂ) j.succ = 0 := by
        fin_cases j <;> first | rfl | exact False.elim (hj rfl)
      rw [if_neg hj,ez]
      simp

theorem positiveVertex_mem_plane : positiveVertex ∈ (yangYuPlane 0).carrier := by
  let v : Fin 6 → ℂ := ![1,0,0,0,-cubicRoot ^ 2,0]
  have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  exact (yangYu_zero_equations hv).mpr (by simp [v])

/-- Exactly the sixteen chambers on the upper ray of coordinate four meet
the plane; in each the only preimage is its fourth barycentric vertex. -/
theorem positiveChamber_mem_iff (s : Finset (Fin 5)) (t : BarySimplex 4) :
    dsOrderedChamber false s t ∈ (yangYuPlane 0).carrier ↔
      (3 : Fin 5) ∉ s ∧ t = positiveParameter := by
  constructor
  · intro h
    rw [dsOrderedChamber_false_rep] at h
    have hv : positiveVector s t ≠ 0 := fun e => one_ne_zero (congrFun e 0)
    have e := ((yangYu_zero_equations hv).mp h).1
    let r := realCoordinates (affine t)
    change cubicRoot ^ 2 * 1 + positivePhase s 3 * (r 3 : ℂ) = 0 at e
    have eqn : positivePhase s 3 * (r 3 : ℂ) = -cubicRoot ^ 2 := by linear_combination e
    have hr := congrArg norm eqn
    simp only [norm_mul,norm_positivePhase,one_mul,Complex.norm_real,Real.norm_eq_abs,
      norm_neg,norm_pow,
      primitive_cubicRoot.norm'_eq_one (by decide),one_pow] at hr
    rw [abs_of_nonneg (show 0 ≤ r 3 from radii_nonneg t 3)] at hr
    have hs : (3 : Fin 5) ∉ s := by
      intro hm
      have he : cubicRoot ^ 1 = cubicRoot ^ 2 := by
        simpa [positivePhase,hm,hr] using eqn
      have := primitive_cubicRoot.pow_inj (by decide : 1 < 3) (by decide : 2 < 3) he
      omega
    refine ⟨hs, ?_⟩
    have hsum := realCoordinates_cubic (affine t)
    change ∑ i, r i ^ 3 = 1 at hsum
    have hz : ∑ i ∈ (Finset.univ.erase (3 : Fin 5)), r i ^ 3 = 0 := by
      have he := Finset.sum_erase_add Finset.univ (fun i => r i ^ 3) (Finset.mem_univ (3 : Fin 5))
      rw [hsum,hr] at he
      linarith
    have hother (j : Fin 5) (hj : j ≠ 3) : t.val j = 0 := by
      have hjz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pow_nonneg (radii_nonneg t i) 3)).mp hz
        j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
      have hrj : r j = 0 := by simpa using hjz
      have hh : height (affine t) ≠ 0 := (Real.rpow_pos_of_pos (mass_pos _) _).ne'
      simpa [r,realCoordinates,numerators,bary_affine,hh] using hrj
    have h3 : t.val 3 = 1 := by
      have hsumt := t.property.2
      rw [Finset.sum_eq_single (3 : Fin 5) (fun j _ hj => hother j hj) (by simp)] at hsumt
      exact hsumt
    apply Subtype.ext
    funext j
    by_cases hj : j = 3
    · subst j
      simpa [positiveParameter,_root_.stdSimplex.vertex] using h3
    · simpa [positiveParameter,_root_.stdSimplex.vertex,Pi.single_apply,Ne.symm hj,hj] using hother j hj
  · rintro ⟨hs,rfl⟩
    rw [positiveChamber_at_vertex _ hs]
    exact positiveVertex_mem_plane

theorem positiveChambers_inter_plane :
    (⋃ s : Finset (Fin 5), Set.range (dsOrderedChamber false s)) ∩
      (yangYuPlane 0).carrier = {positiveVertex} := by
  ext p
  constructor
  · rintro ⟨hp,hP⟩
    obtain ⟨s,t,rfl⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hs,rfl⟩ := (positiveChamber_mem_iff s t).mp hP
    exact positiveChamber_at_vertex s hs
  · rintro rfl
    exact ⟨Set.mem_iUnion.mpr ⟨∅,positiveParameter,positiveChamber_at_vertex _ (by simp)⟩,
      positiveVertex_mem_plane⟩

end
end OMA.FermatFourfold.Pham
