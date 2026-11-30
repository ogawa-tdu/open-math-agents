import HodgePlaneCells
import Mathlib.Topology.UniformSpace.HeineCantor

namespace OMA.ProjectiveFrames
open OMA.S_wp_hodge_conjecture OMA.SegreGeometry OMA.ProjectorCells
open scoped BigOperators

private noncomputable def mass (u : Fin 3 → ℂ) := ∑ i, u i * star (u i)

private theorem mass_ne {u : Fin 3 → ℂ} (hu : u ≠ 0) : mass u ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by by_contra! h; exact hu (funext h)
  have hp : 0 < ∑ j, Complex.normSq (u j) := Finset.sum_pos'
    (fun _ _ => Complex.normSq_nonneg _) ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩
  simpa only [mass,Complex.star_def,Complex.mul_conj,← Complex.ofReal_sum,
    ne_eq,Complex.ofReal_eq_zero] using hp.ne'

noncomputable def projectVector (P : HSpace 2) (u : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => ∑ j, P (i,j) * u j

private theorem project_factor (v u : Fin 3 → ℂ) :
    projectVector (projPt v) u = ((∑ j, star (v j) * u j) / mass v) • v := by
  funext i
  change (∑ j, (v i * star (v j) / mass v) * u j) = _ * v i
  simp_rw [div_mul_eq_mul_div, mul_assoc]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  ring

theorem project_self {u : Fin 3 → ℂ} (hu : u ≠ 0) : projectVector (projPt u) u = u := by
  rw [project_factor]
  have he : (∑ j, star (u j) * u j) = mass u := by simp only [mass,mul_comm]
  rw [he,div_self (mass_ne hu),one_smul]

noncomputable def overlap (P Q : HSpace 2) : ℂ := ∑ i, ∑ j, P (i,j) * Q (j,i)

private theorem overlap_proj (u : Fin 3 → ℂ) (Q : HSpace 2) :
    overlap (projPt u) Q = (∑ j, star (u j) * projectVector Q u j) / mass u := by
  unfold overlap projectVector
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change u i * star (u j) / mass u * Q (j,i) = _
  ring

theorem overlap_self {P : HSpace 2} (hP : P ∈ projectorPlane) : overlap P P = 1 := by
  obtain ⟨u,hu,rfl⟩ := hP
  rw [overlap_proj,project_self hu]
  have e : (∑ j, star (u j) * u j) = mass u := by simp only [mass,mul_comm]
  rw [e,div_self (mass_ne hu)]

theorem transport_vector {u : Fin 3 → ℂ} {Q : HSpace 2}
    (hQ : Q ∈ projectorPlane) (h : overlap (projPt u) Q ≠ 0) :
    projectVector Q u ≠ 0 ∧ projPt (projectVector Q u) = Q := by
  have hn : projectVector Q u ≠ 0 := by
    intro he
    exact h (by simp [overlap_proj,he])
  refine ⟨hn,?_⟩
  obtain ⟨v,hv,rfl⟩ := hQ
  rw [project_factor] at hn ⊢
  apply projector_scale
  intro hz
  exact hn (by rw [hz,zero_smul])

private theorem continuous_overlap : Continuous (fun p : HSpace 2 × HSpace 2 => overlap p.1 p.2) := by
  unfold overlap
  fun_prop

private theorem continuous_projectVector : Continuous
    (fun p : HSpace 2 × (Fin 3 → ℂ) => projectVector p.1 p.2) := by
  unfold projectVector
  fun_prop

private noncomputable def grid (N i : ℕ) (hi : i ≤ N+1) : unitInterval :=
  ⟨(i:ℝ)/(N+1), by
    constructor
    · positivity
    · apply (div_le_one (by positivity : (0:ℝ) < N+1)).mpr
      exact_mod_cast hi⟩

private theorem grid_dist (N i : ℕ) (hi : i+1 ≤ N+1) :
    dist (grid N i (by omega)) (grid N (i+1) hi) = 1/((N:ℝ)+1) := by
  change |(i:ℝ)/(N+1) - ((i+1:ℕ):ℝ)/(N+1)| = _
  rw [Nat.cast_add,Nat.cast_one,← sub_div]
  rw [show (i:ℝ) - (i+1) = -1 by ring,neg_div,abs_neg,abs_of_nonneg (by positivity)]

/-- A continuous family of projector lines over a compact metric parameter space
can be transported from the constant end of a homotopy by finitely many matrix projections. -/
theorem lift_homotopy_end {S : Type*} [MetricSpace S] [CompactSpace S]
    (H : C(unitInterval × S,HSpace 2)) (hH : ∀ z, H z ∈ projectorPlane)
    (u : Fin 3 → ℂ) (hu : u ≠ 0) (h0 : ∀ x, projPt u = H (0,x)) :
    ∃ f : C(S, Fin 3 → ℂ), ∀ x, f x ≠ 0 ∧ projPt (f x) = H (1,x) := by
  let K (z : (unitInterval × unitInterval) × S) :=
    overlap (H (z.1.1,z.2)) (H (z.1.2,z.2))
  have hK : Continuous K := continuous_overlap.comp
    (((H.continuous.comp (continuous_fst.fst.prodMk continuous_snd))).prodMk
      (H.continuous.comp (continuous_fst.snd.prodMk continuous_snd)))
  obtain ⟨δ,hδ,hnear⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hK) 1 zero_lt_one
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hδ
  have hn (i : ℕ) (hi : i+1 ≤ N+1) (x : S) :
      overlap (H (grid N i (by omega),x)) (H (grid N (i+1) hi,x)) ≠ 0 := by
    let r := grid N i (by omega)
    let s := grid N (i+1) hi
    have ed : dist ((r,r),x) ((r,s),x) < δ := by
      simpa [Prod.dist_eq,r,s,grid_dist,hδ] using hN
    have hd := hnear ed
    change dist (overlap (H (r,x)) (H (r,x))) (overlap (H (r,x)) (H (s,x))) < 1 at hd
    rw [overlap_self (hH _)] at hd
    intro h
    rw [show overlap (H (r,x)) (H (s,x)) = 0 from h,dist_zero_right,norm_one] at hd
    exact (lt_irrefl _ hd)
  have step (i : ℕ) : ∀ hi : i ≤ N+1, ∃ f : C(S, Fin 3 → ℂ),
      ∀ x, f x ≠ 0 ∧ projPt (f x) = H (grid N i hi,x) := by
    induction i with
    | zero =>
      intro hi
      have e : grid N 0 hi = 0 := Subtype.ext (by simp [grid])
      exact ⟨ContinuousMap.const S u,fun x => ⟨hu,e ▸ h0 x⟩⟩
    | succ i ih =>
      intro hi
      obtain ⟨f,hf⟩ := ih (by omega)
      let Q : C(S,HSpace 2) := ⟨fun x => H (grid N (i+1) hi,x),
        H.continuous.comp (continuous_const.prodMk continuous_id)⟩
      refine ⟨⟨fun x => projectVector (Q x) (f x), continuous_projectVector.comp
        (Q.continuous.prodMk f.continuous)⟩,fun x => ?_⟩
      exact transport_vector (hH _) (by rw [(hf x).2]; exact hn i hi x)
  obtain ⟨f,hf⟩ := step (N+1) (le_refl _)
  have e : grid N (N+1) (le_refl _) = 1 := Subtype.ext (by simp [grid]; positivity)
  exact ⟨f,fun x => e ▸ hf x⟩

private def radial {k : ℕ} (z : unitInterval × BarySimplex k) : BarySimplex k :=
  ⟨fun i => (1-z.1.val)*(_root_.stdSimplex.vertex (0 : Fin (k+1)) : BarySimplex k).val i +
      z.1.val*z.2.val i,
    fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr z.1.property.2)
      ((_root_.stdSimplex.vertex (0 : Fin (k+1)) : BarySimplex k).property.1 i))
      (mul_nonneg z.1.property.1 (z.2.property.1 i)), by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      (_root_.stdSimplex.vertex (0 : Fin (k+1)) : BarySimplex k).property.2,z.2.property.2]
    ring⟩

/-- Every supported singular simplex in the projector plane has a continuous
nowhere-zero homogeneous representative, for arbitrary simplex dimension. -/
theorem exists_simplexFrame {k : ℕ} (s : Simplex k (HSpace 2)) (hs : ∀ t, s t ∈ projectorPlane) :
    ∃ f : C(BarySimplex k, Fin 3 → ℂ), ∀ t, f t ≠ 0 ∧ projPt (f t) = s t := by
  let H : C(unitInterval × BarySimplex k,HSpace 2) := ⟨fun z => s (radial z), by
    apply s.continuous.comp
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    dsimp only [radial]
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const |>.add ((continuous_subtype_val.comp continuous_fst).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))⟩
  let v : BarySimplex k := _root_.stdSimplex.vertex (0 : Fin (k+1))
  obtain ⟨u,hu,he⟩ := hs v
  have h0 (x : BarySimplex k) : projPt u = H (0,x) := by
    rw [he]
    apply congrArg s
    apply Subtype.ext
    funext i
    simp [radial,v]
  obtain ⟨f,hf⟩ := lift_homotopy_end H (fun z => hs _) u hu h0
  refine ⟨f,fun x => ⟨(hf x).1,(hf x).2.trans ?_⟩⟩
  apply congrArg s
  apply Subtype.ext
  funext i
  simp [radial]

end OMA.ProjectiveFrames
