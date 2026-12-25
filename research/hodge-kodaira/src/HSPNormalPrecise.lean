import HSPNormalFine

/-! Both the real Jacobian and the cotangent matrix are uniformly close
to identity on every overlap of a sufficiently fine normal atlas. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz
open OMA.HodgeFiniteness OMA.HodgeGreen.FrameCalc
open Set Filter Metric
open scoped Topology Manifold
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {p : Finset (Patch L)}
open scoped Matrix
variable {δ η : ℝ} (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)
    {u : HChartSpace d}

private theorem ratio_estimate {a b J : ℝ} (h : δ ≤ 1/4)
    (ha : |a - 1| ≤ δ) (hb : |b - 1| ≤ δ) (e : J * a = b) : |J - 1| ≤ 4 * δ := by
  have hp : 1/2 ≤ a := by linarith only [(abs_le.mp ha).1,h]
  have aux : |J - 1| * a ≤ 2 * δ := calc
    _ = |(J - 1) * a| := by rw [abs_mul,abs_of_nonneg (show 0 ≤ a by linarith)]
    _ = |(b - 1) - (a - 1)| := by rw [show (J - 1) * a = b - 1 - (a - 1) by rw [← e]; ring]
    _ ≤ |b - 1| + |a - 1| := abs_sub _ _
    _ ≤ _ := by linarith only [ha,hb]
  linarith only [aux,mul_le_mul_of_nonneg_left hp (abs_nonneg (J - 1))]

theorem overlap_estimate (hs : SmoothProj n d Y)
    (hf : ∀ i : ↥p, Fine δ i.val) (hδ : 0 ≤ δ)
    (h₁ : 4 * δ ≤ η) (h₂ : (1 + 2 * (d : ℝ)^2) * δ ≤ η/2) (hη : η ≤ 1)
    (hu : u ∈ domain i j) (hw : i.val.point u ∈ i.val.W) :
    |jac C i j u - 1| ≤ η ∧ NearUnitary η (columns (back C i j u)) := by
  have h := (C j).right (i.val.point u)
    ⟨i.val.belongs (i.val.sub (interior_subset hu.1)),hu.2⟩
  obtain ⟨E,he,hx,a⟩ := (hf i).2 u (interior_subset hu.1)
  obtain ⟨F,hf',hy,b⟩ := (hf j).2 (coord C i j u) (interior_subset h.1)
  have h0 : δ ≤ 1/4 := by linarith only [h₁,hη]
  have h2 : (d : ℝ)^2 * δ ≤ 1/4 := by linarith only [h₂,hη,hδ]
  refine ⟨(ratio_estimate h0 a b (jac_frame C i j hs hu hw he hf')).trans h₁,?_⟩
  intro r l
  exact (near_unitary_congruence hδ h0 h2 hx hy (inverse_transition C i j hs hu hw he hf') r l).trans
    (by linarith only [h₁,h₂,hδ])

private theorem weighted_close {J μ : ℝ} {z e : ℂ}
    (hμ : 0 ≤ μ) (hJ : |J - 1| ≤ η) (hη : η ≤ 1) (hz : ‖z - e‖ ≤ η) (he : ‖e‖ ≤ 1) :
    ‖((J * μ : ℝ) : ℂ) * z - (μ : ℂ) * e‖ ≤ μ * (3 * η) := by
  have b : |J| ≤ 2 := by
    rcases abs_le.mp hJ with ⟨h1,h2⟩
    exact abs_le.mpr ⟨by linarith only [h1,hη],by linarith only [h2,hη]⟩
  rw [Complex.ofReal_mul,show (J:ℂ) * μ * z - μ * e =
    (μ:ℂ) * ((J:ℂ) * (z - e) + ((J:ℂ) - 1) * e) by ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hμ]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hμ
  rw [norm_mul,norm_mul]
  have c : ‖(J:ℂ) - 1‖ ≤ η := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hJ
  have b' : ‖(J:ℂ)‖ ≤ 2 := by simpa using b
  have hnn := (norm_nonneg _).trans hz
  linarith only [mul_le_mul b' hz (norm_nonneg _) (by norm_num),
    mul_le_mul c he (norm_nonneg _) hnn]

theorem chart_estimate (hs : SmoothProj n d Y)
    (hf : ∀ i : ↥p, Fine δ i.val) (hδ : 0 ≤ δ)
    (h₁ : 4 * δ ≤ η) (h₂ : (1 + 2 * (d : ℝ)^2) * δ ≤ η/2) (hη : η ≤ 1)
    (ha : u ∈ Active P i) :
    |vol P C i u - 1| ≤ η ∧ ∀ r l, ‖gram P C i u r l - (if r = l then 1 else 0)‖ ≤ 3 * η := by
  have hy := i.val.belongs (i.val.sub (interior_subset ha.1))
  have hw : i.val.point u ∈ i.val.W :=
    P.supp i ⟨hy,subset_closure (show i.val.point u ∈ Function.support (P.ρ i) from ha.2.ne')⟩
  have hn (j : ↥p) (h : u ∉ domain i j) : P.ρ j (i.val.point u) = 0 :=
    Classical.byContradiction fun he => h ⟨ha.1,P.supp j ⟨hy,subset_closure (show i.val.point u ∈
      Function.support (P.ρ j) from he)⟩⟩
  have ht := P.total _ hy
  have he (j : ↥p) (h : u ∈ domain i j) := overlap_estimate C i j hs hf hδ h₁ h₂ hη h hw
  constructor
  · unfold vol
    have e : (1:ℝ) = ∑ j : ↥p, P.ρ j (i.val.point u) := ht.symm
    rw [e,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j : ↥p, η * P.ρ j (i.val.point u) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases h : u ∈ domain i j
        · rw [ratio,if_pos h,← sub_one_mul,abs_mul,abs_of_nonneg (P.nn j _)]
          exact mul_le_mul_of_nonneg_right (he j h).1 (P.nn j _)
        · simp [ratio,h,hn j h]
      _ = _ := by rw [← Finset.mul_sum,ht,mul_one]
  · intro r l
    let e : ℂ := if r = l then 1 else 0
    have ne : ‖e‖ ≤ 1 := by by_cases h : r = l <;> simp [e,h]
    have ee : (∑ j : ↥p, (P.ρ j (i.val.point u) : ℂ) * e) = e := by
      rw [← Finset.sum_mul,← Complex.ofReal_sum,ht,Complex.ofReal_one,one_mul]
    change ‖gram P C i u r l - e‖ ≤ _
    unfold gram
    rw [← ee,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j : ↥p, P.ρ j (i.val.point u) * (3 * η) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases h : u ∈ domain i j
        · rw [ratio,if_pos h]
          apply weighted_close (P.nn j _) (he j h).1 hη _ ne
          have z := (he j h).2 r l
          rw [Matrix.sub_apply,Matrix.mul_apply,Matrix.one_apply] at z
          exact z
        · simp [ratio,h,hn j h]
      _ = _ := by rw [← Finset.sum_mul,ht,one_mul]

/-- The scalar density and the effective cotangent density of the actual
finite L² construction can simultaneously approximate Euclidean coefficients
on all active charts to arbitrary prescribed entrywise accuracy. -/
theorem precise_atlas (hs : SmoothProj n d Y) (L : HolLine Y d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : Finset (Patch L)) (T : L2Atlas p) (C : ∀ i : ↥p, Chart i.val),
      (∀ i : ↥p, Centered i.val) ∧ ∀ i : ↥p, ∀ u ∈ Active T.w i,
        |vol T.w C i u - 1| ≤ ε ∧ ∀ r l, ‖gram T.w C i u r l - (if r = l then 1 else 0)‖ ≤ ε := by
  let η := min (ε / 3) 1
  let δ := min (η / 4) ((η / 2) / (1 + 2 * (d : ℝ)^2))
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have h₁ : 4 * δ ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp (min_le_left _ _)
  have h₂ : (1 + 2 * (d : ℝ)^2) * δ ≤ η/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < 1 + 2 * (d : ℝ)^2)).mp (min_le_right _ _)
  obtain ⟨p,T,hf,⟨C⟩⟩ := fine_atlas hs L hδ
  refine ⟨p,T,C,fun i => (hf i).1,?_⟩
  intro i u hu
  have h := chart_estimate T.w C i hs hf hδ.le h₁ h₂ (min_le_right _ _) hu
  have hh : η ≤ ε/3 := min_le_left _ _
  exact ⟨h.1.trans (by linarith only [hε,hh]),fun r l => (h.2 r l).trans (by linarith only [hh])⟩

end OMA.HodgeKodaira.Pairing
