import HodgeSmoothStokesPullback
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Relative smooth approximation on a simplex.  The correction for one face
uses the radial projection away from its opposite vertex. Its cutoff makes it
globally smooth, and the projection carries every other face into itself. -/
namespace OMA.SmoothRelativeApprox
open OMA.S_wp_hodge_conjecture
open scoped ContDiff
noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Weights (n : ℕ) := Fin (n+1) → ℝ
private abbrev simplex (n : ℕ) := _root_.stdSimplex ℝ (Fin (n+1))

private def denom (t : ℝ) := 1 - t * (1 - Real.smoothTransition (4*t-2))
private def gate (t : ℝ) := Real.smoothTransition (2-4*t)

private theorem denom_pos (t : ℝ) : 0 < denom t := by
  by_cases h : (3:ℝ)/4 ≤ t
  · rw [denom,Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num
  · have H := Real.smoothTransition.nonneg (4*t-2)
    have H' := Real.smoothTransition.le_one (4*t-2)
    rcases le_or_gt t 0 with h₀|h₀
    · unfold denom
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h₀ (sub_nonneg.mpr H')]
    · unfold denom
      nlinarith [mul_nonneg h₀.le H]

private def radial (i : Fin (n+1)) (x : Weights n) : Weights n :=
  fun j => if j = i then 0 else x j / denom (x i)

private theorem radial_smooth (i : Fin (n+1)) (r : ℕ) : ContDiff ℝ r (radial i) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = i
  · simpa [radial,h] using (contDiff_const : ContDiff ℝ r (fun _ : Weights n => (0:ℝ)))
  · simp only [radial,if_neg h]
    have hd : ContDiff ℝ r (fun x : Weights n => denom (x i)) := by unfold denom; fun_prop
    have hn : ContDiff ℝ r (fun x : Weights n => x j) := by fun_prop
    exact hn.div hd (fun x => (denom_pos (x i)).ne')

private theorem radial_self {x : Weights n} (i : Fin (n+1)) (hi : x i = 0) : radial i x = x := by
  ext j
  by_cases h : j = i <;> simp [radial,h,hi,denom]

private theorem radial_mem (i : Fin (n+1)) {x : Weights n} (hx : x ∈ simplex n) (hi : gate (x i) ≠ 0) :
    radial i x ∈ simplex n := by
  have hl : x i < 1/2 := by
    by_contra! h
    apply hi
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hD : denom (x i) = 1-x i := by
    rw [denom,Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  refine ⟨fun j => ?_,?_⟩
  · by_cases h : j = i <;> simp [radial,h,div_nonneg (hx.1 j) (denom_pos _).le]
  · change ∑ j, (if j = i then 0 else x j / denom (x i)) = 1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [ite_true,add_zero]
    rw [Finset.sum_congr rfl (g := fun j => x j / denom (x i)) (fun j hj =>
      if_neg (Finset.mem_erase.mp hj).1),← Finset.sum_div,div_eq_one_iff_eq (denom_pos _).ne',hD]
    have hh := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
    rw [hx.2] at hh
    linarith

private def correct (i : Fin (n+1)) (u f : Weights n → E) (x : Weights n) :=
  f x + gate (x i) • (u (radial i x) - f (radial i x))

private theorem correct_smooth (i : Fin (n+1)) {u f : Weights n → E} {r : ℕ}
    (hu : ContDiff ℝ r u) (hf : ContDiff ℝ r f) : ContDiff ℝ r (correct i u f) := by
  apply hf.add
  exact (by unfold gate; fun_prop : ContDiff ℝ r (fun x : Weights n => gate (x i))).smul
    ((hu.comp (radial_smooth i r)).sub (hf.comp (radial_smooth i r)))

private theorem correct_on_face (i : Fin (n+1)) (u f : Weights n → E) {x} (hi : x i = 0) :
    correct i u f x = u x := by
  simp [correct,gate,hi,radial_self i hi,Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 2)]

private theorem correct_preserves (i j : Fin (n+1)) {u f v : Weights n → E}
    (hf : ∀ x ∈ simplex n, x j = 0 → f x = v x)
    (hu : ∀ x ∈ simplex n, x i = 0 → x j = 0 → u x = v x)
    {x} (hx : x ∈ simplex n) (hj : x j = 0) : correct i u f x = v x := by
  by_cases h : gate (x i) = 0
  · simp [correct,h,hf x hx hj]
  · have hy := radial_mem i hx h
    have hyi : radial i x i = 0 := by simp [radial]
    have hyj : radial i x j = 0 := by simp [radial,hj]
    simp [correct,hu _ hy hyi hyj,hf _ hy hyj,hf x hx hj]

private theorem correct_bound (i : Fin (n+1)) {u f : Weights n → E} {s : BarySimplex n → E}
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hf : ∀ x : BarySimplex n, ‖f x.val - s x‖ ≤ A)
    (hu : ∀ x : BarySimplex n, x.val i = 0 → ‖u x.val - s x‖ ≤ δ)
    (x : BarySimplex n) : ‖correct i u f x.val - s x‖ ≤ 2*A+δ := by
  by_cases h : gate (x.val i) = 0
  · simp only [correct,h,zero_smul,add_zero]
    linarith [hf x]
  · let y : BarySimplex n := ⟨_,radial_mem i x.property h⟩
    have hi : y.val i = 0 := by simp [y,radial]
    have e : ‖u y.val - f y.val‖ ≤ δ + A :=
      calc ‖u y.val - f y.val‖ = dist (u y.val) (f y.val) := (dist_eq_norm _ _).symm
           _ ≤ dist (u y.val) (s y) + dist (s y) (f y.val) := dist_triangle _ _ _
           _ ≤ δ + A := by rw [dist_comm (s y),dist_eq_norm,dist_eq_norm]; exact add_le_add (hu y hi) (hf y)
    have coeff : ‖gate (x.val i)‖ ≤ 1 := by
      rw [gate,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    rw [correct,add_sub_right_comm]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul]
      exact (add_le_add (hf x) ((mul_le_of_le_one_left (norm_nonneg _) coeff).trans e)).trans (by linarith))

/-- Smooth, mutually consistent values prescribed on the faces can be imposed
simultaneously. The uniform error stays controlled by the dimension. -/
theorem impose_faces (s : BarySimplex n → E) (u : Fin (n+1) → Weights n → E)
    (hsmooth : ∀ i (r : ℕ), ContDiff ℝ r (u i))
    (hcompat : ∀ i j (x : BarySimplex n), x.val i = 0 → x.val j = 0 → u i x.val = u j x.val)
    (δ : ℝ) (hδ : 0 ≤ δ) (hub : ∀ i (x : BarySimplex n), x.val i = 0 → ‖u i x.val - s x‖ ≤ δ)
    (f : Weights n → E) (hf : ∀ r : ℕ, ContDiff ℝ r f)
    (hfb : ∀ x : BarySimplex n, ‖f x.val - s x‖ ≤ δ) :
    ∃ g : Weights n → E, (∀ r : ℕ, ContDiff ℝ r g) ∧
      (∀ i (x : BarySimplex n), x.val i = 0 → g x.val = u i x.val) ∧
      ∀ x : BarySimplex n, ‖g x.val - s x‖ ≤ 3^(n+1) * δ := by
  classical
  have make (T : Finset (Fin (n+1))) : ∃ g : Weights n → E, (∀ r : ℕ, ContDiff ℝ r g) ∧
      (∀ j ∈ T, ∀ x : BarySimplex n, x.val j = 0 → g x.val = u j x.val) ∧
      ∀ x : BarySimplex n, ‖g x.val - s x‖ ≤ 3^T.card * δ := by
    induction T using Finset.induction_on with
    | empty => exact ⟨f,hf,by simp,by simpa using hfb⟩
    | @insert i T hi ih =>
      obtain ⟨g,hg,hr,hb⟩ := ih
      refine ⟨correct i (u i) g,fun r => correct_smooth i (hsmooth i r) (hg r),?_,?_⟩
      · intro j hj x hx
        rcases Finset.mem_insert.mp hj with he|hj
        · subst j
          exact correct_on_face i _ _ hx
        · exact correct_preserves i j (fun y hy => hr j hj ⟨y,hy⟩)
            (fun y hy => hcompat i j ⟨y,hy⟩) x.property hx
      · intro x
        have hn : (1:ℝ) ≤ 3^T.card := one_le_pow₀ (by norm_num)
        have h := correct_bound i (mul_nonneg (by positivity) hδ) hδ hb (hub i) x
        rw [Finset.card_insert_of_notMem hi,pow_succ]
        nlinarith [mul_nonneg (sub_nonneg.mpr hn) hδ]
  obtain ⟨g,hg,hr,hb⟩ := make Finset.univ
  exact ⟨g,hg,fun i => hr i (Finset.mem_univ _),by simpa using hb⟩

end
end OMA.SmoothRelativeApprox
