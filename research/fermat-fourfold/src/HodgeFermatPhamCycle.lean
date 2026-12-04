import HodgeFermatSmoothLine
import HodgeFermatSymmetry
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The alternating affine Fermat chamber as an official smooth four-cycle

The five affine coordinates are squared barycentric weights, with diagonal
cube-root phases. The last projective coordinate is the negative cube root of
the sum of their cubes. The sixth-power sum stays strictly positive on the
whole affine parameter space, giving the global smooth extensions required
by the problem. On the face opposite vertex i the i-th phase has no effect.
-/

namespace OMA.FermatFourfold.Pham

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

noncomputable section

def bary (x : Param 4) : Fin 5 → ℝ := Fin.cons (1 - ∑ j, x j) x

theorem bary_sum (x : Param 4) : ∑ i, bary x i = 1 := by
  simp [bary, Fin.sum_univ_succ]

theorem bary_smooth (r : ℕ) (i : Fin 5) : ContDiff ℝ r (fun x => bary x i) := by
  cases i using Fin.cases with
  | zero =>
    change ContDiff ℝ _ (fun x : Param 4 => 1 - ∑ j, x j)
    exact contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)
  | succ i => exact contDiff_apply ℝ ℝ i

def mass (x : Param 4) : ℝ := ∑ i, bary x i ^ 6

theorem mass_pos (x : Param 4) : 0 < mass x := by
  obtain ⟨i,hi⟩ : ∃ i, bary x i ≠ 0 := by
    by_contra! h
    simpa [h] using bary_sum x
  exact Finset.sum_pos' (fun j _ => Even.pow_nonneg (by decide : Even 6) _) ⟨i,
    Finset.mem_univ _, lt_of_le_of_ne (Even.pow_nonneg (by decide : Even 6) _) (pow_ne_zero 6 hi).symm⟩

def height (x : Param 4) := mass x ^ (1/3 : ℝ)

private theorem height_cube (x : Param 4) : height x ^ 3 = mass x := by
  rw [height, ← Real.rpow_mul_natCast (mass_pos x).le]
  norm_num

theorem height_smooth (r : ℕ) : ContDiff ℝ r height :=
  (ContDiff.sum (fun i _ => (bary_smooth r i).pow 6)).rpow_const_of_ne (fun x => (mass_pos x).ne')

def phase (s : Finset (Fin 5)) (i : Fin 5) : ℂ := if i ∈ s then cubicRoot else 1

private theorem phase_cube (s : Finset (Fin 5)) (i : Fin 5) : phase s i ^ 3 = 1 := by
  unfold phase
  split <;> simp [primitive_cubicRoot.pow_eq_one]

def lift (s : Finset (Fin 5)) (x : Param 4) : Fin 6 → ℂ :=
  Fin.snoc (fun i => phase s i * (bary x i : ℂ) ^ 2) (-(height x : ℂ))

private theorem lift_last (s : Finset (Fin 5)) (x : Param 4) :
    lift s x (Fin.last 5) = -(height x : ℂ) := Fin.snoc_last ..

private theorem lift_ne (s : Finset (Fin 5)) (x : Param 4) : lift s x ≠ 0 := by
  intro h
  have e := congrFun h (Fin.last 5)
  have hn : height x ≠ 0 := (Real.rpow_pos_of_pos (mass_pos x) _).ne'
  rw [lift_last] at e
  exact hn (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp e))

private theorem lift_cubic (s : Finset (Fin 5)) (x : Param 4) : ∑ i, lift s x i ^ 3 = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [lift, Fin.snoc_castSucc, mul_pow, phase_cube, one_mul, ← pow_mul]
  have h := congrArg Complex.ofReal (height_cube x)
  push_cast [mass] at h
  norm_num at h ⊢
  linear_combination -h

private theorem lift_smooth (s : Finset (Fin 5)) (r : ℕ) : ContDiff ℝ r (lift s) := by
  have castReal (f : Param 4 → ℝ) (hf : ContDiff ℝ r f) :
      ContDiff ℝ r (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  apply contDiff_pi.mpr
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [lift_last]
    exact (castReal _ (height_smooth r)).neg
  | cast i =>
    simp only [lift, Fin.snoc_castSucc]
    exact contDiff_const.mul ((castReal _ (bary_smooth r i)).pow 2)

def affine (t : BarySimplex 4) : Param 4 := fun i => t.val i.succ

theorem bary_affine (t : BarySimplex 4) : bary (affine t) = t.val := by
  funext i
  cases i using Fin.cases with
  | zero =>
    have h := t.property.2
    rw [Fin.sum_univ_succ] at h
    change 1 - ∑ j : Fin 4, t.val j.succ = t.val 0
    linarith
  | succ i => rfl

/-- The translate rotating precisely the coordinates in s. The empty set
gives the positive real Fermat chamber on the chart where the last coordinate is −1. -/
def chamber (s : Finset (Fin 5)) : Simplex 4 (HSpace 5) :=
  ⟨fun t => projPt (lift s (affine t)), (SmoothLine.contDiff_projPt_comp _ 1
    (lift_smooth s 1) (lift_ne s)).continuous.comp
    (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val)⟩

theorem chamber_smooth (s : Finset (Fin 5)) : IsSmoothSimplex (chamber s) :=
  ⟨_,fun r => SmoothLine.contDiff_projPt_comp _ _ (lift_smooth s r) (lift_ne s),fun _ => rfl⟩

theorem chamber_mem_cubic (s : Finset (Fin 5)) (t : BarySimplex 4) : chamber s t ∈ cubic :=
  ⟨_, lift_ne s _, rfl, lift_cubic s _⟩

theorem chamber_affine (s : Finset (Fin 5)) (t : BarySimplex 4) :
    chamber s t ∈ OMA.ProjectorCells.points 5 \ OMA.ProjectorCells.hyperplane 5 := by
  refine ⟨⟨_,lift_ne s _,rfl⟩,?_⟩
  rintro ⟨v,hv,he,hv0⟩
  obtain ⟨r,hr⟩ := scalar_multiple_of_projPt_eq hv
    (show projPt (lift s (affine t)) = projPt v from he.symm)
  have e := congrFun hr (Fin.last 5)
  rw [lift_last,Pi.smul_apply,hv0,smul_zero] at e
  exact (Real.rpow_pos_of_pos (mass_pos (affine t)) (1/3)).ne' (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp e))

private def toggle (i : Fin 5) (s : Finset (Fin 5)) := if i ∈ s then s.erase i else insert i s

private theorem face_toggle (s : Finset (Fin 5)) (i : Fin 5) :
    simplexFace (chamber (toggle i s)) i = simplexFace (chamber s) i := by
  ext t : 1
  let u := _root_.stdSimplex.map i.succAbove t
  have hi : u.val i = 0 := by
    change (FunOnFinite.linearMap ℝ ℝ i.succAbove t.val) i = 0
    simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
  apply congrArg projPt
  change lift (toggle i s) (affine u) = lift s (affine u)
  funext j
  induction j using Fin.lastCases with
  | last => rw [lift_last,lift_last]
  | cast j =>
    by_cases h : j = i
    · subst j
      simp [lift, bary_affine, hi]
    · by_cases hs : i ∈ s <;> simp [lift, phase, toggle, hs, h]

/-- Alternating sum of the 32 translates, in the official rational singular chains. -/
def chain : Chain 4 (HSpace 5) := ∑ s : Finset (Fin 5), Finsupp.single (chamber s) ((-1 : ℚ)^s.card)

theorem boundary_chain : boundary 3 chain = 0 := by
  classical
  rw [chain, map_sum]
  simp_rw [boundary_single]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  refine Finset.sum_involution (fun s _ => toggle i s) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro s _
    rw [face_toggle, ← Finsupp.single_add, ← add_mul]
    have h : (-1 : ℚ)^s.card + (-1 : ℚ)^(toggle i s).card = 0 := by
      by_cases hs : i ∈ s
      · have hc := Finset.card_erase_add_one hs
        simp only [toggle, if_pos hs]
        nth_rw 1 [← hc]
        rw [pow_succ]; ring
      · simp [toggle, hs, pow_succ]
    rw [h,zero_mul,Finsupp.single_zero]
  · intro s _ _ he
    by_cases hi : i ∈ s <;> simpa [toggle, hi] using congrArg (i ∈ ·) he
  · intro s _
    by_cases hi : i ∈ s <;> simp [toggle,hi]

private theorem single_property {a : Type*} (P : a → Prop) (x : a) (q : ℚ) (hx : P x) :
    ∀ y, (Finsupp.single x q) y ≠ 0 → P y := by
  classical
  intro y h
  by_cases he : x = y
  · exact he ▸ hx
  · simp [he] at h

def cycle : fourCycles cubic :=
  ⟨chain, (chainsIn cubic 4).sum_mem (fun s _ => single_property _ _ _ (chamber_mem_cubic s)), boundary_chain⟩

theorem cycle_smooth : IsSmoothChain cycle.val := by
  change (∑ s : Finset (Fin 5), Finsupp.single (chamber s) ((-1 : ℚ)^s.card)) ∈ smoothChains 5 4
  exact (smoothChains 5 4).sum_mem (fun s _ => single_property _ _ _ (chamber_smooth s))

theorem cycle_affine : ChainIn (OMA.ProjectorCells.points 5 \ OMA.ProjectorCells.hyperplane 5) cycle.val := by
  change chain ∈ chainsIn _ 4
  exact (chainsIn _ 4).sum_mem (fun s _ => single_property _ _ _ (chamber_affine s))

/-- For the all-ones Fermat character, the signed sum of the phase multipliers
is the fifth power of the elementary Pham factor. -/
theorem character_sum :
    (∑ s : Finset (Fin 5), (-1 : ℂ)^s.card * cubicRoot ^ s.card) = (1 - cubicRoot)^5 := by
  simp_rw [← mul_pow]
  simpa [sub_eq_add_neg, add_comm] using
    (Fintype.sum_pow_mul_eq_add_pow (Fin 5) (-cubicRoot) (1 : ℂ))

theorem character_factor_ne_zero : (1 - cubicRoot)^5 ≠ 0 :=
  pow_ne_zero _ (sub_ne_zero.mpr (primitive_cubicRoot.ne_one (by decide)).symm)

/-- The analytic comparison only needs the integral on one chamber and how
its translates transform. This formula uses the official simplex period. -/
theorem cycle_period (ω : AmbientForm (HSpace 5) 4)
    (translates : ∀ s, simplexPeriod ω (chamber s) = cubicRoot ^ s.card * simplexPeriod ω (chamber ∅)) :
    period ω cycle.val = (1 - cubicRoot)^5 * simplexPeriod ω (chamber ∅) := by
  change period ω chain = _
  rw [← periodLinear_apply, chain, map_sum, ← character_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  simp [periodLinear, translates s, Algebra.smul_def, mul_assoc]

end
end OMA.FermatFourfold.Pham
