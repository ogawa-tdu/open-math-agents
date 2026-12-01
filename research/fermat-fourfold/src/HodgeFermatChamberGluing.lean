import HodgeFermatAffineSkeleton
import HodgeFermatSymmetry

/-! # The simplices of the affine Fermat skeleton

Each coordinate has three phase labels. Two labelled simplices meet exactly
along the faces on which their differing labels have weight zero.
-/
namespace OMA.FermatFourfold.AffineSkeleton

noncomputable section

abbrev Labels (n : ℕ) := Fin n → Fin 3
abbrev Weights (n : ℕ) := ↥(_root_.stdSimplex ℝ (Fin n))

private def point (a : Fin 3) (t : ℝ) : ℂ := cubicRoot ^ a.val * (t ^ ((3 : ℝ)⁻¹) : ℝ)

private theorem point_cube (a : Fin 3) {t : ℝ} (ht : 0 ≤ t) : point a t ^ 3 = (t : ℂ) := by
  have h : (t ^ ((3 : ℝ)⁻¹)) ^ 3 = t := by
    simpa using Real.rpow_inv_natCast_pow ht (by decide : (3 : ℕ) ≠ 0)
  have hroot : (cubicRoot ^ a.val)^3 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, primitive_cubicRoot.pow_eq_one, one_pow]
  rw [point, mul_pow, hroot, one_mul, ← Complex.ofReal_pow, h]

private theorem phase_exists {z : ℂ} {t : ℝ} (ht : 0 ≤ t) (h : z ^ 3 = (t : ℂ)) :
    ∃ a : Fin 3, point a t = z := by
  by_cases hzero : t = 0
  · subst t
    obtain rfl : z = 0 := by
      by_contra hn
      exact pow_ne_zero 3 hn (by simpa using h)
    exact ⟨0, by simp [point]⟩
  · let d : ℂ := (t ^ ((3 : ℝ)⁻¹) : ℝ)
    have hd : d ≠ 0 := by
      dsimp [d]
      exact_mod_cast (Real.rpow_pos_of_pos (lt_of_le_of_ne ht (Ne.symm hzero)) ((3 : ℝ)⁻¹)).ne'
    have hc : d ^ 3 = (t : ℂ) := by simpa [point, d] using point_cube 0 ht
    have hu : (z / d) ^ 3 = 1 := by rw [div_pow, h, hc, div_self (by exact_mod_cast hzero)]
    obtain ⟨k, hk, he⟩ := primitive_cubicRoot.eq_pow_of_pow_eq_one hu
    exact ⟨⟨k,hk⟩, (eq_div_iff hd).mp he⟩

def weights {n : ℕ} (x : skeleton n) : Weights n := by
  refine ⟨fun i => (x.val.val i ^ 3).re, fun i => ?_, ?_⟩
  · obtain ⟨r, hr, he⟩ := (mem_skeleton_iff x.val).mp x.property i
    simpa [he] using hr
  · simpa using congrArg Complex.re x.val.property

private theorem cube_eq_weight {n : ℕ} (x : skeleton n) (i : Fin n) :
    x.val.val i ^ 3 = ((weights x).val i : ℂ) := by
  obtain ⟨r, hr, he⟩ := (mem_skeleton_iff x.val).mp x.property i
  simp [weights, he]

/-- Glue one real simplex for each phase vector. -/
def glue {n : ℕ} (p : Labels n × Weights n) : skeleton n := by
  have h (i) := point_cube (p.1 i) (p.2.property.1 i)
  let z : Fibre n := ⟨fun i => point (p.1 i) (p.2.val i), by
    simp only [h, ← Complex.ofReal_sum, p.2.property.2, Complex.ofReal_one]⟩
  exact ⟨z, (mem_skeleton_iff z).mpr fun i => ⟨_, p.2.property.1 i, h i⟩⟩

@[simp] theorem weights_glue {n : ℕ} (p : Labels n × Weights n) : weights (glue p) = p.2 := by
  ext i
  exact congrArg Complex.re (point_cube (p.1 i) (p.2.property.1 i))

theorem glue_surjective (n : ℕ) : Function.Surjective (glue (n := n)) := by
  intro x
  choose a ha using fun i => phase_exists ((weights x).property.1 i) (cube_eq_weight x i)
  exact ⟨(a, weights x), Subtype.ext (Subtype.ext (funext ha))⟩

theorem glue_eq_iff {n : ℕ} (a b : Labels n) (t u : Weights n) :
    glue (a,t) = glue (b,u) ↔ t = u ∧ ∀ i, t.val i ≠ 0 → a i = b i := by
  constructor
  · intro h
    obtain rfl : t = u := by simpa using congrArg weights h
    refine ⟨rfl, ?_⟩
    intro i hi
    have e := congrArg (fun x : skeleton n => x.val.val i) h
    change cubicRoot ^ (a i).val * _ = cubicRoot ^ (b i).val * _ at e
    have hd : ((t.val i ^ ((3 : ℝ)⁻¹) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (lt_of_le_of_ne (t.property.1 i) hi.symm) ((3 : ℝ)⁻¹)).ne'
    exact Fin.ext (primitive_cubicRoot.pow_inj (a i).isLt (b i).isLt (mul_right_cancel₀ hd e))
  · rintro ⟨rfl, h⟩
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change point (a i) _ = point (b i) _
    by_cases hi : t.val i = 0
    · simp [point, hi]
    · rw [h i hi]

theorem glue_continuous (n : ℕ) : Continuous (glue (n := n)) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hlabel : Continuous (fun p : Labels n × Weights n => cubicRoot ^ (p.1 i).val) :=
    (continuous_of_discreteTopology (f := fun a : Labels n => cubicRoot ^ (a i).val)).comp continuous_fst
  have hw : Continuous (fun p : Labels n × Weights n => p.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  exact hlabel.mul (Complex.continuous_ofReal.comp ((Real.continuous_rpow_const (by norm_num : 0 ≤ (3 : ℝ)⁻¹)).comp hw))

/-- The real chamber topology is exactly the quotient topology; for the
fourfold this glues 3⁵ four-simplices with the face identifications above. -/
theorem glue_isQuotientMap (n : ℕ) : Topology.IsQuotientMap (glue (n := n)) :=
  (glue_continuous n).isClosedMap.isQuotientMap (glue_continuous n) (glue_surjective n)

end
end OMA.FermatFourfold.AffineSkeleton
