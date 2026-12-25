import HSPNormal

/-! Quantitative stability of conjugate congruence. Bounds are entrywise
and hence apply directly to the coordinate coefficients used in the PDE. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open scoped Matrix
variable {d : ℕ} {δ : ℝ} {D X Y : Matrix (Fin d) (Fin d) ℂ}

def NearUnitary (δ : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ r l, ‖(X * Xᴴ - 1) r l‖ ≤ δ

private theorem entry_square (D : Matrix (Fin d) (Fin d) ℂ) (r k : Fin d) :
    ‖D r k‖ ^ 2 ≤ 1 + ‖(D * Dᴴ - 1) r r‖ := by
  have h : (D * Dᴴ) r r = ((∑ k, ‖D r k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sum]
  refine (Finset.single_le_sum (f := fun l => ‖D r l‖ ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ k)).trans ?_
  rw [Matrix.sub_apply,Matrix.one_apply_eq,h]
  have p := Complex.re_le_norm (((∑ l, ‖D r l‖ ^ 2 : ℝ) : ℂ) - 1)
  rw [Complex.sub_re,Complex.ofReal_re,Complex.one_re] at p
  linarith only [p]

private theorem deviation (hd : 0 ≤ δ) (hx : NearUnitary δ X) (hy : NearUnitary δ Y)
    (e : (D * Y) * (D * Y)ᴴ = X * Xᴴ)
    {M : ℝ} (hM : ∀ r k, ‖D r k‖ ≤ M) (r l : Fin d) :
    ‖(D * Dᴴ - 1) r l‖ ≤ δ + (d : ℝ)^2 * δ * M^2 := by
  have hn := (norm_nonneg _).trans (hM r l)
  have hh : D * Dᴴ - 1 = X * Xᴴ - 1 - D * (Y * Yᴴ - 1) * Dᴴ := by
    rw [← e,Matrix.conjTranspose_mul,mul_sub,sub_mul,mul_one]
    simp only [mul_assoc]
    abel
  rw [hh,Matrix.sub_apply]
  refine (norm_sub_le _ _).trans (add_le_add (hx r l) ?_)
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have sum (a : ℝ) : (∑ _ : Fin d, a) = d * a := by simp
  have aux (k : Fin d) : ‖(D * (Y * Yᴴ - 1)) r k‖ ≤ d * (M * δ) := by
    rw [Matrix.mul_apply,← sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (norm_mul_le _ _).trans (mul_le_mul (hM r i) (hy i k) (norm_nonneg _) hn)
  have eq : (d : ℝ)^2 * δ * M^2 = d * (d * (M * δ) * M) := by ring
  rw [eq,← sum]
  refine Finset.sum_le_sum fun k _ => (norm_mul_le _ _).trans ?_
  rw [Matrix.conjTranspose_apply,norm_star]
  exact mul_le_mul (aux k) (hM l k) (norm_nonneg _) (by positivity)

theorem near_unitary_congruence (hd : 0 ≤ δ) (h1 : δ ≤ 1/4) (h2 : (d:ℝ)^2 * δ ≤ 1/4)
    (hx : NearUnitary δ X) (hy : NearUnitary δ Y)
    (e : (D * Y) * (D * Y)ᴴ = X * Xᴴ) :
    NearUnitary ((1 + 2 * (d:ℝ)^2) * δ) D := by
  intro r l
  obtain ⟨⟨u,v⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin d × Fin d => ‖D i.1 i.2‖) ⟨(r,l),Finset.mem_univ _⟩
  have hM (a b : Fin d) : ‖D a b‖ ≤ ‖D u v‖ := hm (a,b) (Finset.mem_univ _)
  have sq : ‖D u v‖^2 ≤ 2 := by
    have h := (entry_square D u v).trans (add_le_add_right (deviation hd hx hy e hM u u) 1)
    linarith only [h,h1,mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖D u v‖)]
  refine (deviation hd hx hy e hM r l).trans ?_
  linarith only [mul_le_mul_of_nonneg_left sq (mul_nonneg (sq_nonneg (d:ℝ)) hd)]

end OMA.HodgeKodaira.Pairing
