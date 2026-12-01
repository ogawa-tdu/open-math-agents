import HodgeFermatGlobalResidue

/-! # Covariance of the homogeneous residue component -/
namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture
noncomputable section
set_option maxRecDepth 4096

private def rows (z : V) (v : Fin 4 → V) (i : Fin 4) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.vecCons z (Matrix.vecCons (normal z) (Matrix.vecCons (antiDirection z (v i)) (i.removeNth v)))

private def diag (c a : ℂ) : Fin 6 → ℂ :=
  ![c, star c ^ 2, star c * star a, a, a, a]

private def first (b : Fin 4 → ℂ) (i : Fin 4) : Fin 6 → ℂ :=
  Matrix.vecCons 0 (Matrix.vecCons 0 (Matrix.vecCons 0 (i.removeNth b)))

private def second (c b : ℂ) : Fin 6 → ℂ := Pi.single 2 (star c * star b)

private def change (c a : ℂ) (b : Fin 4 → ℂ) (i : Fin 4) : Matrix (Fin 6) (Fin 6) ℂ :=
  fun k l => (if l = k then diag c a k else 0) +
    (if l = 0 then first b i k else 0) + (if l = 1 then second c (b i) k else 0)

private theorem det_change (c a : ℂ) (b : Fin 4 → ℂ) (i : Fin 4) :
    (change c a b i).det = (c * star c ^ 3) * (a ^ 3 * star a) := by
  have hl : (change c a b i).IsLowerTriangular := by
    intro k l h
    change k < l at h
    have h0 : l ≠ 0 := fun e => (Fin.not_lt_zero k) (e ▸ h)
    by_cases he : l = 1
    · subst l
      have hk : k = 0 := Fin.ext (by have : k.val < 1 := h; omega)
      simp [change,hk,second]
    · simp [change,ne_of_gt h,h0,he]
  rw [Matrix.det_of_isLowerTriangular _ hl]
  simp [Fin.prod_univ_succ,change,diag,first,second,Pi.single_apply]
  ring

private theorem rows_change (z : V) (v : Fin 4 → V) (c a : ℂ) (b : Fin 4 → ℂ) (i : Fin 4) :
    rows (c • z) (fun j => a • v j + b j • z) i = change c a b i * rows z v i := by
  funext k l
  simp only [Matrix.mul_apply,change,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  fin_cases k <;>
    (simp [rows,diag,first,second,normal,antiDirection_apply,Fin.removeNth,
      Pi.smul_apply,smul_eq_mul,mul_pow]; try ring)

/-- Scalar changes of the three holomorphic directions and the conjugate
direction act with weights three and one. Arbitrary radial changes in the
four tangent lifts have no effect. -/
theorem numerator_change (z : V) (v : Fin 4 → V) (c a : ℂ) (b : Fin 4 → ℂ) :
    numerator (c • z) (fun j => a • v j + b j • z) =
      (c * star c ^ 3) * (a ^ 3 * star a) * numerator z v := by
  simp only [numerator_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (-1 : ℤ)^i.val • (rows (c • z) (fun j => a • v j + b j • z) i).det = _
  rw [rows_change,Matrix.det_mul,det_change]
  simp [zsmul_eq_mul,rows]
  ring

theorem mass_smul (a : ℂ) (z : V) : mass (a • z) = Complex.normSq a ^ 2 * mass z := by
  simp [mass,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem numerator_lift (z : V) (v : Fin 4 → V) (a : ℂ) (b : Fin 4 → ℂ) :
    numerator (a • z) (fun j => a • v j + b j • z) =
      (Complex.normSq a : ℂ)^4 * numerator z v := by
  rw [numerator_change,Complex.normSq_eq_conj_mul_self]
  change _ = (star a * a)^4 * _
  ring

theorem homogeneous_type (z : V) (v : Fin 4 → V) (a : ℂ) :
    homogeneous z (fun j => a • v j) = (a^3 * star a) * homogeneous z v := by
  have h := numerator_change z v 1 a (fun _ => 0)
  simp only [one_smul,zero_smul,add_zero,star_one,one_pow,mul_one,one_mul] at h
  change (2/9 : ℂ) / (mass z : ℂ)^2 * numerator z (fun j => a • v j) =
    _ * ((2/9 : ℂ) / (mass z : ℂ)^2 * numerator z v)
  rw [h]; ring

end
end OMA.FermatFourfold.Pham.GlobalResidue
