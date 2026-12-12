import HodgeFermatGlobalResidueMixed
import HodgeFermatBettiCycles

/-! Diagonal cube-root symmetries of the ambient mixed residue form. -/
namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture
noncomputable section
set_option maxRecDepth 4096

private theorem weight_normSq (j : Monomial) (i : Fin 6) : Complex.normSq (unitWeight j i) = 1 := by
  simp [Complex.normSq_eq_norm_sq,unitWeight,norm_pow,primitive_cubicRoot.norm'_eq_one (by decide)]

private theorem weight_unit (j : Monomial) (i : Fin 6) : unitWeight j i * star (unitWeight j i) = 1 := by
  change unitWeight j i * (starRingEnd ℂ) (unitWeight j i) = 1
  rw [Complex.mul_conj,weight_normSq,Complex.ofReal_one]

private theorem weight_cube (j : Monomial) (i : Fin 6) : unitWeight j i ^ 3 = 1 := by
  rw [unitWeight,← pow_mul,Nat.mul_comm,pow_mul,primitive_cubicRoot.pow_eq_one,one_pow]

private theorem weight_star_sq (j : Monomial) (i : Fin 6) : star (unitWeight j i)^2 = unitWeight j i := by
  let w := unitWeight j i
  calc
    star w ^ 2 = w ^ 3 * star w ^ 2 := by rw [weight_cube,one_mul]
    _ = w * (w * star w)^2 := by ring
    _ = w := by rw [weight_unit]; ring

private theorem weight_product (j : Monomial) : (∏ i : Fin 6, unitWeight j i) = monomialValue j := by
  simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty,mul_one]
  change _ * (_ * (_ * (_ * (_ * (cubicRoot ^ 0))))) = _
  rw [pow_zero,mul_one]
  rfl

private theorem mass_scaled (j : Monomial) (z : V) : mass (scaled j z) = mass z := by
  simp only [mass,scaled,map_mul,weight_normSq,one_mul]

private theorem contraction_scaled (j : Monomial) (z : V) : contraction (scaled j z) = contraction z := by
  apply Finset.sum_congr rfl
  intro i _
  have h : unitWeight j i * star (unitWeight j i)^4 = 1 := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,weight_star_sq,← pow_succ',weight_cube]
  change (unitWeight j i * z i) * star (unitWeight j i * z i)^4 = _
  rw [star_mul',mul_pow]
  linear_combination z i * star (z i)^4 * h

private theorem normal_scaled (j : Monomial) (z : V) : normal (scaled j z) = scaled j (normal z) := by
  funext i
  simp only [normal,scaled,star_mul',mul_pow,weight_star_sq]

private theorem anti_scaled (j : Monomial) (z w : V) :
    antiDirection (scaled j z) (scaled j w) = scaled j (antiDirection z w) := by
  funext i
  simp only [antiDirection_apply,scaled,star_mul']
  linear_combination star (z i) * star (w i) * weight_star_sq j i

private theorem det_scaled (j : Monomial) (M : Fin 6 → V) :
    Matrix.det (fun k => scaled j (M k)) = monomialValue j * Matrix.det M := by
  rw [← weight_product]
  exact Matrix.det_mul_row (unitWeight j) M

private theorem scaled_cons {n : ℕ} (j : Monomial) (u : V) (v : Fin n → V) :
    Matrix.vecCons (scaled j u) (fun k => scaled j (v k)) = fun k => scaled j (Matrix.vecCons u v k) := by
  funext k
  cases k using Fin.cases <;> rfl

private theorem baseFour_scaled (j : Monomial) (z : V) (v : Fin 4 → V) :
    baseFour (scaled j z) (fun k => scaled j (v k)) = monomialValue j * baseFour z v := by
  simp only [baseFour_apply,normal_scaled,scaled_cons,det_scaled]

private theorem numerator_scaled (j : Monomial) (z : V) (v : Fin 4 → V) :
    numerator (scaled j z) (fun k => scaled j (v k)) = monomialValue j * numerator z v := by
  simp only [numerator_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : i.removeNth (fun k => scaled j (v k)) = fun k => scaled j (i.removeNth v k) := rfl
  simp only [normal_scaled,anti_scaled,h,scaled_cons,det_scaled,zsmul_eq_mul]
  ring

private theorem correctionNumerator_scaled (j : Monomial) (z : V) (v : Fin 4 → V) :
    correctionNumerator (scaled j z) (fun k => scaled j (v k)) =
      monomialValue j * correctionNumerator z v := by
  simp only [correctionNumerator,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    contraction_scaled,baseFour_scaled]
  ring

private theorem column_translate (j : Monomial) (i : Fin 6) (p : HSpace 5) :
    column i (translate j p) = star (unitWeight j i) • scaled j (column i p) := by
  funext k
  change (unitWeight j k * star (unitWeight j i)) * p (k,i) = star (unitWeight j i) * (unitWeight j k * p (k,i))
  ring

private theorem column_mass (j : Monomial) (i : Fin 6) (p : HSpace 5) :
    mass (column i (translate j p)) = mass (column i p) := by
  rw [column_translate,mass_smul,mass_scaled]
  simp [Complex.normSq_eq_norm_sq,unitWeight,norm_pow,primitive_cubicRoot.norm'_eq_one (by decide)]

private theorem diagonal_entry (j : Monomial) (p : HSpace 5) (i : Fin 6) :
    translate j p (i,i) = p (i,i) := by
  simp only [translate,weight_unit,one_mul]

private theorem starWeight_normSq (j : Monomial) (i : Fin 6) :
    Complex.normSq (star (unitWeight j i)) = 1 := by
  simp [Complex.normSq_eq_norm_sq,unitWeight,norm_pow,primitive_cubicRoot.norm'_eq_one (by decide)]

attribute [local irreducible] numerator correctionNumerator

private theorem column_numerator (j : Monomial) (i : Fin 6) (p : HSpace 5) (v : Fin 4 → HSpace 5) :
    numerator (column i (translate j p)) (fun k => column i (translate j (v k))) =
      monomialValue j * numerator (column i p) (fun k => column i (v k)) := by
  have h := numerator_lift (scaled j (column i p)) (fun k => scaled j (column i (v k)))
    (star (unitWeight j i)) (fun _ => 0)
  simp only [zero_smul,add_zero,numerator_scaled] at h
  simp only [column_translate]
  simpa only [starWeight_normSq,Complex.ofReal_one,one_pow,one_mul] using h

private theorem column_correctionNumerator (j : Monomial) (i : Fin 6) (p : HSpace 5) (v : Fin 4 → HSpace 5) :
    correctionNumerator (column i (translate j p)) (fun k => column i (translate j (v k))) =
      monomialValue j * correctionNumerator (column i p) (fun k => column i (v k)) := by
  have h := correctionNumerator_lift (scaled j (column i p)) (fun k => scaled j (column i (v k)))
    (star (unitWeight j i)) (fun _ => 0)
  simp only [zero_smul,add_zero,correctionNumerator_scaled] at h
  simp only [column_translate]
  simpa only [starWeight_normSq,Complex.ofReal_one,one_pow,one_mul] using h

/-- The global smooth ambient form transforms by the product of the five
coordinate characters, on arbitrary projector matrices and tangent vectors. -/
theorem mixed_translate (j : Monomial) (p : HSpace 5) (v : Fin 4 → HSpace 5) :
    mixed (translate j p) (fun k => translate j (v k)) = monomialValue j * mixed p v := by
  simp only [mixed,Pi.add_apply,ContinuousAlternatingMap.add_apply,form,correction,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def,column_numerator,column_correctionNumerator,
    denominator,thirdDenominator,column_mass,diagonal_entry,← Finset.mul_sum]
  ring

end
end OMA.FermatFourfold.Pham.GlobalResidue
