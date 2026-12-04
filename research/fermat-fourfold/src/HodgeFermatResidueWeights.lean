import HodgeFermatResidueCech

/-! # Antiholomorphic differentiation of the coordinate partition

The weights |zᵢ|⁴ add to the normalizing mass. Their normalized
antiholomorphic derivatives turn the Čech three-forms into the explicit
smooth four-form on the cubic cone.
-/
namespace OMA.FermatFourfold.Pham.ResidueCech
open GlobalResidue ContinuousAlternatingMap
noncomputable section
set_option maxRecDepth 4096

def rawWeight (z : V) (i : Fin 6) : ℂ := z i ^ 2 * star (z i)^2
def antiWeight (z v : V) (i : Fin 6) : ℂ := z i^2 * (star (z i) * star (v i))

theorem rawWeight_eq (z : V) (i : Fin 6) : rawWeight z i = (Complex.normSq (z i)^2 : ℝ) := by
  rw [Complex.ofReal_pow,Complex.normSq_eq_conj_mul_self]
  simp only [rawWeight,Complex.star_def,mul_pow]
  ring

theorem sum_rawWeight (z : V) : ∑ i, rawWeight z i = (GlobalResidue.mass z : ℂ) := by
  simp only [rawWeight_eq,GlobalResidue.mass,Complex.ofReal_sum]

theorem reconstruct_normal (z : V) : ∑ i, rawWeight z i • coordinateNormal z i = normal z := by
  classical
  funext k
  simp only [Finset.sum_apply,Pi.smul_apply,coordinateNormal,Pi.single_apply,smul_eq_mul,
    mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,normal,rawWeight]
  by_cases h : z k = 0
  · simp [h]
  · field_simp

theorem reconstruct_anti (z v : V) : ∑ i, antiWeight z v i • coordinateNormal z i = antiDirection z v := by
  classical
  funext k
  rw [antiDirection_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,coordinateNormal,Pi.single_apply,smul_eq_mul,
    mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,antiWeight]
  by_cases h : z k = 0
  · simp [h]
  · field_simp

/-- The (0,1) part of a scalar derivative along the complex vector v. -/
def antiD (f : V → ℂ) (z v : V) : ℂ :=
  ((fderiv ℝ f z) v + Complex.I * ((fderiv ℝ f z) (Complex.I • v))) / 2

private theorem weight_direction (z v : V) (i : Fin 6) :
    fderiv ℝ (fun u => rawWeight u i) z v =
      (2 * z i * v i) * star (z i)^2 + z i^2 * (2 * star (z i) * star (v i)) := by
  let e := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℂ) i
  let b := Complex.conjCLE.toContinuousLinearMap.comp e
  have h := ((e.hasFDerivAt (x := z)).pow 2).fun_mul (b.hasFDerivAt.pow 2)
  change fderiv ℝ (fun u => e u ^ 2 * b u ^ 2) z v = _
  rw [h.fderiv]
  simp [e,b]
  ring

theorem antiD_rawWeight (z v : V) (i : Fin 6) :
    antiD (fun a => rawWeight a i) z v = 2 * antiWeight z v i := by
  rw [antiD,weight_direction,weight_direction]
  simp only [antiWeight,Pi.smul_apply,smul_eq_mul,star_mul',Complex.star_def,Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Weighted contraction of the holomorphic three-form on each pair of charts. -/
theorem weighted_overlap (z u : V) (w : Fin 3 → V) :
    ∑ i, ∑ j, rawWeight z i * antiD (fun a => rawWeight a j) z u * overlap z i j w =
      (2/9 : ℂ) * pair z (normal z) (antiDirection z u) w := by
  rw [← reconstruct_normal,← reconstruct_anti]
  simp only [_root_.map_sum,_root_.map_smul,_root_.sum_apply,_root_.smul_apply,
    ContinuousAlternatingMap.sum_apply,coe_smul,Pi.smul_apply,
    smul_eq_mul,overlap,antiD_rawWeight,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The alternating sum of the weighted holomorphic overlap forms gives
the global pure-type coefficient after dividing by the squared mass. -/
theorem homogeneous_eq_cech (z : V) (v : Fin 4 → V) :
    homogeneous z v = (∑ k : Fin 4, (-1 : ℤ)^k.val •
      (∑ i, ∑ j, rawWeight z i * antiD (fun a => rawWeight a j) z (v k) *
        overlap z i j (k.removeNth v))) / (GlobalResidue.mass z : ℂ)^2 := by
  simp only [weighted_overlap,pair_apply,homogeneous,coe_smul,Pi.smul_apply,smul_eq_mul,numerator_apply]
  rw [Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [zsmul_eq_mul]
  ring

end
end OMA.FermatFourfold.Pham.ResidueCech
