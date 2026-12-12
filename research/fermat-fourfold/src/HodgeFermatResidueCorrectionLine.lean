import HodgeFermatGlobalResidueMeridian
import HodgeFermatResidueNegativeDegree

/-! The coefficient of the (4,0) correction in the adjunction frame is a
smooth section of degree −3. Its restriction to one explicit cubic line
is not holomorphic. -/
namespace OMA.FermatFourfold.Pham.CanonicalVanishing
open GlobalResidue
noncomputable section

def correctionCoefficient (z : V) : ℂ :=
  (-2/9 : ℂ) * contraction z / (GlobalResidue.mass z : ℂ)^2

theorem correctionCoefficient_scale {a : ℂ} (ha : a ≠ 0) {z : V} (hz : z ≠ 0) :
    correctionCoefficient (a • z) = (a⁻¹)^3 * correctionCoefficient z := by
  have hs : star a ≠ 0 := by simpa using ha
  have hm : (GlobalResidue.mass z : ℂ) ≠ 0 := by
    exact_mod_cast mt (mass_eq_zero_iff z).mp hz
  simp only [correctionCoefficient,contraction_smul,mass_smul,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.normSq_eq_conj_mul_self]
  change -2/9 * (a * star a^4 * contraction z) / ((star a * a)^2 * (GlobalResidue.mass z : ℂ))^2 = _
  field_simp

theorem correctionCoefficient_continuousAt {z : V} (hz : z ≠ 0) :
    ContinuousAt correctionCoefficient z := by
  have hm : (GlobalResidue.mass z : ℂ) ≠ 0 := by exact_mod_cast mt (mass_eq_zero_iff z).mp hz
  exact (continuousAt_const.mul (contraction_smooth 1).continuous.continuousAt).div
    ((Complex.continuous_ofReal.comp (mass_smooth 1).continuous).continuousAt.pow 2) (pow_ne_zero _ hm)

def lineBase : V := ![3,-6,4,5,0,0]
def lineDirection : V := ![0,0,0,0,1,-1]

/-- The two disjoint coordinate blocks give a line on the actual cubic by
3³ + 4³ + 5³ = 6³ and cancellation of the two varying coordinates. -/
theorem correction_line_on_cubic (a b : ℂ) : (∑ i, (a*lineBase i+b*lineDirection i)^3) = 0 := by
  simp [lineBase,lineDirection,Fin.sum_univ_succ]
  ring

theorem correctionCoefficient_base_ne_zero : correctionCoefficient lineBase ≠ 0 := by
  have hb : lineBase ≠ 0 := fun h => (by norm_num : (3:ℂ) ≠ 0) (congrFun h 0)
  have hm : (GlobalResidue.mass lineBase : ℂ) ≠ 0 := by exact_mod_cast mt (mass_eq_zero_iff _).mp hb
  apply div_ne_zero (mul_ne_zero (by norm_num) ?_) (pow_ne_zero _ hm)
  norm_num [contraction,lineBase,Fin.sum_univ_succ,map_ofNat]

/-- Already on this particular rational line the smooth canonical
coefficient cannot be an entire function of the affine coordinate. -/
theorem correctionCoefficient_line_not_holomorphic :
    ¬ Differentiable ℂ (fun t : ℂ => correctionCoefficient (lineBase + t • lineDirection)) := by
  intro hf
  have hn (s : ℂ) : lineDirection + s • lineBase ≠ 0 := by
    intro h
    have he := congrFun h (4 : Fin 6)
    change (1 : ℂ) + s*0 = 0 at he
    norm_num at he
  have hc : Continuous (fun s : ℂ => lineDirection + s • lineBase) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont : ContinuousAt (fun s : ℂ => correctionCoefficient (lineDirection + s • lineBase)) 0 :=
    (correctionCoefficient_continuousAt (hn 0)).comp
      (f := fun s : ℂ => lineDirection + s • lineBase) hc.continuousAt
  have ht (t : ℂ) (h : t ≠ 0) : correctionCoefficient (lineBase + t • lineDirection) =
      (t⁻¹)^(2+1) * correctionCoefficient (lineDirection + t⁻¹ • lineBase) := by
    have he : t • (lineDirection + t⁻¹ • lineBase) = lineBase + t • lineDirection := by
      rw [smul_add,smul_smul,mul_inv_cancel₀ h,one_smul,add_comm]
    simpa only [he] using correctionCoefficient_scale h (hn t⁻¹)
  exact correctionCoefficient_base_ne_zero (by
    simpa only [zero_smul,add_zero] using negative_degree_on_line 2 hf hcont ht 0)

end
end OMA.FermatFourfold.Pham.CanonicalVanishing
