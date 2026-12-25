import HSPMatch
import HSPRegularGram
/-! Construct the actual scalar and matrix coefficients from one cutoff.
The inverse metric defect is only required on its support. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}

open LocalEnergy
variable (P : WeightedCover p) (C : ∀ j : ↥p, Chart j.val) (i : ↥p)
variable {χ : HChartSpace d → ℝ}

theorem supported_cont {f : HChartSpace d → ℂ}
    (h : ContinuousOn f (Active P i)) (ha : tsupport χ ⊆ Active P i)
    (z : ∀ x ∉ tsupport χ, f x = 0) :
    Continuous f ∧ tsupport f ⊆ tsupport χ := by
  have sub : tsupport f ⊆ tsupport χ :=
    closure_minimal (fun x hx => by by_contra hn; exact hx (z x hn)) (isClosed_tsupport _)
  refine ⟨continuous_iff_continuousAt.mpr (fun x => ?_),sub⟩
  by_cases hx : x ∈ tsupport χ
  · exact h.continuousAt ((active_open P i).mem_nhds (ha hx))
  · exact continuousAt_const.congr
      (notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport f from fun a => hx (sub a))).symm

def sourceRow (χ : HChartSpace d → ℝ) : Option (Fin d) → HChartSpace d → ℂ
  | none => fun x => (χ x : ℂ) * vol P C i x
  | some l => fun x => -∑ j, grad χ j x * gram P C i x j l

def raisedMatrix (χ : HChartSpace d → ℝ) : Fields d :=
  fun j l x => (χ x : ℂ) * gram P C i x j l

theorem source_props (hc : ContDiff ℝ ∞ χ) (ha : tsupport χ ⊆ Active P i)
    (l : Option (Fin d)) : Continuous (sourceRow P C i χ l) ∧
      tsupport (sourceRow P C i χ l) ⊆ tsupport χ := by
  apply supported_cont P i _ ha
  · intro x hx
    have e : χ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    have de : (fun u => (χ u : ℂ)) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with u hu
      simp [hu]
    cases l <;> simp [sourceRow,e,grad,dz,de.fderiv_eq]
  · cases l with
    | none =>
      exact (Complex.continuous_ofReal.comp hc.continuous).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn (vol_cont P C i))
    | some l =>
      have h : ∀ k : ℕ, ContDiff ℝ k χ := fun _ => hc.of_le (WithTop.coe_le_coe.mpr le_top)
      exact (continuousOn_finsetSum _ fun j _ =>
        (smooth_grad h j 0).continuous.continuousOn.mul (gram_cont P C i j l)).neg

theorem raised_props (hc : ContDiff ℝ ∞ χ) (ha : tsupport χ ⊆ Active P i)
    (j l : Fin d) : Continuous (raisedMatrix P C i χ j l) ∧
      tsupport (raisedMatrix P C i χ j l) ⊆ tsupport χ := by
  refine supported_cont P i ?_ ha ?_
  · exact (Complex.continuous_ofReal.comp hc.continuous).continuousOn.mul (gram_cont P C i j l)
  · intro x hx
    have e : χ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    simp [raisedMatrix,e]

theorem lower_action (G : Matrix (Fin d) (Fin d) ℂ) (hu : IsUnit G.det)
    (a : ℂ) (z : HChartSpace d) (j : Fin d) :
    (∑ l, a * G j l * z l) -
      (∑ m, (1 - G⁻¹) j m * ∑ l, a * G m l * z l) = a * z j := by
  have eq : G.mulVec z - (1 - G⁻¹).mulVec (G.mulVec z) = z := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec,sub_sub_cancel]
  have e := congrArg (fun v : Fin d → ℂ => a * v j) eq
  simp only [Pi.sub_apply,Matrix.mulVec,dotProduct,mul_sub,Finset.mul_sum] at e
  simp only [Finset.mul_sum]
  apply Eq.trans _ e
  simp only [mul_assoc,mul_left_comm,mul_comm]

theorem realize (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (ha : tsupport χ ⊆ Active P i) (A : Fields d) (D : ℝ)
    (sm : ∀ j l, ∀ m : ℕ, ContDiff ℝ m (A j l))
    (small : ∀ x, sqMat (fun j l => A j l x) ≤ 1/8)
    (lip : ∀ j l x y, ‖A j l x - A j l y‖ ≤ D * dist x y)
    (inv : ∀ x ∈ tsupport χ, ∀ j l, A j l x = (1 - (gramMatrix P C i x)⁻¹) j l) :
    ∃ c : Coefficients P i, c.χ = χ ∧ Realizes c C := by
  have hV := raised_props P C i hc ha
  have hH := source_props P C i hc ha
  refine ⟨⟨χ,hc,hs,ha,A,sm,small,D,lip,raisedMatrix P C i χ,
    fun j l => (hV j l).1,fun j l => (hV j l).2,sourceRow P C i χ,
    fun l => (hH l).1,fun l => (hH l).2,?_⟩,rfl,⟨fun _ _ _ _ => rfl,
    fun _ _ => rfl,fun _ _ _ => rfl⟩⟩
  intro x z j
  by_cases hx : x ∈ tsupport χ
  · simp only [inv x hx]
    exact lower_action (gramMatrix P C i x) (isUnit_iff_ne_zero.mpr
      (gram_det_ne P C i (ha hx))) (χ x) z j
  · have e : χ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    simp [raisedMatrix,e]

end OMA.HodgeKodaira.Pairing
