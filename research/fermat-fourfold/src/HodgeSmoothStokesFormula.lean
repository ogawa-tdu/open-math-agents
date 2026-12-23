import HodgeSmoothStokes
import HodgeSmoothStokesFaces

/-! Simplex Stokes in positive form degree with complex coefficients and oriented faces. -/
namespace OMA.SmoothStokes
open OMA.S_wp_hodge_conjecture MeasureTheory
noncomputable section

private abbrev S := OMA.S_wp_hodge_conjecture.stdSimplex

def axes (n : ℕ) (i : Fin n) : Param n := Pi.single i 1

private def minor {d : ℕ} (ω : AmbientForm (Param (d+2)) (d+1)) (i : Fin (d+2)) (x : Param (d+2)) :=
  ω x (i.removeNth (axes (d+2)))

private theorem minor_smooth {d : ℕ} {ω : AmbientForm (Param (d+2)) (d+1)} (hω : ContDiff ℝ 1 ω) (i : Fin (d+2)) :
    ContDiff ℝ 1 (minor ω i) :=
  (ContinuousAlternatingMap.apply ℝ (Param (d+2)) ℂ (i.removeNth (axes (d+2)))).contDiff.comp hω

/-- The oriented face integrals of a form on the standard simplex. -/
theorem stokes_standard_of_minors {d : ℕ} (ω : AmbientForm (Param (d+2)) (d+1)) (hω : Differentiable ℝ ω)
    (hminor : ∀ i : Fin (d+2), ContDiff ℝ 1 (fun x => ω x (i.removeNth (axes (d+2))))) :
    (∫ x in S (d+2), extDeriv ω x (axes (d+2))) =
      (∫ y in S (d+1), ω (slope 0 y) (fun j => axes (d+2) j.succ - axes (d+2) 0)) +
        ∑ i : Fin (d+2), (-1 : ℂ)^(i.val+1) *
          ∫ y in S (d+1), ω (i.insertNth 0 y) (i.removeNth (axes (d+2))) := by
  classical
  let D (i : Fin (d+2)) (x : Param (d+2)) := fderiv ℝ (minor ω i) x (axes (d+2) i)
  let A (i : Fin (d+2)) (y : Param (d+1)) := minor ω i (slope 0 y)
  let B (i : Fin (d+2)) (y : Param (d+1)) := minor ω i (i.insertNth 0 y)
  have hD (i : Fin (d+2)) : Continuous (D i) :=
    ((hminor i).continuous_fderiv (by decide)).clm_apply continuous_const
  have hA (i : Fin (d+2)) : Continuous (A i) := (hminor i).continuous.comp (continuous_slope 0)
  have hB (i : Fin (d+2)) : Continuous (B i) :=
    (hminor i).continuous.comp (continuous_const.finInsertNth i continuous_id)
  have deriv (x : Param (d+2)) : extDeriv ω x (axes (d+2)) = ∑ i, (-1 : ℂ)^i.val * D i x := by
    simpa +unfoldPartialApp [D,minor] using extDeriv_apply (hω x) (axes (d+2))
  have face (y : Param (d+1)) : ω (slope 0 y) (fun j => axes (d+2) j.succ - axes (d+2) 0) =
      ∑ i, (-1 : ℂ)^i.val * A i y := by
    simpa [A,minor] using sloping_face_eval (ω (slope 0 y)).toAlternatingMap (axes (d+2))
  have each (i : Fin (d+2)) : (∫ x in S (d+2), D i x) = (∫ y in S (d+1), A i y) - ∫ y in S (d+1), B i y := by
    have hu : Continuous (fun y => minor ω i (slope i y)) := (hminor i).continuous.comp (continuous_slope i)
    rw [show (∫ x in S (d+2), D i x) = ∫ y in S (d+1), minor ω i (slope i y) - B i y from
      integral_partial i _ (hminor i),
      integral_sub (hu.continuousOn.integrableOn_compact (compact_simplex (d+1)))
        ((hB i).continuousOn.integrableOn_compact (compact_simplex (d+1))),
      sloping_integral i (minor ω i) (hminor i).continuous]
  simp_rw [deriv,face]
  have hDi (i : Fin (d+2)) : IntegrableOn (fun x => (-1 : ℂ)^i.val * D i x) (S (d+2)) :=
    (continuous_const.mul (hD i)).continuousOn.integrableOn_compact (compact_simplex (d+2))
  have hAi (i : Fin (d+2)) : IntegrableOn (fun x => (-1 : ℂ)^i.val * A i x) (S (d+1)) :=
    (continuous_const.mul (hA i)).continuousOn.integrableOn_compact (compact_simplex (d+1))
  rw [integral_finsetSum Finset.univ (fun i _ => hDi i),integral_finsetSum Finset.univ (fun i _ => hAi i),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_const_mul,each]
  change _ = _ + (-1 : ℂ)^(i.val+1) * (∫ y in S (d+1), B i y)
  rw [pow_succ]
  ring

theorem stokes_standard {d : ℕ} (ω : AmbientForm (Param (d+2)) (d+1)) (hω : ContDiff ℝ 1 ω) :
    (∫ x in S (d+2), extDeriv ω x (axes (d+2))) =
      (∫ y in S (d+1), ω (slope 0 y) (fun j => axes (d+2) j.succ - axes (d+2) 0)) +
        ∑ i : Fin (d+2), (-1 : ℂ)^(i.val+1) *
          ∫ y in S (d+1), ω (i.insertNth 0 y) (i.removeNth (axes (d+2))) :=
  stokes_standard_of_minors ω (hω.differentiable (by decide)) (minor_smooth hω)

end
end OMA.SmoothStokes
