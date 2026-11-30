import HodgeChernFrames
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace OMA.Chern
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

theorem exists_simplex_log {k : ℕ} (f : Simplex k ℂ) (hn : ∀ t, f t ≠ 0) :
    ∃ g : Simplex k ℂ, ∀ t, Complex.exp (g t) = f t := by
  let a := _root_.stdSimplex.vertex (S := ℝ) (0 : Fin (k+1))
  let _ : ContractibleSpace (BarySimplex k) :=
    (convex_stdSimplex ℝ (Fin (k+1))).contractibleSpace ⟨_,a.property⟩
  let _ : LocallyPathConnectedSpace (BarySimplex k) :=
    (convex_stdSimplex ℝ (Fin (k+1))).locallyPathConnectedSpace
  obtain ⟨g,hg,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (a₀ := a) f (Complex.exp_log (hn a)) (fun t => hn t)
  exact ⟨g,fun t => congrFun hg.2 t⟩

noncomputable def simplexLog {k : ℕ} (f : Simplex k ℂ) (hn : ∀ t, f t ≠ 0) :
    Simplex k ℂ := (exists_simplex_log f hn).choose

theorem exp_simplexLog {k : ℕ} (f : Simplex k ℂ) (hn : ∀ t, f t ≠ 0) (t) :
    Complex.exp (simplexLog f hn t) = f t := (exists_simplex_log f hn).choose_spec t

noncomputable def logIncrement (f : Simplex 1 ℂ) : ℂ := by
  classical
  exact if hn : ∀ t, f t ≠ 0 then
    simplexLog f hn (_root_.stdSimplex.vertex 1) -
    simplexLog f hn (_root_.stdSimplex.vertex 0) else 0

theorem logIncrement_of_log (f g : Simplex 1 ℂ) (hg : ∀ t, Complex.exp (g t) = f t) :
    logIncrement f = g (_root_.stdSimplex.vertex 1) - g (_root_.stdSimplex.vertex 0) := by
  have hn (t) : f t ≠ 0 := hg t ▸ Complex.exp_ne_zero (g t)
  rw [logIncrement,dif_pos hn]
  let G := simplexLog f hn
  have hG (t) : Complex.exp (G t) = f t := exp_simplexLog f hn t
  have hc := Complex.isCoveringMap_exp.const_of_comp (G.continuous.sub g.continuous)
    (fun t t' => Subtype.ext (by change Complex.exp (G t - g t) = Complex.exp (G t' - g t')
                                 simp only [Complex.exp_sub,hG,hg,div_self (hn _)]))
    (_root_.stdSimplex.vertex 1) (_root_.stdSimplex.vertex 0)
  change G _ - G _ = _
  change G _ - g _ = G _ - g _ at hc
  linear_combination hc

theorem logIncrement_mul (f g : Simplex 1 ℂ) (hf : ∀ t, f t ≠ 0) (hg : ∀ t,g t ≠ 0) :
    logIncrement (f*g) = logIncrement f + logIncrement g := by
  obtain ⟨F,hF⟩ := exists_simplex_log f hf
  obtain ⟨G,hG⟩ := exists_simplex_log g hg
  rw [logIncrement_of_log f F hF,logIncrement_of_log g G hG,
    logIncrement_of_log (f*g) (F+G) (fun t => by
      change Complex.exp (F t + G t) = f t * g t
      rw [Complex.exp_add,hF,hG])]
  simp only [ContinuousMap.add_apply]
  ring

theorem logIncrement_const (a : ℂ) (ha : a ≠ 0) :
    logIncrement (ContinuousMap.const _ a) = 0 := by
  rw [logIncrement_of_log (ContinuousMap.const _ a) (ContinuousMap.const _ (Complex.log a))
    (fun _ => Complex.exp_log ha)]
  exact sub_self _

theorem logIncrement_triangle (f : Simplex 2 ℂ) (hf : ∀ t, f t ≠ 0) :
    logIncrement (simplexFace f 0) - logIncrement (simplexFace f 1) +
    logIncrement (simplexFace f 2) = 0 := by
  obtain ⟨g,hg⟩ := exists_simplex_log f hf
  have H (i : Fin 3) := logIncrement_of_log (simplexFace f i) (simplexFace g i)
    (fun t => hg _)
  rw [H,H,H]
  change g (_root_.stdSimplex.map _ _) - g (_root_.stdSimplex.map _ _) -
    (g (_root_.stdSimplex.map _ _) - g (_root_.stdSimplex.map _ _)) +
    (g (_root_.stdSimplex.map _ _) - g (_root_.stdSimplex.map _ _)) = 0
  simp only [_root_.stdSimplex.map_vertex]
  change (g (_root_.stdSimplex.vertex 2) - g (_root_.stdSimplex.vertex 1)) -
    (g (_root_.stdSimplex.vertex 2) - g (_root_.stdSimplex.vertex 0)) +
    (g (_root_.stdSimplex.vertex 1) - g (_root_.stdSimplex.vertex 0)) = 0
  ring

noncomputable def period : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem period_ne : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

noncomputable def periodCoefficient : ℂ →ₗ[ℚ] ℚ :=
  (Module.Projective.exists_dual_eq_one ℚ period_ne).choose

theorem periodCoefficient_period : periodCoefficient period = 1 :=
  (Module.Projective.exists_dual_eq_one ℚ period_ne).choose_spec

end OMA.Chern
