import HodgeFermatMartinelliTopFrame
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! Exterior differentiation of the determinant numerator in five affine source
directions. The row of the Hefer form and the four differentiated Leray rows
annihilate the same, nonzero projective displacement. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

abbrev Row := Fin 5 → ℂ

def applyRow (v : Row) : Row →L[ℂ] ℂ :=
  ∑ i, v i • ContinuousLinearMap.proj i

theorem applyRow_eq (v u : Row) : applyRow v u = ∑ i, u i * v i := by
  simp [applyRow, mul_comm]

abbrev determinant := PoleReduction.volume

/-- At row b the 3-form evaluates to det[h,b,db₁,db₂,db₃]. -/
def numerator (h : Row) : Row →L[ℂ] Row [⋀^Fin 3]→L[ℂ] ℂ :=
  (determinant.curryLeft h).curryLeft

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def determinantKernel (h : Row) (b : E → Row) (u : E) : E [⋀^Fin 3]→L[ℂ] ℂ :=
  (numerator h (b u)).compContinuousLinearMap (fderiv ℂ b u)

theorem exterior_determinantKernel {h v : Row} {b : E → Row} {u : E}
    (hb : ContDiffAt ℂ 2 b u) (hconst : (fun t => applyRow v (b t)) =ᶠ[𝓝 u] fun _ => 1)
    (hh : applyRow v h = 0) : extDeriv (determinantKernel h b) u = 0 := by
  have hv : v ≠ 0 := by
    intro he
    simpa [he,applyRow_eq] using hconst.self_of_nhds
  have hdb (t : E) : applyRow v (fderiv ℂ b u t) = 0 := by
    have hd := (applyRow v).hasFDerivAt.comp u (hb.differentiableAt (by decide)).hasFDerivAt
    have hz := (hd.congr_of_eventuallyEq hconst.symm).fderiv
    simpa using congrArg (fun L : E →L[ℂ] ℂ => L t) hz.symm
  unfold determinantKernel
  rw [extDeriv_pullback ((numerator h).differentiableAt) hb (by simp)]
  have hext : extDeriv (numerator h) (b u) = 4 • determinant.curryLeft h := by
    rw [extDeriv, (numerator h).hasFDerivAt.fderiv, numerator,
      ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft]
  rw [hext]
  apply ContinuousAlternatingMap.ext
  intro a
  change 4 • (Matrix.det (Matrix.vecCons h (fun i => fderiv ℂ b u (a i)))) = 0
  have hd : Matrix.det (Matrix.vecCons h (fun i => fderiv ℂ b u (a i))) = 0 := by
    by_contra hn
    apply hv
    apply Matrix.eq_zero_of_mulVec_eq_zero hn
    funext j
    induction j using Fin.cases with
    | zero => simpa only [Matrix.mulVec, dotProduct, Matrix.cons_val_zero, Pi.zero_apply,
        applyRow_eq] using hh
    | succ i => simpa only [Matrix.mulVec, dotProduct, Matrix.cons_val_succ, Pi.zero_apply,
        applyRow_eq] using hdb (a i)
  simp [hd]

end
end OMA.FermatFourfold.Pham.KoppelmanOff
