import HodgeFermatGlobalResidue
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # The holomorphic Čech cocycle for the Fermat double pole

On the open set zᵢ ≠ 0, nᵢ is the i-th coordinate vector divided by zᵢ².
Two such normals give the Carlson–Griffiths three-form Ωᵢⱼ/(9 zᵢ² zⱼ²).
The triple-overlap identity follows on the tangent space of the actual cubic.
-/
namespace OMA.FermatFourfold.Pham.ResidueCech
open GlobalResidue ContinuousAlternatingMap
noncomputable section
set_option maxRecDepth 4096

def coordinateNormal (z : V) (i : Fin 6) : V := Pi.single i ((z i ^ 2)⁻¹)

def gradient (z : V) : V →ₗ[ℂ] ℂ := ∑ i, z i^2 • LinearMap.proj i

theorem gradient_apply (z v : V) : gradient z v = ∑ i, z i^2 * v i := by
  simp [gradient]

theorem coordinate_transverse (z : V) {i : Fin 6} (hi : z i ≠ 0) :
    gradient z (coordinateNormal z i) = 1 := by
  classical
  simp [gradient_apply,coordinateNormal,Pi.single_apply,mul_ite,hi]

theorem radial_tangent (z : V) (hz : fermatValue z = 0) : gradient z z = 0 := by
  simpa only [gradient_apply,← pow_succ,fermatValue] using hz

/-- Inserting the two normal sections is bilinear before taking their local weights. -/
def pair (z : V) : V →L[ℂ] V →L[ℂ] (V [⋀^Fin 3]→L[ℂ] ℂ) :=
  (curryLeftLI (𝕜 := ℂ) (E := V) (F := ℂ) (n := 3)).toContinuousLinearMap.comp
    (volume.curryLeft z).curryLeft

private theorem det_volume (v : Fin 6 → V) : volume v = Matrix.det v := rfl

private theorem first_apply (z : V) (v : Fin 5 → V) :
    volume.curryLeft z v = Matrix.det (Matrix.vecCons z v) :=
  (curryLeft_apply_apply volume z v).trans (det_volume _)

private theorem second_apply (z a : V) (v : Fin 4 → V) :
    (volume.curryLeft z).curryLeft a v = Matrix.det (Matrix.vecCons z (Matrix.vecCons a v)) :=
  (curryLeft_apply_apply (volume.curryLeft z) a v).trans (first_apply z _)

theorem pair_apply (z a b : V) (v : Fin 3 → V) :
    pair z a b v = Matrix.det (Matrix.vecCons z (Matrix.vecCons a (Matrix.vecCons b v))) := by
  change ((volume.curryLeft z).curryLeft a).curryLeft b v = _
  rw [curryLeft_apply_apply,second_apply]

theorem pair_self (z a : V) : pair z a a = 0 := by
  ext v
  rw [pair_apply]
  apply Matrix.det_zero_of_row_eq (show (1 : Fin 6) ≠ 2 by decide)
  rfl

theorem pair_swap (z a b : V) : pair z b a = -pair z a b := by
  have h := pair_self z (a+b)
  simp only [map_add,_root_.add_apply,pair_self,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

def overlap (z : V) (i j : Fin 6) := (1/9 : ℂ) • pair z (coordinateNormal z i) (coordinateNormal z j)

/-- On the cubic cone six tangent vectors have zero determinant. -/
theorem tangent_det_zero {z : V} (hz : z ≠ 0) (M : Matrix (Fin 6) (Fin 6) ℂ)
    (hM : ∀ j, gradient z (M j) = 0) : M.det = 0 := by
  by_contra hn
  have hk : M.mulVec (fun i => z i^2) = M.mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext j
    simpa only [Matrix.mulVec,dotProduct,gradient_apply,Pi.zero_apply,mul_comm] using hM j
  have hzero := M.mulVec_injective_of_det_ne_zero hn hk
  apply hz
  funext i
  exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (congrFun hzero i)

/-- The three local comparisons sum to zero on every triple overlap of derivative charts. -/
theorem overlap_cocycle {z : V} (hz : fermatValue z = 0) (i j k : Fin 6)
    (hi : z i ≠ 0) (hj : z j ≠ 0) (hk : z k ≠ 0) (v : Fin 3 → V)
    (hv : ∀ a, gradient z (v a) = 0) :
    overlap z j k v - overlap z i k v + overlap z i j v = 0 := by
  let n := coordinateNormal z
  have hn : z ≠ 0 := fun e => hi (congrFun e i)
  have hdet : pair z (n j-n i) (n k-n i) v = 0 := by
    rw [pair_apply]
    apply tangent_det_zero hn
    intro t
    refine Fin.cases (radial_tangent z hz) (fun t => ?_) t
    refine Fin.cases ?_ (fun s => ?_) t
    · change gradient z (n j-n i) = 0
      rw [map_sub,coordinate_transverse z hj,coordinate_transverse z hi,sub_self]
    · refine Fin.cases ?_ (fun a => hv a) s
      change gradient z (n k-n i) = 0
      rw [map_sub,coordinate_transverse z hk,coordinate_transverse z hi,sub_self]
  simp only [map_sub,_root_.sub_apply,pair_self,sub_zero] at hdet
  rw [pair_swap z (n i) (n j)] at hdet
  change (pair z (n j) (n k) v - pair z (n i) (n k) v) -
      (-pair z (n i) (n j) v) = 0 at hdet
  simp only [overlap,coe_smul,Pi.smul_apply,smul_eq_mul]
  dsimp only [n] at hdet
  linear_combination hdet / 9

end
end OMA.FermatFourfold.Pham.ResidueCech
