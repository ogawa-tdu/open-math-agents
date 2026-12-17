import HodgeFermatKoppelmanOffExterior
import HodgeFermatResidueHefer

/-! The projective Leray covector, polarized in the conjugate target variable.
In the affine source chart with pivot k, there are five source covector slots.
Applying the determinant formula removes these slots and leaves a target 3-form. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open Filter
open scoped Topology
noncomputable section

abbrev Homogeneous := Fin 6 → ℂ
def dot (t v : Homogeneous) : ℂ := ∑ i, t i * v i

/-- Numerator of the covector in Andersson, preceding Lemma 2.1. -/
def lerayNumerator (w t : Homogeneous) (i : Fin 6) : ℂ :=
  dot (star w) w * t i - dot t w * star (w i)

def polarizedGram (w z t : Homogeneous) : ℂ := dot (lerayNumerator w t) z

theorem polarizedGram_eq (w z t : Homogeneous) :
    polarizedGram w z t = dot (star w) w * dot t z - dot t w * dot (star w) z := by
  simp only [polarizedGram, dot, lerayNumerator, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc, Pi.star_apply]

private theorem numerator_horizontal (w t : Homogeneous) : dot (lerayNumerator w t) w = 0 := by
  change polarizedGram w w t = 0
  rw [polarizedGram_eq, mul_comm, sub_self]

def displacement (k : Fin 6) (w z : Homogeneous) (j : Fin 5) : ℂ :=
  z (k.succAbove j) - z k / w k * w (k.succAbove j)

/-- Removing the pivot slot of a horizontal row preserves its pairing with
the affine displacement. -/
theorem applyRow_displacement (k : Fin 6) (w z t : Homogeneous) (hw : w k ≠ 0)
    (ht : dot t w = 0) :
    applyRow (displacement k w z) (fun j => t (k.succAbove j)) = dot t z := by
  have calcSum : (∑ i, t i * (z i - (z k / w k) * w i)) = dot t z := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [show (∑ i, t i * (z k / w k * w i)) = (z k / w k) * dot t w by
      unfold dot
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring), ht, mul_zero, sub_zero]
    rfl
  rw [Fin.sum_univ_succAbove _ k] at calcSum
  simpa only [div_mul_cancel₀ _ hw, sub_self, mul_zero, zero_add, applyRow_eq, displacement]
    using calcSum

def lerayRow (k : Fin 6) (w z t : Homogeneous) (j : Fin 5) : ℂ :=
  lerayNumerator w t (k.succAbove j) / polarizedGram w z t

theorem lerayRow_smooth (k : Fin 6) (w z t : Homogeneous) (ht : polarizedGram w z t ≠ 0) :
    ContDiffAt ℂ 2 (lerayRow k w z) t := by
  apply contDiffAt_pi.mpr
  intro j
  change ContDiffAt ℂ 2 (fun t => lerayNumerator w t (k.succAbove j) / polarizedGram w z t) t
  apply ContDiffAt.div _ _ ht
  · unfold lerayNumerator dot
    fun_prop
  · unfold polarizedGram
    simp only [dot, lerayNumerator]
    fun_prop

theorem lerayRow_normalized (k : Fin 6) (w z t : Homogeneous) (hw : w k ≠ 0)
    (ht : polarizedGram w z t ≠ 0) :
    applyRow (displacement k w z) (lerayRow k w z t) = 1 := by
  have h := applyRow_displacement k w z (lerayNumerator w t) hw (numerator_horizontal w t)
  rw [applyRow_eq] at h ⊢
  simp only [lerayRow, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [h]
  exact div_self ht

def affineRow (k : Fin 6) (L : Homogeneous →L[ℂ] ℂ) (j : Fin 5) : ℂ :=
  L (Pi.single (k.succAbove j) 1)

private theorem dot_basis (L : Homogeneous →L[ℂ] ℂ) (z : Homogeneous) :
    dot (fun i => L (Pi.single i 1)) z = L z := by
  have hv : (∑ i, z i • (Pi.single i 1 : Homogeneous)) = z := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hv, map_sum]
  simp [dot, mul_comm]

def polarizedForm (k : Fin 6) (w z : Homogeneous) (L : Homogeneous →L[ℂ] ℂ) :=
  determinantKernel (affineRow k L) (lerayRow k w z)

theorem polarizedForm_closed (k : Fin 6) (w z t : Homogeneous) (L : Homogeneous →L[ℂ] ℂ)
    (hw : w k ≠ 0) (ht : polarizedGram w z t ≠ 0) (hLw : L w = 0) (hLz : L z = 0) :
    extDeriv (polarizedForm k w z L) t = 0 := by
  have hG : Continuous (polarizedGram w z) := by
    unfold polarizedGram
    simp only [dot, lerayNumerator]
    fun_prop
  apply exterior_determinantKernel (v := displacement k w z) (lerayRow_smooth k w z t ht)
  · filter_upwards [hG.continuousAt.eventually_ne ht] with u hu using
      lerayRow_normalized k w z u hw hu
  · exact (applyRow_displacement k w z _ hw ((dot_basis L w).trans hLw)).trans
      ((dot_basis L z).trans hLz)

end
end OMA.FermatFourfold.Pham.KoppelmanOff
