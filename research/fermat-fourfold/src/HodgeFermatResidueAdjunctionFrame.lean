import HodgeFermatResidueCech
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! An adjunction frame of weight three on the punctured Fermat cubic cone. -/
namespace OMA.FermatFourfold.Pham.CanonicalVanishing
open GlobalResidue ResidueCech ContinuousAlternatingMap
noncomputable section
set_option maxRecDepth 4096

private theorem det_volume (v : Fin 6 → V) : volume v = Matrix.det v := rfl
attribute [local irreducible] volume

private theorem first_apply (z : V) (v : Fin 5 → V) :
    volume.curryLeft z v = Matrix.det (Matrix.vecCons z v) :=
  (curryLeft_apply_apply volume z v).trans (det_volume _)

/-- Contract the ambient volume first with the radial vector and then with a
homogeneous normal to obtain a projective tangent four-form. -/
def frame (z n : V) (v : Fin 4 → V) : ℂ := (volume.curryLeft z).curryLeft n v

theorem frame_eq_det (z n : V) (v : Fin 4 → V) :
    frame z n v = Matrix.det (Matrix.vecCons z (Matrix.vecCons n v)) :=
  (curryLeft_apply_apply (volume.curryLeft z) n v).trans (first_apply z _)

/-- The restriction to tangent vectors is independent of the unit normal for
the cubic polar form. -/
theorem frame_normal_independent {z n n' : V} {v : Fin 4 → V} (hz : z ≠ 0)
    (ht : gradient z z = 0) (hn : gradient z n = 1) (hn' : gradient z n' = 1)
    (hv : ∀ i, gradient z (v i) = 0) : frame z n v = frame z n' v := by
  have hh : frame z (n-n') v = 0 := by
    rw [frame_eq_det]
    apply tangent_det_zero hz
    intro i
    refine Fin.cases ht (fun j => Fin.cases ?_ (fun k => hv k) j) i
    change gradient z (n-n') = 0
    rw [map_sub,hn,hn',sub_self]
  unfold frame at *
  simpa only [map_sub,ContinuousAlternatingMap.sub_apply,sub_eq_zero] using hh

private theorem extend_radial {K : Type*} [AddCommGroup K] [Module ℂ K] {z : K}
    (hz : z ≠ 0) (dim : 5 ≤ Module.finrank ℂ K) :
    ∃ v : Fin 4 → K, LinearIndependent ℂ (Fin.cons z v) := by
  have h : LinearIndependent ℂ (![z] : Fin 1 → K) := .of_subsingleton 0 hz
  obtain ⟨a,ha⟩ := exists_linearIndependent_snoc_of_lt_finrank h (by omega)
  obtain ⟨b,hb⟩ := exists_linearIndependent_snoc_of_lt_finrank ha (by omega)
  obtain ⟨c,hc⟩ := exists_linearIndependent_snoc_of_lt_finrank hb (by omega)
  obtain ⟨d,hd⟩ := exists_linearIndependent_snoc_of_lt_finrank hc (by omega)
  refine ⟨![a,b,c,d],?_⟩
  convert! hd using 1
  ext i
  fin_cases i <;> rfl

/-- At every nonzero point the adjunction frame takes a nonzero value on a
four-tuple of tangent vectors. -/
theorem frame_exists_nonzero {z n : V} (hz : z ≠ 0) (ht : gradient z z = 0)
    (hn : gradient z n = 1) :
    ∃ v : Fin 4 → V, (∀ i, gradient z (v i) = 0) ∧ frame z n v ≠ 0 := by
  let K := LinearMap.ker (gradient z)
  let Z : K := ⟨z,ht⟩
  have dim : 5 ≤ Module.finrank ℂ K := by
    have h := (gradient z).finrank_range_add_finrank_ker
    have h' := Submodule.finrank_le (LinearMap.range (gradient z))
    simp only [Module.finrank_self] at h'
    have h6 : Module.finrank ℂ V = 6 := by simp
    dsimp only [K]
    omega
  obtain ⟨v,hv⟩ := extend_radial (z := Z) (fun e => hz (congrArg Subtype.val e)) dim
  let w (i : Fin 4) : V := (v i).val
  have hs : LinearIndependent ℂ (Fin.cons z w) := by
    have h := hv.map' K.subtype (LinearMap.ker_eq_bot.mpr K.subtype_injective)
    convert! h using 1
    funext i
    induction i using Fin.cases <;> rfl
  have hspan : Submodule.span ℂ (Set.range (Fin.cons z w)) ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Fin.cases ht (fun j => (v j).property) i
  have h₆ : LinearIndependent ℂ (Fin.cons n (Fin.cons z w)) := by
    apply linearIndependent_finCons.mpr
    refine ⟨hs,fun h => ?_⟩
    have e : gradient z n = 0 := hspan h
    exact one_ne_zero (hn.symm.trans e)
  let A : Matrix (Fin 6) (Fin 6) ℂ := Matrix.vecCons z (Matrix.vecCons n w)
  have hA : LinearIndependent ℂ A.row := by
    have he := h₆.comp (Equiv.swap 0 (1 : Fin 6)) (Equiv.swap 0 1).injective
    convert! he using 1
    funext i
    fin_cases i <;> rfl
  refine ⟨w,fun i => (v i).property,?_⟩
  rw [frame_eq_det]
  exact ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hA)).ne_zero

/-- Under radial rescaling the normalized normal has weight minus two and
the projective tangent frame has weight three. -/
theorem frame_scale (z n : V) (v : Fin 4 → V) {a : ℂ} (ha : a ≠ 0) :
    frame (a • z) ((a^2)⁻¹ • n) (fun i => a • v i) = a^3 * frame z n v := by
  let c : Fin 6 → ℂ := Fin.cons a (Fin.cons (a^2)⁻¹ (fun _ : Fin 4 => a))
  let M : Fin 6 → V := Matrix.vecCons z (Matrix.vecCons n v)
  have h : frame (a • z) ((a^2)⁻¹ • n) (fun i => a • v i) = Matrix.det (fun i j => c i * M i j) := by
    rw [frame_eq_det]
    apply congrArg (fun A : Matrix (Fin 6) (Fin 6) ℂ => A.det)
    funext i j
    induction i using Fin.cases with
    | zero => rfl
    | succ i => induction i using Fin.cases <;> rfl
  have h₂ : Matrix.det (fun i j => c i * M i j) = (∏ i, c i) * Matrix.det M :=
    Matrix.det_mul_column c M
  rw [h,h₂,frame_eq_det]
  change (∏ i, c i) * Matrix.det M = _ * Matrix.det M
  congr 1
  simp [c,Fin.prod_univ_succ]
  field_simp

/-- The frame depends only on the images of the tangent vectors modulo the
radial direction, as required for projective tangent vectors. -/
theorem frame_radial_shift (z n : V) (v : Fin 4 → V) (c : Fin 4 → ℂ) :
    frame z n (fun i => v i + c i • z) = frame z n v := by
  rw [frame_eq_det,frame_eq_det]
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const
    (Fin.cons 0 (Fin.cons 0 c) : Fin 6 → ℂ) 0 rfl
  intro i j
  induction i using Fin.cases with
  | zero => change z j = z j + 0 * z j; ring
  | succ i =>
    induction i using Fin.cases with
    | zero => change n j = n j + 0 * z j; ring
    | succ i => rfl

theorem gradient_scale (z v : V) (a b : ℂ) :
    gradient (a • z) (b • v) = (a^2*b) * gradient z v := by
  simp only [gradient_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A projectively invariant tangent four-form has coefficient of homogeneous
degree minus three in the adjunction frame. This equality uses nonvanishing
of the frame at the given point. -/
theorem coefficient_scale {z n : V} (hz : z ≠ 0) (ht : gradient z z = 0)
    (hn : gradient z n = 1) {a : ℂ} (ha : a ≠ 0)
    (α : V → (Fin 4 → V) → ℂ) (f : V → ℂ)
    (invariant : ∀ v, (∀ i, gradient z (v i) = 0) → α (a • z) (fun i => a • v i) = α z v)
    (rep : ∀ v, (∀ i, gradient z (v i) = 0) → α z v = f z * frame z n v)
    (rep' : ∀ v, (∀ i, gradient (a • z) (v i) = 0) →
      α (a • z) v = f (a • z) * frame (a • z) ((a^2)⁻¹ • n) v) :
    f (a • z) = (a⁻¹)^3 * f z := by
  obtain ⟨v,hv,hnz⟩ := frame_exists_nonzero hz ht hn
  have hs (i : Fin 4) : gradient (a • z) (a • v i) = 0 := by rw [gradient_scale,hv,mul_zero]
  have he := invariant v hv
  rw [rep' _ hs,rep _ hv,frame_scale _ _ _ ha,← mul_assoc] at he
  have hh := mul_right_cancel₀ hnz he
  field_simp
  linear_combination hh

end
end OMA.FermatFourfold.Pham.CanonicalVanishing
