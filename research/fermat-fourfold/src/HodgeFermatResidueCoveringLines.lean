import HodgeFermatPlanes
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Algebra.QuadraticDiscriminant

/-! Lines through every point of the Fermat cubic. Intersecting the polar
hyperplane and polar quadric with one fixed coordinate plane produces a
second homogeneous vector spanning the required projective line. -/
namespace OMA.FermatFourfold.Pham.CanonicalVanishing
noncomputable section

private abbrev Six := Fin 6 → ℂ
private abbrev Three := Fin 3 → ℂ

private theorem coeff {V : Type*} [AddCommGroup V] [Module ℂ V] {f : Fin 2 → V}
    (h : LinearIndependent ℂ f) {a b : ℂ} (he : a • f 0 + b • f 1 = 0) : a = 0 ∧ b = 0 := by
  have hs : ∑ i, (![a,b] : Fin 2 → ℂ) i • f i = 0 := by simpa [Fin.sum_univ_two] using he
  have hi := Fintype.linearIndependent_iff.mp h _ hs
  exact ⟨hi 0,hi 1⟩

private def polar (P : PlaneData) (z : Six) : Three →ₗ[ℂ] ℂ :=
  ∑ i, z i^2 • ((LinearMap.proj i : Six →ₗ[ℂ] ℂ).comp P.embedding.toLinearMap)

private theorem polar_apply (P : PlaneData) (z : Six) (u : Three) :
    polar P z u = ∑ i, z i^2 * P.embedding u i := by
  simp [polar,LinearMap.sum_apply]

private def quad (z w : Six) := ∑ i, z i * w i^2

private theorem tangent (P : PlaneData) (z : Six) :
    ∃ u : Three, u ≠ 0 ∧ polar P z u = 0 ∧ quad z (P.embedding u) = 0 := by
  let L := polar P z
  have hr := L.finrank_range_add_finrank_ker
  have hl := Submodule.finrank_le (LinearMap.range L)
  have hdim : 2 ≤ Module.finrank ℂ (LinearMap.ker L) := by
    simp only [Module.finrank_self] at hl
    have h3 : Module.finrank ℂ Three = 3 := by simp
    omega
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hdim
  let p := P.embedding (v 0).val
  let q := P.embedding (v 1).val
  by_cases hA : quad z p = 0
  · exact ⟨(v 0).val,fun h => hv.ne_zero 0 (Subtype.ext h),(v 0).property,hA⟩
  let A := quad z p
  let B := ∑ i, 2 * z i * p i * q i
  let C := quad z q
  obtain ⟨t,ht⟩ := exists_quadratic_eq_zero (a := A) (b := B) (c := C) hA
    ⟨(discrim A B C)^((2:ℂ)⁻¹),by
      simpa [pow_two] using (Complex.cpow_nat_inv_pow (discrim A B C) (by decide : (2:ℕ) ≠ 0)).symm⟩
  let u := t • v 0 + v 1
  refine ⟨u.val,?_,u.property,?_⟩
  · intro he
    have h : t • v 0 + (1:ℂ) • v 1 = 0 := by
      rw [one_smul]
      exact Subtype.ext he
    exact one_ne_zero (coeff hv h).2
  · have he : P.embedding u.val = t • p + q := by simp [u,p,q]
    rw [he]
    change (∑ i, z i * (t*p i + q i)^2) = 0
    calc
      _ = ∑ i, (z i*p i^2 * (t*t) + (2*z i*p i*q i)*t + z i*q i^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by simpa [A,B,C,quad,Finset.sum_add_distrib,← Finset.sum_mul] using ht

/-- Every nonzero homogeneous point of the Fermat cubic lies on an entire
projective line, with two linearly independent explicit cone directions. -/
theorem exists_line {z : Fin 6 → ℂ} (hz : z ≠ 0) (hF : ∑ i, z i^3 = 0) :
    ∃ w : Fin 6 → ℂ, (∀ a b : ℂ, a • z + b • w = 0 → a=0 ∧ b=0) ∧
      ∀ a b : ℂ, ∑ i, (a*z i + b*w i)^3 = 0 := by
  let P := yangYuPlane 0
  let M := LinearMap.range P.embedding.toLinearMap
  by_cases h : z ∈ M
  · obtain ⟨u,hu⟩ := h
    change P.embedding u = z at hu
    have hn : u ≠ 0 := fun e => hz (by rw [← hu,e,map_zero])
    obtain ⟨w,hw⟩ := exists_linearIndependent_pair_of_one_lt_finrank
      (by simp : 1 < Module.finrank ℂ Three) hn
    refine ⟨P.embedding w,?_,?_⟩
    · intro a b he
      have h' : a • u + b • w = 0 := by
        apply P.embedding_injective
        simpa only [map_add,map_smul,hu,map_zero] using he
      exact coeff hw h'
    · intro a b
      simpa only [map_add,map_smul,hu,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        using P.sum_cube_embedding (a • u + b • w)
  · obtain ⟨u,hu,hl,hq⟩ := tangent P z
    let w := P.embedding u
    have hw : w ≠ 0 := fun he => hu (P.embedding_injective (he.trans P.embedding.map_zero.symm))
    have hM : w ∈ M := ⟨u,rfl⟩
    refine ⟨w,?_,?_⟩
    · intro a b he
      have ha : a = 0 := by
        by_contra hn
        have hmem : a • z ∈ M := by
          rw [eq_neg_of_add_eq_zero_left he]
          exact M.neg_mem (M.smul_mem b hM)
        exact h (by simpa [smul_smul,hn] using M.smul_mem a⁻¹ hmem)
      exact ⟨ha,by simpa [ha,smul_eq_zero,hw] using he⟩
    · intro a b
      rw [polar_apply] at hl
      have hW : ∑ i, w i ^ 3 = 0 := P.sum_cube_embedding u
      change ∑ i, z i * w i^2 = 0 at hq
      calc
        _ = ∑ i, (a^3*z i^3 + (3*a^2*b)*(z i^2*w i) + (3*a*b^2)*(z i*w i^2) + b^3*w i^3) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := by
          change (∑ i, z i^2*w i) = 0 at hl
          simp [Finset.sum_add_distrib,← Finset.mul_sum,hF,hl,hq,hW]

end
end OMA.FermatFourfold.Pham.CanonicalVanishing
