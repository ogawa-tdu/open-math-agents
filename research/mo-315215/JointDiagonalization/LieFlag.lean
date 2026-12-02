import JointDiagonalization.LieBasisGlue
import JointDiagonalization.Basic

/-! A common upper triangular basis for a finite-dimensional representation of a solvable
complex Lie algebra. Lie's theorem supplies an invariant line at each induction step. -/

namespace JointDiagonalization

universe u v

private theorem exists_invariant_line (L : Type v) [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSolvable L] (V : Type u) [AddCommGroup V] [Module ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] [FiniteDimensional ℂ V] [Nontrivial V] :
    ∃ W : LieSubmodule ℂ L V, Module.finrank ℂ W = 1 := by
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable ℂ L V
  obtain ⟨v, hv⟩ := exists_ne (0 : LieModule.weightSpace V χ)
  have hv₀ : (v : V) ≠ 0 := fun h => hv (Subtype.ext h)
  have he := (LieModule.mem_weightSpace (χ : L → ℂ) (v : V)).mp v.property
  let W : LieSubmodule ℂ L V :=
    { toSubmodule := Submodule.span ℂ {(v : V)}
      lie_mem := by
        intro x w hw
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [lie_smul, he]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))) }
  exact ⟨W, finrank_span_singleton hv₀⟩

private theorem exists_upper_basis_dim (L : Type v) [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSolvable L] (k : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [LieRingModule L V]
      [LieModule ℂ L V] [FiniteDimensional ℂ V], Module.finrank ℂ V = k →
      ∃ b : Module.Basis (Fin k) ℂ V, ∀ (x : L) (i j : Fin k),
        j < i → b.repr ⁅x, b j⁆ i = 0 := by
  induction k with
  | zero =>
    intro V _ _ _ _ _ hd
    exact ⟨Module.finBasisOfFinrankEq ℂ V hd, fun _ i => i.elim0⟩
  | succ k ih =>
    intro V _ _ _ _ _ hd
    have : Nontrivial V := (Module.finrank_pos_iff (R := ℂ) (M := V)).mp (by omega)
    obtain ⟨W, hW⟩ := exists_invariant_line L V
    let : FiniteDimensional ℂ (V ⧸ W) :=
      inferInstanceAs (FiniteDimensional ℂ (V ⧸ W.toSubmodule))
    have hQ : Module.finrank ℂ (V ⧸ W) = k := by
      have h := W.toSubmodule.finrank_quotient_add_finrank
      change Module.finrank ℂ (V ⧸ W) + Module.finrank ℂ W = Module.finrank ℂ V at h
      omega
    obtain ⟨bQ, hbQ⟩ := ih (V ⧸ W) hQ
    exact exists_lie_upper_basis_of_line_quotient W (Module.finBasisOfFinrankEq ℂ W hW) bQ hbQ

/-- Lie's theorem in a full basis form, with earlier basis vectors spanning invariant
subspaces for the whole Lie algebra. -/
theorem exists_lie_upper_basis (L : Type v) [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSolvable L] (V : Type u) [AddCommGroup V] [Module ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] [FiniteDimensional ℂ V] :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V, ∀ (x : L) (i j),
      j < i → b.repr ⁅x, b j⁆ i = 0 :=
  exists_upper_basis_dim L _ V rfl

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A solvable complex matrix Lie algebra preserves a full flag. The change from the
standard basis to a basis for this flag puts each of its matrices in upper triangular form. -/
theorem jointlyTriangularizable_of_solvable {n : ℕ} {A B : Mat n}
    (L : LieSubalgebra ℂ (Mat n)) [LieAlgebra.IsSolvable L] (hA : A ∈ L) (hB : B ∈ L) :
    JointlyTriangularizable A B := by
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ),
      ∀ (x : L) (i j : Fin n), j < i → b.repr ⁅x, b j⁆ i = 0 := by
    exact exists_upper_basis_dim L n (Fin n → ℂ) (Module.finrank_fin_fun ℂ)
  let s := Pi.basisFun ℂ (Fin n)
  let V : BasisChange n := ⟨b.toMatrix s, s.toMatrix b, b.toMatrix_mul_toMatrix_flip s,
    s.toMatrix_mul_toMatrix_flip b⟩
  have hu (C : L) : Upper (conjugate V (C : Mat n)) := by
    have hC : LinearMap.toMatrix s s (Matrix.toLin' (C : Mat n)) = (C : Mat n) := by
      simp [s, LinearMap.toMatrix_eq_toMatrix']
    have heq : conjugate V (C : Mat n) = LinearMap.toMatrix b b (Matrix.toLin' (C : Mat n)) := by
      change b.toMatrix s * (C : Mat n) * s.toMatrix b = _
      calc
        _ = b.toMatrix s * LinearMap.toMatrix s s (Matrix.toLin' (C : Mat n)) * s.toMatrix b := by rw [hC]
        _ = _ := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b s b s _
    intro i j hij
    rw [heq, LinearMap.toMatrix_apply]
    exact hb C i j hij
  exact ⟨V, hu ⟨A, hA⟩, hu ⟨B, hB⟩⟩

end JointDiagonalization
