import HodgeFourfold
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Coordinate planes on the Fermat cubic fourfold

The cubic and the planes use the homogeneous projectors of the official statement.
A pairing of the six coordinates and three cube roots of unity give a linear
parametrization of a plane on the cubic. Paired slots use coordinates `u, -αu`.
-/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
open scoped BigOperators

/-- The defining equation of the Fermat cubic in projective five-space. -/
noncomputable def cubicPolynomial : MvPolynomial (Fin 6) ℂ := ∑ i, MvPolynomial.X i ^ 3

theorem cubicPolynomial_homogeneous : cubicPolynomial.IsHomogeneous 3 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  simpa using (MvPolynomial.isHomogeneous_X (R := ℂ) i).pow 3

/-- The projective zero locus in the official Hermitian projector coordinates. -/
def cubic : Set (HSpace 5) :=
  {x | ∃ z : Fin 6 → ℂ, z ≠ 0 ∧ projPt z = x ∧ ∑ i, z i ^ 3 = 0}

theorem projAlg_cubic : ProjAlg 5 cubic := by
  refine ⟨{cubicPolynomial}, ?_, ?_⟩
  · simpa only [Set.mem_singleton_iff, forall_eq] using
      (⟨3, cubicPolynomial_homogeneous⟩ : ∃ d, cubicPolynomial.IsHomogeneous d)
  · intro x
    simp [cubic, cubicPolynomial]

/-- The permutation sends each consecutive pair of slots to a pair of actual coordinates. -/
structure PlaneData where
  order : Equiv.Perm (Fin 6)
  phase : Fin 3 → ℂ
  cube_one : ∀ i, phase i ^ 3 = 1

namespace PlaneData

private noncomputable def slots (P : PlaneData) :
    Fin 6 → ((Fin 3 → ℂ) →ₗ[ℂ] ℂ) :=
  ![LinearMap.proj 0, (-P.phase 0) • LinearMap.proj 0,
    LinearMap.proj 1, (-P.phase 1) • LinearMap.proj 1,
    LinearMap.proj 2, (-P.phase 2) • LinearMap.proj 2]

/-- The homogeneous linear embedding for the chosen coordinate pairs. -/
noncomputable def embedding (P : PlaneData) : (Fin 3 → ℂ) →L[ℂ] (Fin 6 → ℂ) :=
  (LinearMap.pi fun i => P.slots (P.order.symm i)).toContinuousLinearMap

/-- Read the leading coordinate of each pair. -/
noncomputable def retraction (P : PlaneData) : (Fin 6 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  (LinearMap.pi fun i : Fin 3 =>
    (LinearMap.proj (P.order (![0, 2, 4] i)) : (Fin 6 → ℂ) →ₗ[ℂ] ℂ)).toContinuousLinearMap

private theorem embedding_order (P : PlaneData) (u : Fin 3 → ℂ) (i : Fin 6) :
    P.embedding u (P.order i) = P.slots i u := by simp [embedding]

@[simp] theorem retraction_embedding (P : PlaneData) (u : Fin 3 → ℂ) :
    P.retraction (P.embedding u) = u := by
  ext i
  change P.embedding u (P.order (![0, 2, 4] i)) = u i
  rw [embedding_order]
  fin_cases i <;> rfl

theorem embedding_injective (P : PlaneData) : Function.Injective P.embedding :=
  (show Function.LeftInverse P.retraction P.embedding from P.retraction_embedding).injective

/-- All six cubes cancel in pairs. -/
theorem sum_cube_embedding (P : PlaneData) (u : Fin 3 → ℂ) :
    ∑ i, (P.embedding u i) ^ 3 = 0 := by
  rw [← Equiv.sum_comp P.order (fun i => (P.embedding u i) ^ 3)]
  simp [embedding_order, Fin.sum_univ_succ, slots]
  ring_nf
  simp [P.cube_one]

/-- The projective plane parametrized by the split linear map. -/
def carrier (P : PlaneData) : Set (HSpace 5) := projectivized P.embedding.toLinearMap.range

theorem carrier_subset_cubic (P : PlaneData) : P.carrier ⊆ cubic := by
  rintro _ ⟨w, ⟨u, rfl⟩, hw, rfl⟩
  exact ⟨_, hw, rfl, P.sum_cube_embedding u⟩

theorem projAlg_carrier (P : PlaneData) : ProjAlg 5 P.carrier :=
  projAlg_projectivized _

end PlaneData

/-- Yang–Yu's equation (A.1), in the same order as their intersection matrix (A.2).
The first tuple lists the zero-based coordinate pairs, the second the three exponents
of the primitive cube root in the equations `ζ^e x_a + x_b = 0`. For the fifth
plane we follow the corrected version of the authors' paper
(https://cam.tju.edu.cn/research/downAchiev.php?id=706). -/
def yangYuCoordinates : Fin 21 → (Fin 6 → Fin 6) × (Fin 3 → Fin 3) :=
  ![
    (![0, 4, 1, 3, 2, 5], ![2, 2, 2]),
    (![0, 4, 1, 3, 2, 5], ![2, 0, 2]),
    (![0, 3, 1, 5, 2, 4], ![2, 2, 1]),
    (![0, 3, 1, 5, 2, 4], ![2, 2, 0]),
    (![0, 3, 1, 5, 2, 4], ![2, 1, 2]),
    (![0, 3, 1, 5, 2, 4], ![1, 0, 0]),
    (![0, 3, 1, 4, 2, 5], ![1, 2, 0]),
    (![0, 3, 1, 4, 2, 5], ![0, 2, 1]),
    (![0, 3, 1, 2, 4, 5], ![1, 1, 2]),
    (![0, 3, 1, 2, 4, 5], ![0, 2, 2]),
    (![0, 2, 1, 5, 3, 4], ![1, 2, 0]),
    (![0, 2, 1, 4, 3, 5], ![2, 1, 1]),
    (![0, 2, 1, 4, 3, 5], ![0, 1, 1]),
    (![0, 2, 1, 3, 4, 5], ![2, 2, 2]),
    (![0, 2, 1, 3, 4, 5], ![2, 0, 1]),
    (![0, 2, 1, 3, 4, 5], ![1, 2, 0]),
    (![0, 1, 2, 5, 3, 4], ![2, 0, 2]),
    (![0, 1, 2, 5, 3, 4], ![0, 0, 2]),
    (![0, 1, 2, 5, 3, 4], ![0, 0, 1]),
    (![0, 1, 2, 4, 3, 5], ![0, 2, 2]),
    (![0, 1, 2, 3, 4, 5], ![0, 2, 2])]

private theorem yangYu_order_bijective (i : Fin 21) :
    Function.Bijective (yangYuCoordinates i).1 := by
  revert i
  decide

/-- The twenty-one concrete planes, using the same primitive cube root throughout. -/
noncomputable def yangYuPlane (i : Fin 21) : PlaneData where
  order := Equiv.ofBijective _ (yangYu_order_bijective i)
  phase j := Complex.exp (2 * Real.pi * Complex.I / 3) ^ ((yangYuCoordinates i).2 j).val
  cube_one j := by
    have hζ : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1 := by
      exact (Complex.isPrimitiveRoot_exp 3 (by decide)).pow_eq_one
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ, one_pow]


end OMA.FermatFourfold
