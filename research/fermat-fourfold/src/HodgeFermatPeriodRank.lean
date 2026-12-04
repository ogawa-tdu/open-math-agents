import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# A rational period with a cubic symmetry

These linear-algebra certificates isolate the inputs needed on a Fermat cubic fourfold:
a nonzero equivariant period on its 23-dimensional rational middle homology and an
independent family of 21 plane classes on which the period vanishes. A degree functional
of value one on each plane recovers the primitive part inside their span.
-/

namespace OMA.FermatPeriod

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Two period values differing by a cubic character span two rational directions. -/
theorem two_le_finrank_range_of_pair [FiniteDimensional ℚ V]
    (period : V →ₗ[ℚ] ℂ) (ζ : ℂ) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x y : V) (hx : period x ≠ 0) (hxy : period y = ζ * period x) :
    2 ≤ Module.finrank ℚ (LinearMap.range period) := by
  let a : LinearMap.range period := ⟨period x, x, rfl⟩
  let b : LinearMap.range period := ⟨period y, y, rfl⟩
  have independent : LinearIndependent ℚ (![b, a] : Fin 2 → LinearMap.range period) := by
    apply linearIndependent_fin2.mpr
    constructor
    · exact fun h => hx (congrArg Subtype.val h)
    · intro q heq
      have hq : (q : ℂ) * period x = ζ * period x := by
        rw [← hxy]
        simpa [a, b, Rat.smul_def] using congrArg Subtype.val heq
      have he : (q : ℂ) = ζ := mul_right_cancel₀ hx hq
      rw [← he] at hζ
      have hrat : q ^ 2 + q + 1 = 0 := by exact_mod_cast hζ
      nlinarith [sq_nonneg (2 * q + 1)]
  simpa using independent.fintype_card_le_finrank

/-- A nonzero period and its cubic rotation give two independent rational directions. -/
theorem two_le_finrank_range_of_cubic_symmetry [FiniteDimensional ℚ V]
    (period : V →ₗ[ℚ] ℂ) (g : V → V) (ζ : ℂ) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (equivariant : ∀ x, period (g x) = ζ * period x)
    (nonzero : ∃ x, period x ≠ 0) :
    2 ≤ Module.finrank ℚ (LinearMap.range period) := by
  obtain ⟨x, hx⟩ := nonzero
  exact two_le_finrank_range_of_pair period ζ hζ x (g x) hx (equivariant x)

/-- The 21 independent classes in the kernel exhaust the rational period kernel. -/
theorem ker_eq_span_planes_of_two_le [FiniteDimensional ℚ V] (dimV : Module.finrank ℚ V = 23)
    (period : V →ₗ[ℚ] ℂ) (hr : 2 ≤ Module.finrank ℚ (LinearMap.range period))
    (plane : Fin 21 → V) (independent : LinearIndependent ℚ plane)
    (vanishes : ∀ i, period (plane i) = 0) :
    LinearMap.ker period = Submodule.span ℚ (Set.range plane) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact vanishes i)
  · have hd := period.finrank_range_add_finrank_ker
    rw [finrank_span_eq_card independent, Fintype.card_fin]
    omega

theorem ker_eq_span_planes [FiniteDimensional ℚ V] (dimV : Module.finrank ℚ V = 23)
    (period : V →ₗ[ℚ] ℂ) (g : V → V) (ζ : ℂ) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (equivariant : ∀ x, period (g x) = ζ * period x) (nonzero : ∃ x, period x ≠ 0)
    (plane : Fin 21 → V) (independent : LinearIndependent ℚ plane)
    (vanishes : ∀ i, period (plane i) = 0) :
    LinearMap.ker period = Submodule.span ℚ (Set.range plane) :=
  ker_eq_span_planes_of_two_le dimV period
    (two_le_finrank_range_of_cubic_symmetry period g ζ hζ equivariant nonzero)
    plane independent vanishes

/-- Differences with the final plane span the degree-zero vectors in the plane span. -/
theorem span_plane_differences {n : ℕ} (plane : Fin (n + 1) → V)
    (degree : V →ₗ[ℚ] ℚ) (degree_one : ∀ i, degree (plane i) = 1) :
    Submodule.span ℚ (Set.range fun i : Fin n => plane i.castSucc - plane (Fin.last n)) =
      Submodule.span ℚ (Set.range plane) ⊓ LinearMap.ker degree := by
  let S := Submodule.span ℚ (Set.range fun i : Fin n => plane i.castSucc - plane (Fin.last n))
  let projection : V →ₗ[ℚ] V := LinearMap.id - degree.smulRight (plane (Fin.last n))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.subset_span ⟨_, rfl⟩), by simp [LinearMap.mem_ker, degree_one]⟩
  · have hle : Submodule.span ℚ (Set.range plane) ≤ S.comap projection := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change plane i - degree (plane i) • plane (Fin.last n) ∈ S
      rw [degree_one, one_smul]
      induction i using Fin.lastCases with
      | last => simp
      | cast i => exact Submodule.subset_span ⟨i, rfl⟩
    intro x hx
    obtain ⟨hs, hz⟩ := hx
    have hpx : x - degree x • plane (Fin.last n) ∈ S := hle hs
    simpa [LinearMap.mem_ker.mp hz] using hpx

/-- Taking differences with the final member preserves independence of the others. -/
theorem independent_plane_differences {n : ℕ} (plane : Fin (n + 1) → V)
    (independent : LinearIndependent ℚ plane) :
    LinearIndependent ℚ (fun i : Fin n => plane i.castSucc - plane (Fin.last n)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let weights : Fin (n + 1) → ℚ := Fin.snoc (α := fun _ => ℚ) c (-(∑ j, c j))
  have hweights : ∑ j, weights j • plane j = 0 := by
    rw [Fin.sum_univ_castSucc]
    simpa [weights, smul_sub, Finset.sum_add_distrib, Finset.sum_smul, sub_eq_add_neg] using hc
  have hi := Fintype.linearIndependent_iff.mp independent weights hweights i.castSucc
  simpa [weights] using hi

/-- The twenty differences give a basis of the simultaneous kernel of period and degree
once the period kernel is identified with the plane span. -/
noncomputable def primitivePlaneBasis (plane : Fin 21 → V)
    (independent : LinearIndependent ℚ plane) (degree : V →ₗ[ℚ] ℚ)
    (degree_one : ∀ i, degree (plane i) = 1) (period : V →ₗ[ℚ] ℂ)
    (kernel : LinearMap.ker period = Submodule.span ℚ (Set.range plane)) :
    Module.Basis (Fin 20) ℚ ↥(LinearMap.ker period ⊓ LinearMap.ker degree) :=
  (Module.Basis.span (independent_plane_differences plane independent)).map
    (LinearEquiv.ofEq _ _ (by rw [kernel]; exact span_plane_differences plane degree degree_one))

@[simp] theorem primitivePlaneBasis_apply (plane : Fin 21 → V)
    (independent : LinearIndependent ℚ plane) (degree : V →ₗ[ℚ] ℚ)
    (degree_one : ∀ i, degree (plane i) = 1) (period : V →ₗ[ℚ] ℂ)
    (kernel : LinearMap.ker period = Submodule.span ℚ (Set.range plane)) (i : Fin 20) :
    (primitivePlaneBasis plane independent degree degree_one period kernel i : V) =
      plane i.castSucc - plane (Fin.last 20) := by
  simp [primitivePlaneBasis]

end OMA.FermatPeriod
