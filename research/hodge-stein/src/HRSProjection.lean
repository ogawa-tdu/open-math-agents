import HPLAvoid
import HPLPuncture

/-! Three complex linear forms avoiding the link. The incidence equations
have real codimension six, whereas the smooth link has real dimension five. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

open MeasureTheory
abbrev Base := Fin 3 → ℂ
abbrev Rows (n : ℕ) := Fin 3 × Fin (n+1) → ℂ
abbrev RealFive := Fin 5 → ℝ

def project (A : Rows n) : HomVec n →L[ℂ] Base :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z i => ∑ j, A (i,j) * z j
      map_add' := by intro x y; ext i; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        funext i
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _ }

def parameters (z : HomVec n) : Rows n →L[ℝ] Base :=
  let L : Rows n →ₗ[ℂ] Base :=
    { toFun := fun A => project A z
      map_add' := by
        intro A B
        funext i
        change (∑ j, (A (i,j) + B (i,j)) * z j) = (∑ j, A (i,j) * z j) + ∑ j, B (i,j) * z j
        simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro c A
        funext i
        change (∑ j, (c * A (i,j)) * z j) = c * ∑ j, A (i,j) * z j
        simp [mul_assoc,Finset.mul_sum] }
  L.toContinuousLinearMap.restrictScalars ℝ

theorem parameters_surj {z : HomVec n} (hz : z ≠ 0) :
    Function.Surjective (parameters z) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  change z j ≠ 0 at hj
  intro x
  refine ⟨fun p => if p.2 = j then x p.1 / z j else 0,?_⟩
  funext i
  change (∑ k, (if k = j then x i / z j else 0) * z k) = x i
  simp [ite_mul,div_mul_cancel₀ _ hj]

theorem avoid_chart {U : Set RealFive} {f : RealFive → HomVec n} (ho : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hn : ∀ u ∈ U, f u ≠ 0) :
    volume {A : Rows n | ∃ u ∈ U, project A (f u) = 0} = 0 := by
  have d : Module.finrank ℝ RealFive < Module.finrank ℝ Base := by
    simp [RealFive,Base,Module.finrank_pi_fintype,Complex.finrank_real_complex]
  have H : ContDiffOn ℝ 1 (fun u => parameters (f u)) U :=
    contDiffOn_clm_apply.mpr fun A => ((project A).restrictScalars ℝ).contDiff.comp_contDiffOn hf
  exact incidence_null ho H d fun u hu => parameters_surj (hn u hu)

def LinkCharts (T : Set (HomVec n)) : Prop :=
  ∀ x ∈ T, ∃ (V : Set (HomVec n)) (U : Set RealFive) (f : RealFive → HomVec n),
    IsOpen V ∧ x ∈ V ∧ IsOpen U ∧ ContDiffOn ℝ 1 f U ∧ T ∩ V ⊆ f '' U ∧ ∀ u ∈ U, f u ≠ 0

theorem avoid_link {T : Set (HomVec n)} (h : LinkCharts T) :
    ∀ᵐ A : Rows n, ∀ z ∈ T, project A z ≠ 0 := by
  have e : volume {A : Rows n | ∃ z ∈ T, z ∈ T ∧ project A z = 0} = 0 := by
    refine volume_exists_of_locally_null (P := fun z A => z ∈ T ∧ project A z = 0) ?_
    intro x hx
    obtain ⟨V,U,f,hv,hxv,ho,hf,sub,hn⟩ := h x hx
    refine ⟨V,hv,hxv,measure_mono_null ?_ (avoid_chart ho hf hn)⟩
    rintro A ⟨z,hz,hzt,he⟩
    obtain ⟨u,hu,rfl⟩ := sub ⟨hzt,hz⟩
    exact ⟨u,hu,he⟩
  rw [ae_iff]
  refine measure_mono_null ?_ e
  intro A hA
  by_contra hn
  exact hA (fun z hz he => hn ⟨z,hz,hz,he⟩)

end OMA.HodgeStein
