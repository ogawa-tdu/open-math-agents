import HRSProjection
import HRSManifoldSphere

/-! Finitely many projections with a common good boundary and trivial
joint kernel. Density off each kernel lets us use equations even on it. -/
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

open MeasureTheory Metric
variable {C : Set (HomVec n)} {r : ℝ}

def Link (C : Set (HomVec n)) (r : ℝ) := C ∩ {z | mass z = r}
def Trunc (C : Set (HomVec n)) (r : ℝ) := C ∩ {z | mass z ≤ r}

structure Good (C : Set (HomVec n)) (r : ℝ) (P : HomVec n →L[ℂ] Base) : Prop where
  avoid : ∀ z ∈ Link C r, P z ≠ 0
  dense : C ⊆ closure {z | z ∈ C ∧ P z ≠ 0}

theorem avoid_point {z : HomVec n} (hz : z ≠ 0) :
    ∀ᵐ A : Rows n, project A z ≠ 0 := by
  let K := LinearMap.ker (parameters z).toLinearMap
  have ne : K ≠ ⊤ := by
    intro he
    obtain ⟨a,ha⟩ := parameters_surj hz 1
    have h : a ∈ K := he.symm ▸ Submodule.mem_top
    exact one_ne_zero (ha.symm.trans (LinearMap.mem_ker.mp h))
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume K ne)
  intro A h
  exact (show project A z = 0 from not_not.mp h)

theorem good_ae (hz : (0 : HomVec n) ∈ closure (C \ {0})) (h : LinkCharts (Link C r)) :
    ∀ᵐ A : Rows n, Good C r (project A) := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense (↥(C \ {0}))
  have ha : ∀ᵐ A : Rows n, ∀ x ∈ D, project A x.val ≠ 0 :=
    (ae_ball_iff hD).mpr fun x _ => avoid_point x.property.2
  filter_upwards [ha,avoid_link h] with A hA hl
  refine ⟨hl,?_⟩
  have sub : C \ {0} ⊆ closure {z | z ∈ C ∧ project A z ≠ 0} := by
    intro z hzc
    apply mem_closure_iff_nhds.mpr
    intro U hu
    let x : ↥(C \ {0}) := ⟨z,hzc⟩
    obtain ⟨y,hy,hyD⟩ := mem_closure_iff_nhds.mp (hd x) _
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hu)
    exact ⟨y.val,hy,y.property.1,hA y hyD⟩
  intro z hz'
  by_cases e : z = 0
  · rw [e]
    exact closure_minimal sub isClosed_closure hz
  exact sub ⟨hz',e⟩

theorem joint_projections (hz : (0 : HomVec n) ∈ closure (C \ {0})) (h : SmoothAway C 2) :
    ∃ r : ℝ, 0 < r ∧ ∃ (ι : Type) (_ : Fintype ι) (P : ι → HomVec n →L[ℂ] Base),
      (∀ i, Good C r (P i)) ∧ ∀ z : HomVec n, (∀ i, P i z = 0) → z = 0 := by
  classical
  obtain ⟨r,hr,link⟩ := sphere_charts h
  have hg := good_ae hz (r := r) link
  let J := {A : Rows n // Good C r (project A)}
  let U (a : J) : Set (HomVec n) := {z | project a.val z ≠ 0}
  have op (a) : IsOpen (U a) := isOpen_ne_fun (project a.val).continuous continuous_const
  have cover : sphere (0 : HomVec n) 1 ⊆ ⋃ a, U a := by
    intro z hz'
    have hn : z ≠ 0 := by rintro rfl; simp at hz'
    obtain ⟨A,hA,ha⟩ := (hg.and (avoid_point hn)).exists
    exact mem_iUnion.mpr ⟨⟨A,hA⟩,ha⟩
  obtain ⟨S,hS⟩ := (isCompact_sphere _ _).elim_finite_subcover U op cover
  refine ⟨r,hr,↥S,inferInstance,fun a => project a.val.val,fun a => a.val.property,?_⟩
  intro z he
  by_contra hn
  let b : ℂ := ‖z‖
  have hunit : b⁻¹ • z ∈ sphere (0 : HomVec n) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,
      show ‖b‖ = ‖z‖ by simp [b],inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  obtain ⟨a,ha,hne⟩ := mem_iUnion₂.mp (hS hunit)
  apply hne
  rw [map_smul,show project a.val z = 0 from he ⟨a,ha⟩,smul_zero]

end OMA.HodgeStein
