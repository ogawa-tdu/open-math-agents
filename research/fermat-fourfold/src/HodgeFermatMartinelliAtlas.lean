import HodgeFermatResidueDescentCharts
import HodgeFermatGlobalResidueLocalChart

/-! Four-coordinate charts of the official Fermat cubic, with genuine local
inverses. One nonzero homogeneous coordinate is normalized to one and a
second one is recovered by a local branch of the cubic root. -/
namespace OMA.FermatFourfold.Pham.ResidueCharts
open OMA.S_wp_hodge_conjecture OMA.HolomorphicSurface Filter
open scoped Topology
noncomputable section

structure ProjectiveChart where
  base : cubic
  pivot : Fin 6
  solved : Fin 5
  branch : ℂ
  branch_ne : branch ≠ 0

namespace ProjectiveChart
variable (A : ProjectiveChart)

def target : Set (Fin 4 → ℂ) := rhs ⁻¹' ((cubeChart A.branch A.branch_ne).target ∩ {0}ᶜ)
def lift := fill A.pivot A.solved (cubeChart A.branch A.branch_ne)
def point (y : Fin 4 → ℂ) : HSpace 5 := projPt (A.lift y)
def coord := parameters A.pivot A.solved
def source : Set cubic := {x | x.val (A.pivot,A.pivot) ≠ 0 ∧
  normalized A.pivot x.val (A.pivot.succAbove A.solved) ∈
    (cubeChart A.branch A.branch_ne).source ∩ {0}ᶜ}

theorem hol : HolLiftInto cubic A.target A.lift := fill_hol A.branch_ne A.pivot A.solved

theorem coord_mem {x : cubic} (hx : x ∈ A.source) : A.coord x.val ∈ A.target := by
  change rhs (parameters A.pivot A.solved x.val) ∈ (cubeChart A.branch A.branch_ne).target ∩ {0}ᶜ
  rw [rhs_parameters x.property hx.1]
  exact ⟨(cubeChart A.branch A.branch_ne).map_source hx.2.1, pow_ne_zero _ hx.2.2⟩

theorem point_coord {x : cubic} (hx : x ∈ A.source) : A.point (A.coord x.val) = x.val := by
  refine (congrArg projPt ?_).trans (normalized_spec x.property hx.1).2.2
  funext k
  induction k using A.pivot.succAboveCases with
  | x => simpa [lift,fill] using (normalized_spec x.property hx.1).1.symm
  | p k =>
    induction k using A.solved.succAboveCases with
    | x =>
      simp only [lift,fill,coord,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same,
        rhs_parameters x.property hx.1]
      exact (cubeChart A.branch A.branch_ne).left_inv hx.2.1
    | p k => simp [lift,fill,coord,parameters]

theorem normalized_proj {i : Fin 6} (v : Fin 6 → ℂ) (hi : v i ≠ 0) (k : Fin 6) :
    normalized i (projPt v) k = v k / v i := by
  have hv : v ≠ 0 := fun h => hi (congrFun h i)
  have hd := projPt_den_ne_zero hv
  change (v k * star (v i) / _) / (v i * star (v i) / _) = _
  field_simp [hd,hi,show star (v i) ≠ 0 by simpa using hi]

theorem normalized_lift (y : Fin 4 → ℂ) (k : Fin 6) :
    normalized A.pivot (A.point y) k = A.lift y k := by
  have h : A.lift y A.pivot = 1 := by simp [lift,fill]
  rw [point, normalized_proj _ (h ▸ one_ne_zero) k, h, div_one]

theorem coord_point (y : Fin 4 → ℂ) : A.coord (A.point y) = y := by
  funext k
  simp [coord,parameters,A.normalized_lift,lift,fill]

theorem point_mem_source {y : Fin 4 → ℂ} (hy : y ∈ A.target) :
    (⟨A.point y,(A.hol.2.2 y hy).2⟩ : cubic) ∈ A.source := by
  refine ⟨(diag_iff A.pivot (A.hol.2.2 y hy).1).mpr (by simp [lift,fill]),?_⟩
  change normalized A.pivot (A.point y) _ ∈ _
  rw [A.normalized_lift]
  simp only [lift,fill,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same]
  let Q := cubeChart A.branch A.branch_ne
  refine ⟨Q.map_target hy.1,?_⟩
  intro he
  have h : (Q.symm (rhs y))^3 = rhs y := Q.right_inv hy.1
  change Q.symm (rhs y) = 0 at he
  exact hy.2 (by simpa [he] using h.symm)

theorem source_open : IsOpen A.source := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h1 : ∀ᶠ w : cubic in 𝓝 x, w.val (A.pivot,A.pivot) ≠ 0 :=
    ((continuous_apply _).comp continuous_subtype_val).continuousAt.eventually_ne hx.1
  have h2 := ((continuous_apply (A.pivot.succAbove A.solved)).continuousAt.comp
    ((normalized_diff A.pivot hx.1).continuousAt.comp continuous_subtype_val.continuousAt))
    (((cubeChart A.branch A.branch_ne).open_source.inter isClosed_singleton.isOpen_compl).mem_nhds hx.2)
  exact h1.and h2

theorem point_smoothOn (n : ℕ) : ContDiffOn ℝ n A.point A.target := by
  intro y hy
  let Q := cubeChart A.branch A.branch_ne
  let T : Set ℂ := Q.target ∩ {0}ᶜ
  have hT : IsOpen T := Q.open_target.inter isClosed_singleton.isOpen_compl
  have hinv : DifferentiableOn ℂ Q.symm T := by
    intro b hb
    have hv : (Q.symm b)^3 = b := Q.right_inv hb.1
    have hn : Q.symm b ≠ 0 := fun he => hb.2 (by simpa [he] using hv.symm)
    exact (Q.hasDerivAt_symm hb.1 (f' := 3 * Q.symm b^2) (by simp [hn])
      (by simpa [Q,cubeChart] using hasDerivAt_pow 3 (Q.symm b))).differentiableAt.differentiableWithinAt
  have hb : rhs y ∈ T := hy
  have hinvAt := (hinv.contDiffOn (n := n) hT _ hb).contDiffAt (hT.mem_nhds hb)
  have hR : ContDiff ℂ n rhs := by unfold rhs; fun_prop
  have hg : ContDiffAt ℂ n A.lift y := by
    apply contDiffAt_pi.mpr
    intro k
    induction k using A.pivot.succAboveCases with
    | x => simpa [lift,fill] using (contDiffAt_const (𝕜 := ℂ) (n := n) (c := (1 : ℂ)) (x := y))
    | p k =>
      induction k using A.solved.succAboveCases with
      | x => simpa [lift,fill,Q,Function.comp_def] using hinvAt.comp y hR.contDiffAt
      | p k =>
        simp only [lift,fill,Fin.insertNth_apply_succAbove]
        fun_prop
  exact ((GlobalResidue.ClosedChart.proj_smoothAt n (A.hol.2.2 y hy).1).comp y
    (hg.restrict_scalars ℝ)).contDiffWithinAt

private def pointOnCubic (y : Fin 4 → ℂ) : cubic := by
  classical
  exact if hy : y ∈ A.target then ⟨A.point y,(A.hol.2.2 y hy).2⟩ else A.base

private theorem coe_pointOnCubic {y : Fin 4 → ℂ} (hy : y ∈ A.target) :
    (A.pointOnCubic y).val = A.point y := by simp [pointOnCubic,hy]

def toOpenPartialHomeomorph (A : ProjectiveChart) : OpenPartialHomeomorph cubic (Fin 4 → ℂ) where
  toFun x := A.coord x.val
  invFun := A.pointOnCubic
  source := A.source
  target := A.target
  map_source' _ hx := A.coord_mem hx
  map_target' y hy := by simpa [pointOnCubic,hy] using A.point_mem_source hy
  left_inv' x hx := Subtype.ext ((A.coe_pointOnCubic (A.coord_mem hx)).trans (A.point_coord hx))
  right_inv' y hy := by rw [A.coe_pointOnCubic hy, A.coord_point]
  open_source := A.source_open
  open_target := A.hol.1
  continuousOn_toFun := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro k
    exact (continuous_apply (A.pivot.succAbove (A.solved.succAbove k))).continuousAt.comp
      ((normalized_diff A.pivot hx.1).continuousAt.comp continuous_subtype_val.continuousAt)
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (A.point_smoothOn 1).continuousOn.congr fun y hy => A.coe_pointOnCubic hy

theorem symm_smoothOn : ContDiffOn ℝ 1 (fun y => (A.toOpenPartialHomeomorph.symm y : HSpace 5))
    A.toOpenPartialHomeomorph.target :=
  (A.point_smoothOn 1).congr fun _ hy => A.coe_pointOnCubic hy

theorem symm_coe {y : Fin 4 → ℂ} (hy : y ∈ A.target) :
    (A.toOpenPartialHomeomorph.symm y : HSpace 5) = A.point y := A.coe_pointOnCubic hy
end ProjectiveChart

theorem exists_projectiveChart (x : cubic) :
    ∃ A : ProjectiveChart, x ∈ A.toOpenPartialHomeomorph.source := by
  obtain ⟨i,j,hi,hj⟩ := exists_chart_indices x.property
  exact ⟨⟨x,i,j,_,hj⟩,hi,cube_source hj,hj⟩

end
end OMA.FermatFourfold.Pham.ResidueCharts
