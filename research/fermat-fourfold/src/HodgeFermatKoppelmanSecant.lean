import HodgeFermatKoppelmanProjective
import HodgeFermatKoppelmanGram

/-! A divided difference of the cubic graph. Near the diagonal its solved
coordinate is a smooth rational expression in the two chart points. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts KoppelmanLeray KoppelmanGram Martinelli Filter Set
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

private def quad (a b : ℂ) := a^2 + a*b + b^2

def secantDen (A : ProjectiveChart) (a y : V) :=
  quad (solvedValue A y) (solvedValue A a)

def graphSecant (A : ProjectiveChart) (a y v : V) : Homogeneous :=
  A.pivot.insertNth 0 (A.solved.insertNth
    (-(∑ i, v i * quad (y i) (a i)) / secantDen A a y) v)

theorem secantDen_self_ne (A : ProjectiveChart) {x : V} (hx : x ∈ A.target) :
    secantDen A x x ≠ 0 := by
  have h : secantDen A x x = 3*(solvedValue A x)^2 := by unfold secantDen quad; ring
  rw [h]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ (solvedValue_ne A hx))

theorem secantDen_continuousAt (A : ProjectiveChart) {a y : V} (ha : a ∈ A.target) (hy : y ∈ A.target) :
    ContinuousAt (fun p : V × V => secantDen A p.1 p.2) (a,y) := by
  let j := A.pivot.succAbove A.solved
  have hA : ContDiffAt ℝ 1 (fun p : V × V => A.lift p.1) (a,y) :=
    (lift_smoothAt A ha 1).comp (a,y) contDiffAt_fst
  have hY : ContDiffAt ℝ 1 (fun p : V × V => A.lift p.2) (a,y) :=
    (lift_smoothAt A hy 1).comp (a,y) contDiffAt_snd
  have hW : ContinuousAt (fun p : V × V => A.lift p.1 j) (a,y) :=
    ((contDiffAt_pi.mp hA) j).continuousAt
  have hZ : ContinuousAt (fun p : V × V => A.lift p.2 j) (a,y) :=
    ((contDiffAt_pi.mp hY) j).continuousAt
  exact ((hZ.pow 2).add (hZ.mul hW)).add (hW.pow 2)

theorem graphSecant_smoothAt (A : ProjectiveChart) {y a u : V} (ha : a ∈ A.target)
    (hy : y ∈ A.target) (hne : secantDen A a y ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (fun p : V × (V × V) => graphSecant A p.2.1 p.1 p.2.2) (y,a,u) := by
  let p := (y,a,u)
  have ha' : ContDiffAt ℝ n (fun q : V × (V × V) => q.2.1) p :=
    contDiffAt_fst.comp p contDiffAt_snd
  have hu' : ContDiffAt ℝ n (fun q : V × (V × V) => q.2.2) p :=
    contDiffAt_snd.comp p contDiffAt_snd
  have hy' : ContDiffAt ℝ n (fun q : V × (V × V) => q.1) p := contDiffAt_fst
  have hs : ContDiffAt ℝ n (fun q : V × (V × V) => secantDen A q.2.1 q.1) p := by
    let j := A.pivot.succAbove A.solved
    have hW := (contDiffAt_pi.mp ((lift_smoothAt A ha n).comp p ha')) j
    have hZ := (contDiffAt_pi.mp ((lift_smoothAt A hy n).comp p hy')) j
    exact ((hZ.pow 2).add (hZ.mul hW)).add (hW.pow 2)
  apply contDiffAt_pi.mpr
  intro k
  induction k using A.pivot.succAboveCases with
  | x => simp only [graphSecant, Fin.insertNth_apply_same]; exact contDiffAt_const
  | p j =>
    induction j using A.solved.succAboveCases with
    | x =>
      simp only [graphSecant, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same,
        div_eq_mul_inv, quad]
      apply ContDiffAt.mul _ (hs.fun_inv hne)
      fun_prop (disch := first | exact (contDiffAt_pi.mp hu') _ |
        exact (contDiffAt_pi.mp hy') _ | exact (contDiffAt_pi.mp ha') _)
    | p j =>
      simp only [graphSecant, Fin.insertNth_apply_succAbove]
      exact (contDiffAt_pi.mp hu') j

private theorem solved_cubic (A : ProjectiveChart) {x : V} (hx : x ∈ A.target) :
    (solvedValue A x)^3 = rhs x := by
  have h : ((cubeChart A.branch A.branch_ne).symm (rhs x))^3 = rhs x :=
    (cubeChart A.branch A.branch_ne).right_inv hx.1
  simpa only [solvedValue, ProjectiveChart.lift, fill, Fin.insertNth_apply_succAbove,
    Fin.insertNth_apply_same] using h

theorem graphSecant_diff (A : ProjectiveChart) {a y : V} (ha : a ∈ A.target)
    (hy : y ∈ A.target) (hden : secantDen A a y ≠ 0) {s : ℂ} {v : V} (he : y-a = s • v) :
    A.lift y - A.lift a = s • graphSecant A a y v := by
  have hd (j : Fin 4) : y j-a j = s*v j := congrFun he j
  have hsum : (∑ i, y i ^ 3) - ∑ i, a i ^ 3 = s * ∑ i, v i * quad (y i) (a i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ← hd]
    unfold quad; ring
  have hsol : (solvedValue A y - solvedValue A a) * secantDen A a y =
      -(s * ∑ i, v i * quad (y i) (a i)) := by
    calc
      _ = (solvedValue A y)^3 - (solvedValue A a)^3 := by unfold secantDen quad; ring
      _ = _ := by rw [solved_cubic A hy, solved_cubic A ha, ← hsum]; unfold rhs; ring
  funext k
  induction k using A.pivot.succAboveCases with
  | x => simp [ProjectiveChart.lift, fill, graphSecant]
  | p j =>
    induction j using A.solved.succAboveCases with
    | x =>
      change solvedValue A y - solvedValue A a = s * graphSecant A a y v _
      simp only [graphSecant, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      rw [← mul_div_assoc, eq_div_iff hden]
      simpa only [mul_neg] using hsol
    | p j => simpa [ProjectiveChart.lift,fill,graphSecant] using hd j

/-- The pivot/free minors of the scaled secant are the four components of v.
In particular the Gram denominator on the blown-up unit directions is nonzero. -/
theorem graphSecant_gram_pos (A : ProjectiveChart) (a y : V) {v : V} (hv : v ≠ 0) :
    0 < gram (A.lift a) (graphSecant A a y v) := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by simpa [funext_iff] using hv
  let k := A.pivot.succAbove (A.solved.succAbove i)
  have hm : minor (A.lift a) (graphSecant A a y v) A.pivot k = v i := by
    simp [minor, k, ProjectiveChart.lift, fill, graphSecant]
  let M := minor (A.lift a) (graphSecant A a y v)
  have h₁ := Finset.single_le_sum (f := fun j => ‖M A.pivot j‖^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ k)
  have h₂ := Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖^2)
    (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)) (Finset.mem_univ A.pivot)
  have h : 0 < ‖M A.pivot k‖^2 := by dsimp [M]; rw [hm]; exact sq_pos_of_pos (norm_pos_iff.mpr hi)
  exact div_pos ((h.trans_le h₁).trans_le h₂) (by norm_num)

end
end OMA.FermatFourfold.Pham.KoppelmanOff
