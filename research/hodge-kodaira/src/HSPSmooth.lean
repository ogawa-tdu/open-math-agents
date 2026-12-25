import HSPResidual
import HSPMatch
import HSPChange
import HSPTest

/-! Exact chart comparison, with the same global smooth test for the two
independent smooth inputs. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}

open LocalEnergy
variable {P : WeightedCover p} {i : ↥p} (c : Coefficients P i)
    (F : Frames L B) (M : HermMetric B) (s r : SmoothSec B)
variable (C : ∀ j : ↥p, Chart j.val) {φ b : HChartSpace d → ℝ}


theorem combine (a : Realizes c C) {x} (hx : x ∈ tsupport c.χ) :
    (b x : ℂ) * forcing c F s r x - (∑ j, divTerm c F r φ b x j) =
      term₀ c F s C b x - ∑ j, term₁ c F r C φ b x j := by
  have eq (j : Fin d) : term₁ c F r C φ b x j =
      (b x : ℂ) * (grad c.χ j x * action (P := P) (i := i) F r C x j) +
        divTerm c F r φ b x j := by
    rw [term₁,divTerm,row_formula c F r C a hx]
    ring
  simp only [forcing_formula c F s r C a hx,eq,Finset.sum_add_distrib,← Finset.mul_sum,term₀]
  ring

theorem smooth_pairing (hs : SmoothProj n d Y) (a : Realizes c C)
    (sm : ∀ k : ℕ, ContDiff ℝ k φ)
    (weight : ∀ u ∈ Active P i,
      Real.exp (-φ u) = M.weight (F.idx i.val) (i.val.point u)) :
    c.SmoothPairing F M φ := by
  intro b hb hc
  obtain ⟨t,v,g,hz,hd⟩ := lift_test P C i F c.compactχ.isCompact c.active
    (probeFn φ c.χ b)
    (fun _ _ k => ((probe_test sm c.smoothχ hb hc).1 k).contDiffAt)
    (by
      intro x hx
      have h : c.χ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      simp [probeFn,h])
  refine ⟨t,?_⟩
  intro s r
  have e : ⟪embedL2 P F M t,embedL2 P F M s⟫_ℂ =
      ∫ x in tsupport c.χ, term₀ c F s C b x := by
    rw [embed_change P C i F M t s c.compactχ.isCompact c.active hz]
    refine setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun x hx => ?_
    rw [v x (c.active hx),← weight x (c.active hx),term₀,valAt,
      ← probe_cancel (φ := φ) (χ := c.χ) (b := b)]
    ring
  have d' : ⟪dbL2 P F M t,dbL2 P F M r⟫_ℂ =
      ∫ x in tsupport c.χ, ∑ j, term₁ c F r C φ b x j := by
    rw [db_change P C i F M t r hs c.compactχ.isCompact c.active hd]
    refine setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun x hx => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [g x (c.active hx),← weight x (c.active hx),mul_assoc,probe_grad sm c.smoothχ hb hc]
    rfl
  rw [e,d',residual_test c F M s r sm hb,
    ← integral_sub (term₀_int c F s C hb) (term₁_int c F r C sm hb)]
  exact setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun _ hx =>
    combine c F s r C a hx

theorem smooth_pairing_twist (hs : SmoothProj n d Y) (a : Realizes c C)
    (N : HermMetric L) (q : ℕ) (hp : Potential hs N q i.val φ) :
    c.SmoothPairing (twistFrames hs L q) (N.twist (fsMetric hs) q) φ :=
  smooth_pairing c _ _ C hs a hp.1 (potential_weight hs N q P i hp)

end OMA.HodgeKodaira.Pairing
