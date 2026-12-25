import HSPBase

/-! Recover the unweighted smooth components almost everywhere on the cutoff support. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}

open LocalEnergy
variable {P : WeightedCover p} {i : ↥p} (c : Coefficients P i)
    (F : Frames L B) (M : HermMetric B) (s r : SmoothSec B)

variable (i) in
def valAt (u : HChartSpace d) := s.val (F.idx i.val) (i.val.point u)
variable (i) in
def dbAt (j : Fin d) (u : HChartSpace d) := r.secDb (F.idx i.val) i.val.g u j
def row (j : Fin d) (u : HChartSpace d) : ℂ :=
  ∑ l, c.V j l u * dbAt (i := i) F r l u
def forcing (u : HChartSpace d) : ℂ :=
  c.H none u * valAt (i := i) F s u + ∑ l, c.H (some l) u * dbAt (i := i) F r l u

theorem row_continuous (j : Fin d) : ContinuousOn (row c F r j) (tsupport c.χ) := by
  have hs : tsupport c.χ ⊆ i.val.U := fun _ hx => i.val.sub (interior_subset (c.active hx).1)
  exact continuousOn_finsetSum _ fun l _ =>
    (c.Vcont j l).continuousOn.mul ((F.db_cont r i.val l).mono hs)

theorem forcing_continuous : ContinuousOn (forcing c F s r) (tsupport c.χ) := by
  have hs : tsupport c.χ ⊆ i.val.U := fun _ hx => i.val.sub (interior_subset (c.active hx).1)
  exact ((c.Hcont none).continuousOn.mul ((F.section_cont s i.val).mono hs)).add
    (continuousOn_finsetSum _ fun l _ =>
      (c.Hcont (some l)).continuousOn.mul ((F.db_cont r i.val l).mono hs))

include c in
theorem unpack {f : HChartSpace d → ℂ}
    (hf : ContinuousOn (fun u => factor P F M i u * f u) i.val.K) :
    (fun u => pack i.val _ hf u / factor P F M i u) =ᵐ[volume.restrict (tsupport c.χ)] f := by
  have sub : tsupport c.χ ⊆ i.val.K := fun _ hx => interior_subset (c.active hx).1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (pack_ae i.val _ hf),
    ae_restrict_mem (isClosed_tsupport c.χ).measurableSet] with x eq hx
  rw [eq,mul_div_cancel_left₀ _ (factor_ne P F M i (sub hx) (c.active hx).2)]

theorem raw_db (j : Fin d) :
    raw P F M i (dbL2 P F M r) j =ᵐ[volume.restrict (tsupport c.χ)] dbAt (i := i) F r j :=
  unpack c F M (f := dbAt (i := i) F r j)
    ((factor_cont P F M i).mul ((F.db_cont r i.val j).mono i.val.sub))

theorem raw_val :
    (fun x => (embedL2 P F M s).val i x / factor P F M i x)
      =ᵐ[volume.restrict (tsupport c.χ)] valAt (i := i) F s :=
  unpack c F M (f := valAt (i := i) F s)
    ((factor_cont P F M i).mul ((F.section_cont s i.val).mono i.val.sub))

theorem row_eq (j : Fin d) :
    c.raised F M (dbL2 P F M r) j =ᵐ[volume.restrict (tsupport c.χ)] row c F r j := by
  have e : ∀ᵐ x ∂volume.restrict (tsupport c.χ), ∀ k,
      raw P F M i (dbL2 P F M r) k x = dbAt (i := i) F r k x :=
    ae_all_iff.mpr fun k => raw_db c F M r k
  filter_upwards [e] with x hx
  simp only [Coefficients.raised,row,hx]

theorem forcing_eq :
    c.source F M (embedL2 P F M s) (dbL2 P F M r)
      =ᵐ[volume.restrict (tsupport c.χ)] forcing c F s r := by
  have e : ∀ᵐ x ∂volume.restrict (tsupport c.χ), ∀ k,
      raw P F M i (dbL2 P F M r) k x = dbAt (i := i) F r k x :=
    ae_all_iff.mpr fun k => raw_db c F M r k
  filter_upwards [e,raw_val c F M s] with x hx hv
  rw [Coefficients.source,Fintype.sum_option,forcing]
  exact congrArg₂ (· + ·) (congrArg (c.H none x * ·) hv)
    (Finset.sum_congr rfl fun k _ => congrArg (c.H (some k) x * ·) (hx k))

theorem row_test (j : Fin d) (b : HChartSpace d → ℝ) :
    (∫ x, b x • c.raised F M (dbL2 P F M r) j x) =
      ∫ x in tsupport c.χ, (b x : ℂ) * row c F r j x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport c.χ)
    (f := fun x => b x • c.raised F M (dbL2 P F M r) j x) (by
      intro x hx
      have hz (l) : c.V j l x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport (c.V j l) from fun hx' => hx (c.Vsub j l hx'))).eq_of_nhds
      simp [Coefficients.raised,hz])]
  apply integral_congr_ae
  filter_upwards [row_eq c F M r j] with x hx
  simp only [hx,Complex.real_smul]

theorem forcing_test (b : HChartSpace d → ℝ) :
    (∫ x, b x • c.source F M (embedL2 P F M s) (dbL2 P F M r) x) =
      ∫ x in tsupport c.χ, (b x : ℂ) * forcing c F s r x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport c.χ)
    (f := fun x => b x • c.source F M (embedL2 P F M s) (dbL2 P F M r) x) (by
      intro x hx
      have hz (l) : c.H l x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport (c.H l) from fun hx' => hx (c.Hsub l hx'))).eq_of_nhds
      simp [Coefficients.source,hz])]
  apply integral_congr_ae
  filter_upwards [forcing_eq c F M s r] with x hx
  simp only [hx,Complex.real_smul]

end OMA.HodgeKodaira.Pairing
