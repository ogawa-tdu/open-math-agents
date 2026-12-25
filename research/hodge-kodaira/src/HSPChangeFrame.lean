import HSPChangeDomain
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}
variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)

variable (F : Frames L B) (M : HermMetric B) (t s : SmoothSec B)

def scalarTerm (u : HChartSpace d) : ℂ :=
  (M.weight (F.idx i.val) (i.val.point u) : ℂ) *
    s.val (F.idx i.val) (i.val.point u) * star (t.val (F.idx i.val) (i.val.point u))

def dbTerm (k : Fin d) (u : HChartSpace d) : ℂ :=
  (M.weight (F.idx i.val) (i.val.point u) : ℂ) *
    s.secDb (F.idx i.val) i.val.g u k * star (t.secDb (F.idx i.val) i.val.g u k)

def transDb (k : Fin d) (u : HChartSpace d) : ℂ :=
  ∑ l, s.secDb (F.idx i.val) i.val.g u l * star (back C i j u k l)

def pullDb (k : Fin d) (u : HChartSpace d) : ℂ :=
  (M.weight (F.idx i.val) (i.val.point u) : ℂ) *
    transDb C i j F s k u * star (transDb C i j F t k u)

theorem frame_cancel {a b : B.ι} {x : HSpace n} (hx : x ∈ Y)
    (ha : x ∈ B.U a) (hb : x ∈ B.U b) (v w : ℂ) :
    (M.weight a x : ℂ) * (v * B.t a b x) * star (w * B.t a b x) =
      (M.weight b x : ℂ) * v * star w := by
  rw [M.change a b x hx ha hb,Complex.ofReal_mul,← Complex.mul_conj,star_mul,
    Complex.star_def]
  ring

theorem scalar_transfer {u : HChartSpace d} (h : u ∈ domain i j) :
    scalarTerm j F M t s (coord C i j u) = scalarTerm i F M t s u := by
  obtain ⟨hy,he⟩ := transport_mem C i j h
  have hx := i.val.belongs (i.val.sub (interior_subset h.1))
  have hi := F.mem i.val u (i.val.sub (interior_subset h.1))
  have hj := F.mem j.val _ (j.val.sub (interior_subset hy))
  rw [he] at hj
  rw [scalarTerm,he,scalarTerm,s.glue _ _ _ hx hj hi,t.glue _ _ _ hx hj hi,
    mul_comm (B.t _ _ _) (s.val _ _),mul_comm (B.t _ _ _) (t.val _ _)]
  exact frame_cancel M hx hj hi _ _

theorem db_transfer (hs : SmoothProj n d Y) {u : HChartSpace d}
    (ha : u ∈ Active P i) (h : u ∈ domain i j) (k : Fin d) :
    dbTerm j F M t s k (coord C i j u) = pullDb C i j F M t s k u := by
  obtain ⟨hy,he⟩ := transport_mem C i j h
  have hi := i.val.sub (interior_subset h.1)
  have hj := j.val.sub (interior_subset hy)
  have hx := j.val.belongs hj
  have ha' := F.mem j.val _ hj
  have hb' : j.val.point (coord C i j u) ∈ B.U (F.idx i.val) := by
    rw [he]
    exact F.mem i.val _ hi
  have e (r : SmoothSec B) :
      r.secDb (F.idx j.val) j.val.g (coord C i j u) k =
      transDb C i j F r k u * B.t (F.idx j.val) (F.idx i.val)
        (j.val.point (coord C i j u)) :=
    r.secDb_transfer hs _ _ j.val.hg i.val.hg hj hi ha' hb' he k
      (back_tangent P C i j ha h k)
  rw [dbTerm,e s,e t,frame_cancel M hx ha' hb',he]
  rfl

theorem scalar_cont : ContinuousOn (scalarTerm i F M t s) i.val.K :=
  (((Complex.continuous_ofReal.comp_continuousOn (F.weight_cont M i.val)).mul
    (F.section_cont s i.val)).mul (F.section_cont t i.val).star).mono i.val.sub

theorem db_cont (k : Fin d) : ContinuousOn (dbTerm i F M t s k) i.val.K :=
  (((Complex.continuous_ofReal.comp_continuousOn (F.weight_cont M i.val)).mul
    (F.db_cont s i.val k)).mul (F.db_cont t i.val k).star).mono i.val.sub

end OMA.HodgeKodaira.Pairing
