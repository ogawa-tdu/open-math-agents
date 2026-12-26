import HPLJetCount
import HPLMoving
import WLHeight

/-! The height of the section is independent of the local frame. On its
complement the reciprocal is the squared norm of the quotients plus one. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

variable {m : ℕ} {t : Fin (m+1) → Section L} (s : Section L)

/-- Ratio of squared norms, including at the zero set. -/
def localHeight (t : Fin (m+1) → Section L) (i : L.ι) (x : HSpace n) :=
  Complex.normSq (s.val i x) /
    (Complex.normSq (s.val i x) + mass (n := m) (fun j => (t j).val i x))

theorem height_glue (t : Fin (m+1) → Section L) {i k : L.ι} {x : HSpace n} (hx : x ∈ Y)
    (hi : x ∈ L.U i) (hk : x ∈ L.U k) : localHeight s t i x = localHeight s t k x := by
  have h : mass (n := m) (fun j => (t j).val i x) =
      Complex.normSq (L.t i k x) * mass (n := m) (fun j => (t j).val k x) := by
    rw [mass,mass,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [(t j).glue i k x hx hi hk,map_mul]
  rw [localHeight,localHeight,s.glue i k x hx hi hk,map_mul,h,← mul_add,
    mul_div_mul_left _ _ (Complex.normSq_pos.mpr (L.ne i k x hx hi hk)).ne']

open Classical in
def sectionHeight (t : Fin (m+1) → Section L) (x : HSpace n) :=
  if hx : x ∈ Y then localHeight s t (L.cover x hx).choose x else 0

theorem height_frame (t : Fin (m+1) → Section L) {i : L.ι} {x : HSpace n} (hx : x ∈ Y)
    (hi : x ∈ L.U i) : sectionHeight s t x = localHeight s t i x := by
  rw [sectionHeight,dif_pos hx]
  exact height_glue s t hx (L.cover x hx).choose_spec hi

theorem height_denom (hs : SmoothProj n d Y) (h : SpansJets t) {i : L.ι}
    {x : HSpace n} (hx : x ∈ Y) (hi : x ∈ L.U i) :
    0 < Complex.normSq (s.val i x) + mass (n := m) (fun j => (t j).val i x) := by
  obtain ⟨j,hj⟩ := jets_cover hs h hx hi
  exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (mass_pos (fun e => hj (congrFun e j)))

theorem sectionHeight_continuous (hs : SmoothProj n d Y) (h : SpansJets t) :
    ContinuousOn (sectionHeight s t) Y := by
  intro x hx
  obtain ⟨i,hi⟩ := L.cover x hx
  obtain ⟨T,op,eq⟩ := ambient_open (L.opened i)
  have sc : ContinuousWithinAt (fun x => Complex.normSq (s.val i x)) Y x :=
    Complex.continuous_normSq.continuousAt.comp_continuousWithinAt
      (HolOn.continuousWithinAt (s.hol i) hs hx hi)
  have tc : ContinuousWithinAt (fun x => mass (n := m) (fun j => (t j).val i x)) Y x :=
    (show Continuous (mass (n := m)) by unfold mass; fun_prop).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.mpr fun j => HolOn.continuousWithinAt ((t j).hol i) hs hx hi)
  have lc : ContinuousWithinAt (localHeight s t i) Y x :=
    sc.div (sc.add tc) (height_denom s hs h hx hi).ne'
  apply (continuousWithinAt_inter (s := Y) (op.mem_nhds ((eq _ hx).mpr hi))).mp
  exact (lc.mono inter_subset_left).congr
    (fun y hy => height_frame s t hy.1 ((eq _ hy.1).mp hy.2)) (height_frame s t hx hi)

theorem sectionHeight_zero (hs : SmoothProj n d Y) (h : SpansJets t)
    (x : HSpace n) (hx : x ∈ Y) : sectionHeight s t x ≤ 0 ↔ x ∈ s.zeros := by
  obtain ⟨i,hi⟩ := L.cover x hx
  rw [height_frame s t hx hi,localHeight,div_le_iff₀ (height_denom s hs h hx hi),
    zero_mul,s.zeros_iff hx hi]
  exact ⟨fun h' => by_contra fun hn => (Complex.normSq_pos.mpr hn).not_ge h',
    fun e => by rw [e,map_zero]⟩

theorem height_ratio (t : Fin (m+1) → Section L) {i : L.ι} {x : HSpace n}
    (hx : x ∈ Y) (hi : x ∈ L.U i) (hn : s.val i x ≠ 0) :
    sectionHeight s t x = (1 + mass (n := m) (fun j => (t j).val i x / s.val i x))⁻¹ := by
  have e : mass (n := m) (fun j => (t j).val i x / s.val i x) =
      mass (n := m) (fun j => (t j).val i x) / Complex.normSq (s.val i x) := by
    simp only [mass,Complex.normSq_div,Finset.sum_div]
  rw [height_frame s t hx hi,localHeight,e,← div_self (Complex.normSq_pos.mpr hn).ne',
    ← add_div,inv_div]


end OMA.HodgeLelong
