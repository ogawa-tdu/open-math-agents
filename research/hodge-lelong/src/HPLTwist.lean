import HPLChern
import HPLGeneric

/-! Refining Kodaira sections to logarithmic trivialisations. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

theorem expZ_nat (q : ℕ) (z : ℂ) : expZ ((q:ℂ)*z) = expZ z ^ q := by
  induction q with
  | zero => simp [expZ]
  | succ q ih => rw [Nat.cast_succ,add_mul,one_mul,expZ_add,ih,pow_succ]

structure CoordinateAtlas (H : AtlasModel Y d b) where
  π : H.ι → Fin (n+1)
  chart : ∀ i, H.U i ⊆ chartOpen (π i)
  ratio_eq : ∀ i j x, x ∈ Y → x ∈ H.U i → x ∈ H.U j →
    expZ (H.g i j x) = ratio (π i) (π j) x

variable (hs : SmoothProj n d Y) (M : AtlasModel Y d a) {H : AtlasModel Y d b}
  (T : CoordinateAtlas H) (q : ℕ)

def restrictTwist (T : CoordinateAtlas H)
    (s : Section (twist (ofAtlas M) (standard hs) q)) :
    Section (ofAtlas (M.twist H q)) where
  val i := s.val (i.1,T.π i.2)
  hol i _ _ hg u hu hx := s.hol (i.1,T.π i.2) hg u hu ⟨hx.1,T.chart _ hx.2⟩
  glue i j x hx hi hj := by
    have e := s.glue (i.1,T.π i.2) (j.1,T.π j.2) x hx
      ⟨hi.1,T.chart _ hi.2⟩ ⟨hj.1,T.chart _ hj.2⟩
    refine e.trans (congrArg (fun r : ℂ => r * s.val (j.1,T.π j.2) x) ?_)
    change expZ (M.g i.1 j.1 x) * ratio (T.π i.2) (T.π j.2) x ^ q =
      expZ (M.g i.1 j.1 x + (q:ℂ) * H.g i.2 j.2 x)
    rw [expZ_add,expZ_nat,T.ratio_eq _ _ _ hx hi.2 hj.2]

theorem restrictTwist_nz (s : Section (twist (ofAtlas M) (standard hs) q))
    {x : HSpace n} (hx : x ∈ Y) :
    (restrictTwist hs M q T s).NZ x ↔ s.NZ x := by
  obtain ⟨i,hi⟩ := M.log.cover x hx
  obtain ⟨j,hj⟩ := H.log.cover x hx
  exact ((restrictTwist hs M q T s).nz_iff (i := (i,j)) hx ⟨hi,hj⟩).trans
    (s.nz_iff (i := (i,T.π j)) hx ⟨hi,T.chart j hj⟩).symm

theorem restrictTwist_zeros (s : Section (twist (ofAtlas M) (standard hs) q)) :
    (restrictTwist hs M q T s).zeros = s.zeros := by
  ext x
  exact ⟨fun h => ⟨h.1,mt (restrictTwist_nz hs M T q s h.1).mpr h.2⟩,
    fun h => ⟨h.1,mt (restrictTwist_nz hs M T q s h.1).mp h.2⟩⟩

include hs T in
theorem generated_twists :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → Generated (ofAtlas (M.twist H q)) := by
  obtain ⟨N,hN⟩ := kodaira_global_generation hs (ofAtlas M)
  refine ⟨N,fun q hq => ?_⟩
  obtain ⟨m,s,gen⟩ := hN q hq
  refine ⟨m,fun i => restrictTwist hs M q T (s i),fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := gen x hx
  exact ⟨i,(restrictTwist_nz hs M T q (s i) hx).mpr hi⟩

theorem regular_avoid (gen : Generated L) {S : Set Y} (hS : S.Countable) :
    ∃ s : Section L, Regular s ∧ ∀ x ∈ S, x.val ∉ s.zeros := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense Y
  obtain ⟨s,h⟩ := generated_avoid gen (hD.union hS)
  exact ⟨s,hd.mono (fun x hx => h x (Or.inl hx)),fun x hx he => he.2 (h x (Or.inr hx))⟩


end OMA.HodgeLelong
