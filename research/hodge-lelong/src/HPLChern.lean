import HPLCartier

/-! Chern comparison from local equations.  EqClass takes the equations
alone, with no transition functions or Chern class as input. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

variable {ι : Type} {U : ι → Set (HSpace n)} {f : ι → HSpace n → ℂ}

/-- The first class obtained from logarithms of the *ratios of the
equations*.  We write the ratio by cross multiplication, so its extension
through a zero is part of the assertion. -/
def EqClass (Y : Set (HSpace n)) (d : ℕ) (U : ι → Set (HSpace n))
    (f : ι → HSpace n → ℂ) (x : H2 Y) : Prop :=
  ∃ (a : Co n 2) (ha : ClosedTwo Y a), coClass ha = x ∧
    ∃ (c : ι → ι → ι → ℤ) (g : ι → ι → HSpace n → ℂ),
      ModelOn Y U a c ∧ LogData Y d U g (fun i j k _ => -c i j k) ∧
      ∀ i j y, y ∈ Y → y ∈ U i → y ∈ U j → f i y = expZ (g i j y) * f j y

theorem eqClass_iff_chern (hs : SmoothProj n d Y) (s : Section L) (reg : Regular s)
    (B : VectorBundleCore ℂ Y ℂ L.ι) (base : ∀ i, B.baseSet i = Subtype.val ⁻¹' L.U i)
    (change : ∀ i j (x : Y), x.val ∈ L.U i → x.val ∈ L.U j →
      (B.localTriv j).coordChangeL ℂ (B.localTriv i) x 1 = L.t i j x.val) (x : H2 Y) :
    EqClass Y d L.U s.val x ↔ RepresentsChern Y d L.U B x := by
  constructor
  · rintro ⟨a,ha,hx,c,g,hc,hg,he⟩
    refine ⟨a,ha,hx,c,hc,base,g,hg,?_⟩
    intro i j y hi hj
    refine (change i j y hi hj).trans ?_
    exact (unit_unique hs reg i j (t := transition g i j) (hg.transition_hol i j)
      (he i j) y.val y.property hi hj).symm
  · rintro ⟨a,ha,hx,c,hc,_,g,hg,e⟩
    refine ⟨a,ha,hx,c,g,hc,hg,?_⟩
    intro i j y hy hi hj
    rw [s.glue i j y hy hi hj,← change i j ⟨y,hy⟩ hi hj,e i j ⟨y,hy⟩ hi hj]

theorem atlas_class (hs : SmoothProj n d Y) (ha : ClosedTwo Y a)
    (M : AtlasModel Y d a) (s : Section (ofAtlas M)) (reg : Regular s) (x : H2 Y) :
    EqClass Y d M.U s.val x ↔ x = coClass ha := by
  have e := eqClass_iff_chern hs s reg (lineBundle hs M.log) (fun _ => rfl)
    (fun i j y hi hj => (lineBundle_change hs M.log i j y hi hj 1).trans (mul_one _)) x
  exact e.trans ((M.realization hs ha).2.2 x)

theorem frame_complement (hs : SmoothProj n d Y)
    (M : AtlasModel Y d a) (s : Section (ofAtlas M)) :
    FrameOff Y s.zeros M.U M.g := by
  refine ⟨s.val,?_,?_,?_⟩
  · intro i x hx
    exact (HolOn.continuousWithinAt (s.hol i) hs hx.1.1 hx.2).mono fun _ hy => hy.1.1
  · intro i y hy hi hz
    exact hy.2 ((s.zeros_iff hy.1 hi).mpr hz)
  · exact fun i j y hy => s.glue i j y hy.1

theorem supported_class (hs : SmoothProj n d Y) (ha : ClosedTwo Y a)
    (M : AtlasModel Y d a) (s : Section (ofAtlas M)) :
    ExactOff Y s.zeros a :=
  M.support hs ha (frame_complement hs M s)

theorem zero_locus_period (hs : SmoothProj n d Y) (ha : ClosedTwo Y a)
    (M : AtlasModel Y d a) (s : Section (ofAtlas M))
    (z : Chain 2 (HSpace n)) (hz : ChainIn (Y \ s.zeros) z) (h : IsCycle z) :
    Finsupp.linearCombination ℚ a z = 0 :=
  exactOff_iff_kills.mp (supported_class hs ha M s) z hz h

end OMA.HodgeLelong
