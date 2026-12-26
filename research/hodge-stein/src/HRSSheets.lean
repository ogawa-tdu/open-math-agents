import HRSBranches
import HRSExtends

/-! The number of sheets on a dense regular set is constant if bounded
holomorphic functions extend. Apply the identity principle to the
indicator of the locus with a given fiber cardinality. -/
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


variable {U G : Set Base} {K : Set (HomVec n)} {P : HomVec n →L[ℂ] Base} {k : ℕ}

theorem dense_of_lines (rad : ∀ b : Base, ∃ d : Base, {t : ℂ | b + t • d ∉ G}.Countable) :
    Dense G := by
  intro b
  obtain ⟨d,hd⟩ := rad b
  refine mem_closure_iff_nhds.mpr fun V hv => ?_
  have ht : Tendsto (fun t : ℂ => b + t • d) (𝓝 0) (𝓝 b) := by
    simpa using (show Continuous (fun t : ℂ => b + t • d) by fun_prop).tendsto 0
  obtain ⟨t,ht',hg⟩ := mem_closure_iff_nhds.mp (hd.dense_compl ℂ 0) _ (ht hv)
  exact ⟨_,ht',not_not.mp hg⟩

theorem reindex {E : Type} {j : ℕ} {f : Fin k → E} {g : Fin j → E}
    (hf : Function.Injective f) (hg : Function.Injective g) (eq : range f = range g) :
    ∃ e : Fin k ≃ Fin j, ∀ i, f i = g (e i) := by
  have a (i) : ∃ t, g t = f i := by
    change f i ∈ range g
    rw [← eq]
    exact mem_range_self _
  choose e he using a
  have inj : Function.Injective e := by
    intro i i' h
    apply hf
    rw [← he,← he,h]
  have sur : Function.Surjective e := by
    intro j
    obtain ⟨i,hi⟩ := (show g j ∈ range f by rw [eq]; exact mem_range_self _)
    exact ⟨i,hg ((he i).trans hi)⟩
  exact ⟨Equiv.ofBijective e ⟨inj,sur⟩,fun i => (he i).symm⟩

def Sheets (K : Set (HomVec n)) (P : HomVec n →L[ℂ] Base) (b : Base) (k : ℕ) : Prop :=
  ∃ g : Fin k → Base → HomVec n, (∀ i, AnalyticAt ℂ (g i) b) ∧
    ∀ᶠ y in 𝓝 b, Function.Injective (fun i => g i y) ∧
      K ∩ P ⁻¹' {y} = range (fun i => g i y)

theorem Sheets.unique {b : Base} {j : ℕ} (h : Sheets K P b k) (h' : Sheets K P b j) :
    k = j := by
  obtain ⟨f,_,hf⟩ := h
  obtain ⟨g,_,hg⟩ := h'
  obtain ⟨i,e⟩ := hf.self_of_nhds
  obtain ⟨i',e'⟩ := hg.self_of_nhds
  obtain ⟨q,_⟩ := reindex i i' (e.symm.trans e')
  simpa using Fintype.card_congr q

theorem Sheets.near {b : Base} (h : Sheets K P b k) : ∀ᶠ y in 𝓝 b, Sheets K P y k := by
  obtain ⟨f,hf,he⟩ := h
  filter_upwards [eventually_all.mpr (fun i => (hf i).eventually_analyticAt),
    eventually_eventually_nhds.mpr he] with y hy hz
  exact ⟨f,hy,hz⟩

theorem uniform_sheets (ext : ExtendsBounded U G) (op : IsOpen (U ∩ G))
    (conn : IsPreconnected U) (ne : (U ∩ G).Nonempty)
    (sh : ∀ b ∈ U ∩ G, ∃ k, Sheets K P b k) :
    ∃ k, ∀ b ∈ U ∩ G, Sheets K P b k := by
  classical
  obtain ⟨b,hb⟩ := ne
  obtain ⟨k,hk⟩ := sh b hb
  let f : Base → ℂ := fun x => if Sheets K P x k then 1 else 0
  have near (x : Base) (hx : x ∈ U ∩ G) : f =ᶠ[𝓝 x] fun _ => f x := by
    obtain ⟨j,hj⟩ := sh x hx
    filter_upwards [hj.near] with y hy
    have iff : Sheets K P y k ↔ Sheets K P x k :=
      ⟨fun h => (hy.unique h) ▸ hj,fun h => (hj.unique h) ▸ hy⟩
    simp only [f,iff]
  obtain ⟨g,hg,eq⟩ := ext f (fun x hx => analyticAt_const.congr (near x hx).symm)
    ⟨1,fun x _ => by dsimp [f]; split <;> simp⟩
  have a : AnalyticOnNhd ℂ g U := hg
  have eq' : EqOn g (fun _ => (1 : ℂ)) U := by
    apply a.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) conn hb.1
    filter_upwards [op.mem_nhds hb,hk.near] with x hx h
    rw [eq hx]
    simp [f,h]
  refine ⟨k,fun x hx => ?_⟩
  have h := (eq hx).symm.trans (eq' hx.1)
  by_contra hn
  simp [f,hn] at h

end OMA.HodgeStein
