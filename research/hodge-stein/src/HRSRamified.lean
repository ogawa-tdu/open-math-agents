import HRSCluster
import HRSRegularDense
import HRSManifoldOpen
import HRSRemovable

/-! Bounded symmetric coefficients across the branch locus. Compactness
gives one limiting tuple at each base point. Density in the source gives
vanishing on all sheets, so the finite probes recover the entire fiber. -/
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

theorem ramified_fibers (hk : IsCompact K) (ou : IsOpen U) (o : (0 : Base) ∈ U)
    (og : IsOpen G) (dg : Dense G) (ext : ExtendsBounded U G)
    (sh : ∀ b ∈ U ∩ G, Sheets K P b k)
    (den : ∀ z ∈ K, P z ∈ U → z ∈ closure {x | x ∈ K ∧ P x ∈ U ∩ G}) :
    FiberPolynomials K P := by
  classical
  obtain ⟨f,hf⟩ := exists_lists sh
  have lim (b : Base) : ∃ v : Fin k → HomVec n, b ∈ U →
      (∀ i, v i ∈ K ∧ P (v i) = b) ∧ MapClusterPt v (𝓝[U ∩ G] b) f := by
    by_cases hb : b ∈ U
    · obtain ⟨v,hv⟩ := limit_tuple hk hf ou dg hb
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun e => (hb e).elim⟩
  choose v hv using lim
  let S (b : Base) := Finset.univ.image (v b)
  let D := Fintype.card (Fin k)
  have card b : (S b).card ≤ D := Finset.card_image_le.trans_eq Finset.card_univ
  have coeff := extended_coeff ext (ou.inter og) hk sh hf
  have near : U ∈ 𝓝[≠] (0 : Base) := mem_nhdsWithin_of_mem_nhds (ou.mem_nhds o)
  refine ⟨D,S,?_,fun L => ?_⟩
  · obtain ⟨m,A,test⟩ := finite_probes n D
    filter_upwards [near] with b hb
    refine ⟨card b,fun z => ⟨?_,?_⟩⟩
    · intro hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      exact (hv b hb).1 j
    · rintro ⟨hz,rfl⟩
      apply test z _ (card _)
      intro i
      obtain ⟨a,ha,he⟩ := coeff (A i)
      have van := limit_vanish hf ha he hb (den _ hz hb)
      rw [limit_product hb (hv _ hb).2 ha he] at van
      obtain ⟨j,hj,eq⟩ := Finset.prod_eq_zero_iff.mp van
      exact ⟨_,Finset.mem_image_of_mem _ hj,sub_eq_zero.mp eq⟩
  · obtain ⟨a,ha,he⟩ := coeff L
    refine ⟨a,fun i => ?_,?_⟩
    · filter_upwards [near] with b hb using (ha i b hb).differentiableAt
    filter_upwards [near] with b hb
    intro t
    rw [limit_product hb (hv _ hb).2 ha he]
    simp [S,Finset.prod_eq_zero_iff,sub_eq_zero]

theorem projection_at_regular {C : Set (HomVec n)} {r : ℝ}
    (hc : IsClosed C) (h : SmoothAway C 2) (good : Good C r P)
    (reg : C ⊆ closure {z | z ∈ C ∧ 𝓝 (P z) ≤ Filter.map P (𝓝[C] z)}) :
    FiberPolynomials (Trunc C r) P := by
  have hk := trunc_compact hc r
  obtain ⟨G,og,s,rad,par⟩ := generic_open h P hk
  obtain ⟨ε,hε,miss⟩ := Metric.mem_nhds_iff.mp (link_separated hc good)
  let U := Metric.ball (0 : Base) ε
  have ou : IsOpen U := Metric.isOpen_ball
  have o : (0 : Base) ∈ U := Metric.mem_ball_self hε
  have dg : Dense G := dense_of_lines rad
  have ext := extends_of_lines ou og rad par
  have avoid (b) (hb : b ∈ U) : b ∉ P '' Link C r := miss hb
  have ne : (U ∩ G).Nonempty := mem_closure_iff_nhds.mp (dg 0) _ (ou.mem_nhds o)
  have sh : ∀ b ∈ U ∩ G, ∃ j, Sheets (Trunc C r) P b j :=
    fun b hb => s b hb.2 (avoid b hb.1)
  obtain ⟨j,hj⟩ := uniform_sheets ext (ou.inter og) (convex_ball _ _).isPreconnected ne sh
  exact ramified_fibers hk ou o og dg ext hj (fun _ hz => dense_above reg ou dg avoid hz)

/-- Isolated-point extension for closed sets with the punctured
complex threefold charts of the Hodge project, in every ambient dimension. -/
theorem isolated (n : ℕ) : IsolatedExtension n := by
  intro C hc hz h
  obtain ⟨r,hr,ι,fi,P,good,sep,reg⟩ := regular_joint_projections hz h
  exact isolated_of_joint hc hz hr P good sep
    (fun i => projection_at_regular hc h (good i) (reg i))

end OMA.HodgeStein
