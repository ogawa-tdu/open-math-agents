import HRSTuple

/-! A limit of ordered regular fibers exists along some ultrafilter,
even when no ordering varies continuously. Every linear test has the
same limiting tuple. Compactness prevents spurious roots. -/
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

variable {f : Base → Fin k → HomVec n} {b : Base}

theorem limit_tuple (hk : IsCompact K) (hf : Lists K P (U ∩ G) f)
    (ou : IsOpen U) (dg : Dense G) (hb : b ∈ U) :
    ∃ v : Fin k → HomVec n, (∀ i, v i ∈ K ∧ P (v i) = b) ∧
      MapClusterPt v (𝓝[U ∩ G] b) f := by
  have ne : (𝓝[U ∩ G] b).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    refine mem_closure_iff_nhds.mpr fun V hv => ?_
    obtain ⟨y,⟨hy,hu⟩,hg⟩ := mem_closure_iff_nhds.mp (dg b) _ (inter_mem hv (ou.mem_nhds hb))
    exact ⟨y,hy,hu,hg⟩
  have cp : IsCompact {v : Fin k → HomVec n | ∀ j, v j ∈ K} :=
    isCompact_pi_infinite fun _ => hk
  have ev : ∀ᶠ y in 𝓝[U ∩ G] b, ∀ j, f y j ∈ K :=
    (show ∀ᶠ y in 𝓝[U ∩ G] b, y ∈ U ∩ G from self_mem_nhdsWithin).mono fun _ hy j => (hf.mem hy j).1
  obtain ⟨v,hv,hc⟩ := cp.exists_mapClusterPt (f := 𝓝[U ∩ G] b) (u := f) (le_principal_iff.mpr ev)
  refine ⟨v,fun i => ⟨hv i,?_⟩,hc⟩
  obtain ⟨V,hV,lim⟩ := mapClusterPt_iff_ultrafilter.mp hc
  have t : Tendsto (fun y => P (f y i)) V (𝓝 (P (v i))) :=
    (P.continuous.tendsto _).comp (tendsto_pi_nhds.mp lim i)
  have t' : Tendsto (fun y : Base => y) V (𝓝 b) := hV.trans nhdsWithin_le_nhds
  apply tendsto_nhds_unique t
  exact t'.congr' ((show ∀ᶠ y in (V : Filter Base), y ∈ U ∩ G from hV self_mem_nhdsWithin).mono fun _ hy => (hf.mem hy i).2.symm)

variable {a : Fin (Fintype.card (Fin k)+1) → Base → ℂ} {L : HomVec n →L[ℂ] ℂ}

theorem limit_product {v : Fin k → HomVec n} (hb : b ∈ U)
    (hc : MapClusterPt v (𝓝[U ∩ G] b) f)
    (ha : ∀ i, ∀ x ∈ U, AnalyticAt ℂ (a i) x)
    (he : ∀ x ∈ U ∩ G, ∀ t : ℂ, (∑ i, a i x * t^i.val) = ∏ j, (t - L (f x j)))
    (t : ℂ) : (∑ i, a i b * t^i.val) = ∏ j, (t - L (v j)) := by
  obtain ⟨V,hV,lim⟩ := mapClusterPt_iff_ultrafilter.mp hc
  have lhs : Tendsto (fun y => ∑ i, a i y * t^i.val) V (𝓝 (∑ i, a i b * t^i.val)) :=
    tendsto_finsetSum _ fun i _ =>
      (((ha i b hb).continuousAt.tendsto.mono_left (hV.trans nhdsWithin_le_nhds)).mul tendsto_const_nhds)
  have rhs : Tendsto (fun y => ∏ j, (t - L (f y j))) V (𝓝 (∏ j, (t - L (v j)))) :=
    tendsto_finsetProd _ fun i _ =>
      tendsto_const_nhds.sub ((L.continuous.tendsto _).comp (tendsto_pi_nhds.mp lim i))
  exact tendsto_nhds_unique (lhs.congr' ((show ∀ᶠ y in (V : Filter Base), y ∈ U ∩ G from hV self_mem_nhdsWithin).mono
    (fun _ hy => he _ hy t))) rhs

theorem limit_vanish (hf : Lists K P (U ∩ G) f)
    (ha : ∀ i, ∀ x ∈ U, AnalyticAt ℂ (a i) x)
    (he : ∀ x ∈ U ∩ G, ∀ t : ℂ, (∑ i, a i x * t^i.val) = ∏ j, (t - L (f x j)))
    {z : HomVec n} (hb : P z ∈ U) (hz : z ∈ closure {x | x ∈ K ∧ P x ∈ U ∩ G}) :
    (∑ i, a i (P z) * (L z)^i.val) = 0 := by
  let F : HomVec n → ℂ := fun x => ∑ i, a i (P x) * (L x)^i.val
  have ct : ContinuousAt F z := by
    unfold ContinuousAt F
    exact tendsto_finsetSum _ fun i _ =>
      (((ha i _ hb).continuousAt.tendsto.comp (P.continuous.tendsto z)).mul
        ((L.continuous.tendsto z).pow i.val))
  by_contra hn
  obtain ⟨x,hx,hk,hg⟩ := mem_closure_iff_nhds.mp hz _ (ct.eventually_ne hn)
  have ex : x ∈ range (f (P x)) := by
    rw [← (hf _ hg).2]
    exact ⟨hk,rfl⟩
  obtain ⟨j,ej⟩ := ex
  apply hx
  dsimp only [F]
  rw [he _ hg]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ej,sub_self])

end OMA.HodgeStein
