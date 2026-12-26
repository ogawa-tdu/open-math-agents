import HPLCharts
import HLDivisorCap

/-! A cap supported on a compact analytic submanifold factors through it.

The local decoder and global retraction are adapted from
`LocalInverse.decoder`, `LocalInverse.global_retraction` and
`Geometry.neighborhood_retraction`. The homotopy and range argument
are adapted from `CutTube.tube` and `HLDivisorCap.cap_through_of_exactOff`.
We use only compactness and the chart component of smoothness for the
support. Neither projective equations nor connectedness enter here. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal OMA.PeriodReduction
open Set Filter
open scoped Topology

/-- The original chart inverse is continuous only on the relative image.
This suffices to localize the ambient smooth decoder to that branch. -/
theorem chart_decoder {n d : ℕ} {X : Set (HSpace n)}
    (hs : Charts X d) (x : HSpace n) (hx : x ∈ X) :
    ∃ (U : Set (HChartSpace d)) (g : HChartSpace d → Fin (n+1) → ℂ)
      (W : Set (HSpace n)) (q : HSpace n → HChartSpace d),
      HolLiftInto X U g ∧ IsOpen W ∧ x ∈ W ∧ (∀ k : ℕ, ContDiffOn ℝ k q W) ∧
      MapsTo q W U ∧ ∀ y ∈ W ∩ X, projPt (g (q y)) = y := by
  obtain ⟨U,V,g,h,hg,hV,hxV,im,hc,hleft,hinj⟩ := hs x hx
  have hxe : x ∈ (fun u => projPt (g u)) '' U := im.symm ▸ ⟨hx,hxV⟩
  obtain ⟨u,hu,rfl⟩ := hxe
  obtain ⟨W,q,hW,hxW,hq,hm,he⟩ :=
    immersion_decoder hg.1 hu (chart_smooth hg) (hinj u hu)
  have hcont : Tendsto h (𝓝[X ∩ V] (projPt (g u))) (𝓝 (h (projPt (g u)))) :=
    hc _ ⟨hx,hxV⟩
  rw [hleft u hu] at hcont
  obtain ⟨S,ho,hs,hS⟩ := mem_nhdsWithin.mp (hcont.eventually he)
  refine ⟨U,g,S ∩ (W ∩ V),q,hg,ho.inter (hW.inter hV),⟨hs,hxW,hxV⟩,
    fun k => (hq k).mono (fun _ h => h.2.1), fun _ h => hm h.2.1,?_⟩
  rintro y ⟨⟨hyS,_,hyV⟩,hyX⟩
  have hi : y ∈ (fun u => projPt (g u)) '' U := im.symm ▸ ⟨hyX,hyV⟩
  obtain ⟨v,hv,rfl⟩ := hi
  have inv := hS ⟨hyS,hyX,hyV⟩
  change q (projPt (g (h (projPt (g v))))) = h (projPt (g v)) at inv
  rw [hleft v hv] at inv
  rw [inv]

/-- The local projections fix the submanifold on their common domains.
The smooth cutoff construction turns these projections into one global
ambient map that retracts an open neighborhood onto the compact set. -/
theorem chart_retraction {n d : ℕ} {X : Set (HSpace n)}
    (hc : IsCompact X) (hs : Charts X d) :
    ∃ f : HSpace n → HSpace n, (∀ k : ℕ, ContDiff ℝ k f) ∧
      EqOn f id X ∧ X ⊆ interior (f ⁻¹' X) := by
  apply OMA.SmoothNeighborhood.exists_global_map hc
  intro x hx
  obtain ⟨U,g,W,q,hg,hW,hxW,hq,hm,he⟩ := chart_decoder hs x hx
  refine ⟨W,hW,hxW,fun y => projPt (g (q y)),?_,?_,?_⟩
  · exact fun k => (chart_smooth hg k).comp (hq k) hm
  · exact fun _ hy => (hg.2.2 _ (hm hy)).2
  · exact fun y hy => he y hy

theorem chart_tube {n d e : ℕ} {X Y : Set (HSpace n)} (hs : SmoothProj n d X)
    (hc : IsCompact Y) (ht : Charts Y e) (sub : Y ⊆ X) :
    ∃ (V : Set (HSpace n)) (sv : V ⊆ X), IsOpen (Subtype.val ⁻¹' V : Set X) ∧
      Y ⊆ V ∧ ∃ r : C(↥V, ↥Y),
        Nonempty (ContinuousMap.Homotopy (OMA.HodgeCut.inclusion sv) ((OMA.HodgeCut.inclusion sub).comp r)) := by
  obtain ⟨p,hp,hpx,ux⟩ := neighborhood_retraction hs
  obtain ⟨q,hq,hqy,uy⟩ := chart_retraction hc ht
  have pc := (hp 0).continuous
  have qc := (hq 0).continuous
  let f (a : unitInterval × HSpace n) := a.2 + (a.1 : ℝ) • (q a.2 - a.2)
  have cf : Continuous f := by unfold f; fun_prop
  let bad := f ⁻¹' (interior (p ⁻¹' X))ᶜ
  have cl : IsClosed (Prod.snd '' bad) :=
    isClosedMap_snd_of_compactSpace _ (isOpen_interior.isClosed_compl.preimage cf)
  let W := interior (q ⁻¹' Y) ∩ (Prod.snd '' bad)ᶜ
  have wo : IsOpen W := isOpen_interior.inter cl.isOpen_compl
  let V := X ∩ W
  have sv : V ⊆ X := Set.inter_subset_left
  have qv : ∀ x : ↥V, q x.val ∈ Y :=
    fun x => (interior_subset : interior (q ⁻¹' Y) ⊆ q ⁻¹' Y) x.property.2.1
  let r : C(↥V, ↥Y) := ⟨fun x => ⟨q x.val,qv x⟩,
    (qc.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨V,sv,?_,?_,r,?_⟩
  · have eq : (Subtype.val ⁻¹' V : Set X) = Subtype.val ⁻¹' W := by
      ext x
      exact and_iff_right x.property
    rw [eq]
    exact wo.preimage continuous_subtype_val
  · intro y hy
    refine ⟨sub hy,uy hy,?_⟩
    rintro ⟨⟨t,x⟩,hb,rfl⟩
    change f (t,x) ∉ interior (p ⁻¹' X) at hb
    have eq : q x = x := hqy hy
    apply hb
    simpa [f,eq] using ux (sub hy)
  · let g (a : unitInterval × ↥V) : unitInterval × HSpace n := (a.1,a.2.val)
    have cg : Continuous g := by unfold g; fun_prop
    have lands (a : unitInterval × ↥V) : p (f (g a)) ∈ X := by
      apply (interior_subset : interior (p ⁻¹' X) ⊆ p ⁻¹' X)
      by_contra hn
      exact a.2.property.2.2 ⟨g a,hn,rfl⟩
    refine ⟨{ toFun := fun a => ⟨p (f (g a)),lands a⟩
              continuous_toFun := (pc.comp (cf.comp cg)).subtype_mk _
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro x
      apply Subtype.ext
      change p (f (g (0,x))) = x.val
      simpa [f,g] using (show p x.val = x.val from hpx (sv x.property))
    · intro x
      apply Subtype.ext
      change p (f (g (1,x))) = q x.val
      simpa [f,g] using (show p (q x.val) = q x.val from hpx (sub (qv x)))

variable {n d e : ℕ} {Y : Set (HSpace n)} {a : Co n 2}

theorem analytic_cap (hs : SmoothProj n d Y) {Z : Set (HSpace n)}
    (hc : IsCompact Z) (ch : Charts Z e) (sub : Z ⊆ Y)
    (ha : ClosedTwo Y a) (he : ExactOff Y Z a) (k : ℕ) :
    LinearMap.range (capMap ha k) ≤ LinearMap.range (push sub k) := by
  obtain ⟨V,sv,vo,zv,r,⟨H⟩⟩ := chart_tube hs hc ch sub
  exact (localized_cap ha he hc.isClosed sv vo zv k).trans
    (push_range_le_of_homotopy sv sub r H k)

end OMA.HodgeLelong
