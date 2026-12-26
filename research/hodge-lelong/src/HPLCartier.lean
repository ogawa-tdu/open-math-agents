import HPLBase

/-! Effective analytic Cartier data. A local equation is regular in the
ring of germs, and the transition unit is determined by its values off
the divisor, even on a disconnected variety. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

def Regular (s : Section L) : Prop := Dense {x : Y | s.NZ x.val}

theorem nz_open (hs : SmoothProj n d Y) (s : Section L) :
    IsOpen {x : Y | s.NZ x.val} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨i,hi,hne⟩ := hx
  have c := HolOn.continuousOn (s.hol i) hs
  have m : x ∈ Subtype.val ⁻¹' L.U i := hi
  filter_upwards [(L.opened i).mem_nhds m,
    (c.continuousAt ((L.opened i).mem_nhds m)).eventually_ne hne] with y hy hn
  exact ⟨i,hy,hn⟩

theorem zeros_compact (hs : SmoothProj n d Y) (s : Section L) :
    IsCompact s.zeros := by
  let : CompactSpace Y := isCompact_iff_compactSpace.mp (compact_proj hs.1)
  have e : s.zeros = Subtype.val '' ({x : Y | s.NZ x.val}ᶜ) := by
    ext x
    exact ⟨fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩⟩
  rw [e]
  exact (nz_open hs s).isClosed_compl.isCompact.image continuous_subtype_val

/-- Cancellation already holds in continuous functions on every open
subset of a local frame. This includes holomorphic local equations. -/
theorem cancel_on {s : Section L} (h : Regular s) {i : L.ι} {U : Set Y}
    (ho : IsOpen U) (sub : U ⊆ Subtype.val ⁻¹' L.U i)
    {f g : Y → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (eq : ∀ x ∈ U, f x * s.val i x.val = g x * s.val i x.val) :
    EqOn f g U := by
  intro x hx
  by_contra ne
  have m := ho.mem_nhds hx
  have a := (hf.continuousAt m).sub (hg.continuousAt m)
  have b : ∀ᶠ y in 𝓝 x, f y - g y ≠ 0 := a.eventually_ne (sub_ne_zero.mpr ne)
  obtain ⟨y,⟨hy,hn⟩,hy'⟩ := mem_closure_iff_nhds.mp (h x) _ (inter_mem m b)
  exact hn (sub_eq_zero.mpr (mul_right_cancel₀ ((s.nz_iff y.property (sub hy)).mp hy')
    (eq y hy)))

theorem unit_unique (hs : SmoothProj n d Y) {s : Section L} (h : Regular s)
    (i j : L.ι) {t : HSpace n → ℂ} (ht : HolOn Y d (L.U i ∩ L.U j) t)
    (e : ∀ x ∈ Y, x ∈ L.U i → x ∈ L.U j → s.val i x = t x * s.val j x) :
    ∀ x ∈ Y, x ∈ L.U i → x ∈ L.U j → t x = L.t i j x := by
  have h₀ : IsOpen (Subtype.val ⁻¹' (L.U i ∩ L.U j) : Set Y) :=
    (L.opened i).inter (L.opened j)
  have he := cancel_on h (i := j) h₀ (fun _ h' => h'.2) (ht.continuousOn hs)
    (HolOn.continuousOn (L.hol i j) hs)
    (fun y hy => (e y.val y.property hy.1 hy.2).symm.trans (s.glue i j _ y.property hy.1 hy.2))
  exact fun x hx hi hj => he (x := ⟨x,hx⟩) ⟨hi,hj⟩

/-- A family of local equations on a specified cover. The same cover
is used for the singular and exponential connecting classes below. -/
structure Effective (Y : Set (HSpace n)) (d : ℕ) where
  line : HolLine Y d
  eqn : Section line
  regular : Regular eqn

def Effective.support (D : Effective Y d) := D.eqn.zeros

theorem Effective.support_closed (hs : SmoothProj n d Y) (D : Effective Y d) :
    IsClosed D.support := (zeros_compact hs D.eqn).isClosed

theorem Effective.no_interior (D : Effective Y d) :
    interior (Subtype.val ⁻¹' D.support : Set Y) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨y,hy,hz⟩ := mem_closure_iff_nhds.mp (D.regular x) _
    (mem_interior_iff_mem_nhds.mp hx)
  exact hy.2 hz

end OMA.HodgeLelong
