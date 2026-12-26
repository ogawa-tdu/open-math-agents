import HPLBase
import Mathlib.Analysis.Real.Cardinality

/-! Over ℂ, finite generation gives a single section avoiding any
countable subset. In particular we can make its nonzero locus dense,
without a connectedness assumption on the projective variety. -/
noncomputable section
namespace OMA.HodgeKodaira
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d}

def Section.mix (s t : Section L) (c : ℂ) : Section L where
  val i x := s.val i x + c * t.val i x
  hol i _ _ hg u hu hi :=
    (s.hol i hg u hu hi).add ((t.hol i hg u hu hi).const_mul c)
  glue i j x hx hi hj := by
    rw [s.glue i j x hx hi hj,t.glue i j x hx hi hj]
    ring

def Section.vanish (L : HolLine Y d) : Section L where
  val _ _ := 0
  hol _ _ _ _ _ _ _ := differentiableAt_const _
  glue _ _ _ _ _ _ := (mul_zero _).symm

theorem Section.mix_avoid (s t : Section L) {D : Set Y} (h : D.Countable) :
    ∃ c : ℂ, ∀ x ∈ D, s.NZ x.val ∨ t.NZ x.val → (s.mix t c).NZ x.val := by
  choose i hi using fun x : Y => L.cover x.val x.property
  let f (x : Y) := -s.val (i x) x.val / t.val (i x) x.val
  have hn : f '' D ≠ univ := by
    intro e
    let : Uncountable ℂ := Complex.ofReal_injective.uncountable
    exact Set.not_countable_univ (α := ℂ) (e ▸ h.image f)
  obtain ⟨c,hc⟩ := Set.nonempty_compl.mpr hn
  refine ⟨c,?_⟩
  intro x hx hst
  rw [s.nz_iff x.property (hi x),t.nz_iff x.property (hi x)] at hst
  apply ((s.mix t c).nz_iff x.property (hi x)).mpr
  change s.val (i x) x.val + c * t.val (i x) x.val ≠ 0
  by_cases hz : t.val (i x) x.val = 0
  · simpa [hz] using hst
  · intro e
    apply hc
    refine ⟨x,hx,?_⟩
    exact (div_eq_iff hz).mpr (neg_eq_iff_add_eq_zero.mpr e)

theorem generated_avoid (h : Generated L) {D : Set Y} (hD : D.Countable) :
    ∃ s : Section L, ∀ x ∈ D, s.NZ x.val := by
  obtain ⟨m,t,gen⟩ := h
  have go (S : Finset (Fin m)) : ∃ s : Section L, ∀ x ∈ D,
      (∃ j ∈ S, (t j).NZ x.val) → s.NZ x.val := by
    induction S using Finset.induction_on with
    | empty => exact ⟨Section.vanish L,by simp⟩
    | @insert j S _ ih =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨c,hc⟩ := s.mix_avoid (t j) hD
      refine ⟨s.mix (t j) c,?_⟩
      rintro x hx ⟨k,hk,hz⟩
      apply hc x hx
      rcases Finset.mem_insert.mp hk with rfl | h
      · exact Or.inr hz
      · exact Or.inl (hs x hx ⟨k,h,hz⟩)
  obtain ⟨s,hs⟩ := go Finset.univ
  refine ⟨s,fun x hx => hs x hx ?_⟩
  obtain ⟨i,hi⟩ := gen x.val x.property
  exact ⟨i,Finset.mem_univ _,hi⟩

theorem generated_dense (_hs : SmoothProj n d Y) (h : Generated L) :
    ∃ s : Section L, Dense {x : Y | s.NZ x.val} := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense Y
  obtain ⟨s,hs⟩ := generated_avoid h hD
  exact ⟨s,hd.mono (fun x hx => hs x hx)⟩

end OMA.HodgeKodaira
