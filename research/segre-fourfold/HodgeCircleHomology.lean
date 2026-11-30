import HodgeCircleLifts
import HodgeCircleCoinvariants

namespace OMA.CircleCover
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.CellularDisks OMA.CircleCoinvariants
noncomputable section

private def proj (k : ℕ) : Chain k ℝ →ₗ[ℚ] Chain k Circle := Finsupp.lmapDomain ℚ ℚ project
private def deck (k : ℕ) : Chain k ℝ →ₗ[ℚ] Chain k ℝ := shiftDifference (shift 1)

private theorem natural {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : ∀ {d : ℕ}, Simplex d A → Simplex d B)
    (hf : ∀ {d : ℕ} (s : Simplex (d+1) A) (i : Fin (d+2)), simplexFace (f s) i = f (simplexFace s i))
    {k : ℕ} (a : Chain (k+1) A) :
    boundary k (Finsupp.lmapDomain ℚ ℚ f a) = Finsupp.lmapDomain ℚ ℚ f (boundary k a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s r =>
    rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,boundary_single,boundary_single,map_sum]
    simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,hf]

private theorem proj_boundary {k : ℕ} (c : Chain (k+1) ℝ) :
    boundary k (proj _ c) = proj _ (boundary k c) :=
  natural project (fun _ _ => rfl) c

private theorem deck_boundary {k : ℕ} (c : Chain (k+1) ℝ) :
    boundary k (deck _ c) = deck _ (boundary k c) := by
  change boundary k (Finsupp.lmapDomain ℚ ℚ (shift 1) c - c) = _ - _
  rw [map_sub,natural (shift 1) (fun _ _ => rfl)]
  rfl

private theorem exact_deck (k : ℕ) : LinearMap.range (deck k) = LinearMap.ker (proj k) :=
  range_shiftDifference (equiv k) (shift 1) project equiv_shift (fun s => (equiv_project s).symm)

private theorem proj_deck {k : ℕ} (c : Chain k ℝ) : proj k (deck k c) = 0 :=
  (exact_deck k).le (LinearMap.mem_range_self _ c)

/-- The exponential cover gives an explicit filling in every degree at least
two by applying contractibility of the real line twice. -/
theorem circle_fills (n : ℕ) (c : Chain (n+2) Circle) (hc : boundary (n+1) c = 0) :
    ∃ b : Chain (n+3) Circle, boundary (n+2) b = c := by
  obtain ⟨u,hu⟩ := projection_surjective (equiv _) project (fun s => (equiv_project s).symm) c
  change proj _ u = c at hu
  have hker : boundary (n+1) u ∈ LinearMap.ker (proj _) := by
    change proj _ (boundary _ u) = 0
    rw [← proj_boundary,hu,hc]
  obtain ⟨a,ha⟩ := (exact_deck _).ge hker
  have hzero : boundary n a = 0 := by
    apply shiftDifference_injective (equiv _) (shift 1) equiv_shift
    change deck _ (boundary _ a) = deck _ 0
    rw [← deck_boundary,ha,boundary_boundary,map_zero]
  obtain ⟨b,hb⟩ := contractible_fills n a hzero
  have hz : boundary (n+1) (u - deck _ b) = 0 := by
    rw [map_sub,deck_boundary,hb,ha,sub_self]
  obtain ⟨z,ez⟩ := contractible_fills (n+1) _ hz
  exact ⟨proj _ z,by rw [proj_boundary,ez,map_sub,proj_deck,sub_zero,hu]⟩

theorem supported_circle_fills {T : Type} [TopologicalSpace T] {A : Set T} (e : A ≃ₜ Circle)
    (n : ℕ) (c : Chain (n+2) T) (hs : ChainIn A c) (hc : boundary (n+1) c = 0) :
    ∃ b : Chain (n+3) T, ChainIn A b ∧ boundary (n+2) b = c := by
  classical
  let Y := (Set.univ : Set Circle)
  let h : A ≃ₜ Y := e.trans (Homeomorph.Set.univ Circle).symm
  let f : C(A,Y) := h
  let g : C(Y,A) := h.symm
  have hcycle : boundary (n+1) (moveChain f _ c) = 0 := by
    rw [← moveChain_boundary f c hs,hc,map_zero]
  obtain ⟨b,hb⟩ := circle_fills n _ hcycle
  have hY : ChainIn Y b := fun _ _ _ => Set.mem_univ _
  refine ⟨moveChain g _ b,chainIn_moveChain g b hY,?_⟩
  rw [← moveChain_boundary g b hY,hb,moveChain_comp g f c hs]
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  rw [← he,map_sum]
  apply Finset.sum_congr rfl
  intro s hm
  have hX := hs s (Finsupp.mem_support_iff.mp hm)
  rw [moveChain_single_on _ s hX]
  apply congrArg (fun u => Finsupp.single u _)
  exact ContinuousMap.ext (fun t => congrArg Subtype.val (h.symm_apply_apply ⟨s t,hX t⟩))

theorem circle_H3_subsingleton {T : Type} [TopologicalSpace T] {A : Set T} (e : A ≃ₜ Circle) :
    Subsingleton (H₃ A) := by
  have zero (x : H₃ A) : x = 0 := by
    obtain ⟨c,rfl⟩ := (LinearMap.range (boundaryThree A)).mkQ_surjective x
    obtain ⟨b,hb,he⟩ := supported_circle_fills e 1 c.val c.property.1 c.property.2
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨b,hb⟩,Subtype.ext he⟩
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

end
end OMA.CircleCover
