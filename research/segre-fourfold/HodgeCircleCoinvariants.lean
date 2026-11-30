import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic

namespace OMA.CircleCoinvariants
noncomputable section

variable {E B : Type*}

/-- The difference of the generator of the deck group and the identity. -/
def shiftDifference (t : E → E) : (E →₀ ℚ) →ₗ[ℚ] E →₀ ℚ :=
  Finsupp.lmapDomain ℚ ℚ t - LinearMap.id

theorem shiftDifference_injective (e : E ≃ ℤ × B) (t : E → E)
    (ht : ∀ x, e (t x) = ((e x).1 + 1,(e x).2)) : Function.Injective (shiftDifference t) := by
  classical
  have inj : Function.Injective t := by
    intro x y h
    have he := congrArg e h
    rw [ht,ht] at he
    have h₁ := congrArg (fun z : ℤ × B => z.1) he
    have h₂ := congrArg (fun z : ℤ × B => z.2) he
    apply e.injective
    exact Prod.ext (add_right_cancel h₁) h₂
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro c hc
  change c = 0
  by_contra hn
  obtain ⟨x,hx,hm⟩ := c.support.exists_max_image (fun y => (e y).1)
    (Finsupp.support_nonempty_iff.mpr hn)
  have hfix : Finsupp.mapDomain t c = c := sub_eq_zero.mp hc
  have htx : t x ∈ c.support := Finsupp.mem_support_iff.mpr (by
    rw [← hfix, Finsupp.mapDomain_apply inj]
    exact Finsupp.mem_support_iff.mp hx)
  have hi := hm (t x) htx
  change (e (t x)).1 ≤ (e x).1 at hi
  rw [ht] at hi
  dsimp at hi
  omega

private theorem quotient_shift (t : E → E) (x : E) (q : ℚ) :
    (LinearMap.range (shiftDifference t)).mkQ (Finsupp.single (t x) q) =
      (LinearMap.range (shiftDifference t)).mkQ (Finsupp.single x q) := by
  apply (Submodule.Quotient.eq _).mpr
  exact ⟨Finsupp.single x q, by simp [shiftDifference,Finsupp.lmapDomain_apply]⟩

private theorem quotient_orbit (e : E ≃ ℤ × B) (t : E → E)
    (ht : ∀ x, e (t x) = ((e x).1 + 1,(e x).2)) (b : B) (q : ℚ) (i : ℤ) :
    (LinearMap.range (shiftDifference t)).mkQ (Finsupp.single (e.symm (i,b)) q) =
      (LinearMap.range (shiftDifference t)).mkQ (Finsupp.single (e.symm (0,b)) q) := by
  have step (j : ℤ) : t (e.symm (j,b)) = e.symm (j+1,b) := by
    apply e.injective
    simp only [ht, Equiv.apply_symm_apply]
  induction i using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [← step]
    exact (quotient_shift t _ q).trans ih
  | pred n ih =>
    have h := quotient_shift t (e.symm (-(n:ℤ)-1,b)) q
    rw [step, sub_add_cancel] at h
    exact h.symm.trans ih

/-- On finite rational chains over a free integer orbit in each fibre, the
range of the deck difference is exactly the kernel of summing over fibres. -/
theorem range_shiftDifference (e : E ≃ ℤ × B) (t : E → E) (p : E → B)
    (ht : ∀ x, e (t x) = ((e x).1 + 1,(e x).2)) (hp : ∀ x, p x = (e x).2) :
    LinearMap.range (shiftDifference t) = LinearMap.ker (Finsupp.lmapDomain ℚ ℚ p) := by
  let proj := Finsupp.lmapDomain ℚ ℚ p
  let lift := Finsupp.lmapDomain ℚ ℚ (fun b => e.symm (0,b))
  let cls := (LinearMap.range (shiftDifference t)).mkQ
  have hpt : p ∘ t = p := by funext x; simp [hp,ht]
  apply le_antisymm
  · rintro _ ⟨c,rfl⟩
    change proj ((Finsupp.lmapDomain ℚ ℚ t) c - c) = 0
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun ((Finsupp.lmapDomain_comp ℚ ℚ t p).symm.trans
      (congrArg (Finsupp.lmapDomain ℚ ℚ) hpt)) c
  · intro c hc
    have reduce (v : E →₀ ℚ) : cls v = cls (lift (proj v)) := by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha,hb]
      | single x q =>
        change cls (Finsupp.single x q) =
          cls (Finsupp.mapDomain _ (Finsupp.mapDomain p (Finsupp.single x q)))
        rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, hp]
        simpa [cls] using quotient_orbit e t ht (e x).2 q (e x).1
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change cls c = 0
    rw [reduce c, show proj c = 0 from hc, map_zero, map_zero]

theorem projection_surjective (e : E ≃ ℤ × B) (p : E → B) (hp : ∀ x, p x = (e x).2) :
    Function.Surjective (Finsupp.lmapDomain ℚ ℚ p) := by
  intro c
  refine ⟨Finsupp.lmapDomain ℚ ℚ (fun b => e.symm (0,b)) c, ?_⟩
  have he : p ∘ (fun b => e.symm (0,b)) = id := by funext b; simp [hp]
  have h := congrArg (Finsupp.lmapDomain ℚ ℚ) he
  rw [Finsupp.lmapDomain_comp, Finsupp.lmapDomain_id] at h
  exact LinearMap.congr_fun h c

end
end OMA.CircleCoinvariants
