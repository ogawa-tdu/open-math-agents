import Mathlib

namespace OMA.HodgeStein
local notation "B" => Fin 3 → ℂ

def ExtendsBounded (U G : Set (B)) : Prop :=
  ∀ f : (B) → ℂ, (∀ b ∈ U ∩ G, AnalyticAt ℂ f b) →
    (∃ M : ℝ, ∀ b ∈ U ∩ G, ‖f b‖ ≤ M) →
    ∃ g : (B) → ℂ, (∀ b ∈ U, AnalyticAt ℂ g b) ∧ Set.EqOn g f (U ∩ G)

end OMA.HodgeStein
