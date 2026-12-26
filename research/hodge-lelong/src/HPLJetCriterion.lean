import HPLBase

/-! First jets via the dual of evaluation on a scalar and a tangent vector. -/

noncomputable section
namespace OMA.HodgeKodaira
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgePD OMA.HodgeCut OMA.HodgeFourCycles OMA.HodgeBlocks
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)}


variable {ι : Type} [Fintype ι]

def JetSpanning (b : ι → ℂ) (A : ι → HChartSpace d →L[ℂ] ℂ) : Prop :=
  ∀ (z : ℂ) (D : HChartSpace d →L[ℂ] ℂ), ∃ a : ι → ℂ,
    (∑ j, a j * b j) = z ∧ (∑ j, a j • A j) = D

theorem jet_criterion {b : ι → ℂ} {A : ι → HChartSpace d →L[ℂ] ℂ}
    (h : ∀ (t : ℂ) (v : HChartSpace d), (∀ j, t * b j + A j v = 0) → t = 0 ∧ v = 0) :
    JetSpanning b A := by
  classical
  let F : (ℂ × HChartSpace d) →ₗ[ℂ] (ι → ℂ) := {
    toFun p j := p.1 * b j + A j p.2
    map_add' p q := by
      funext j
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add]
      ring
    map_smul' c p := by
      funext j
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,RingHom.id_apply,smul_eq_mul]
      ring }
  have hinj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    rintro ⟨t,v⟩ ht
    obtain ⟨rfl,rfl⟩ := h t v fun j => congrFun ht j
    rfl
  obtain ⟨G,hG⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  intro z D
  let L : (ι → ℂ) →ₗ[ℂ] ℂ := {
    toFun w := (G w).1 * z + D (G w).2
    map_add' p q := by simp only [map_add,Prod.fst_add,Prod.snd_add]; ring
    map_smul' c p := by
      simp only [map_smul,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_eq_mul]
      ring }
  let a := fun j : ι => L (Pi.single j 1)
  have repr (w : ι → ℂ) : (∑ j, a j * w j) = L w := by
    have eq : ∑ j, w j • (Pi.single j 1 : ι → ℂ) = w := by
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      _ = L (∑ j, w j • (Pi.single j 1 : ι → ℂ)) := by
        simp only [map_sum,map_smul,smul_eq_mul,a]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = L w := congrArg L eq
  have act (t : ℂ) (v : HChartSpace d) : L (F (t,v)) = t * z + D v := by
    change (G (F (t,v))).1 * z + D (G (F (t,v))).2 = _
    rw [show G (F (t,v)) = (t,v) from LinearMap.congr_fun hG _]
  refine ⟨a,?_,?_⟩
  · have e : F (1,0) = b := by
      funext j
      change 1 * b j + A j 0 = _
      rw [one_mul,map_zero,add_zero]
    rw [repr,← e,act,one_mul,map_zero,add_zero]
  · apply ContinuousLinearMap.ext
    intro v
    have e : F (0,v) = fun j => A j v := by
      funext j
      change 0 * b j + A j v = _
      rw [zero_mul,zero_add]
    simp only [sum_apply,smul_apply,smul_eq_mul]
    exact (repr _).trans ((congrArg L e.symm).trans ((act 0 v).trans (by simp)))

end OMA.HodgeKodaira
