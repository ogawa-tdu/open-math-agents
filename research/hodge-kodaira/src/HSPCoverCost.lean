import HSPCoverRow
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}
variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)
open LocalEnergy
variable (S : ↥p → Set (HChartSpace d))

variable (hc : ∀ i, IsCompact (S i)) (ha : ∀ i, S i ⊆ Active P i)
    (cover : ∀ x ∈ Y, ∃ i, x ∈ i.val.point '' S i)
    (hs : SmoothProj n d Y)
    (F : Frames L B) (M : HermMetric B) (s : SmoothSec B)

def areaCost :=
  ∑ l : Fin d, ∫ x in S i, cost i.val M (F.idx i.val) s l x

include hc ha in
theorem area_nn : 0 ≤ areaCost i S F M s :=
  Finset.sum_nonneg fun l _ => setIntegral_nonneg (hc i).measurableSet
    (fun _ hx => cost_nn i F M s l (interior_subset (ha i hx).1))

include hc ha hs in
theorem moved_cost (k : Fin d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {B : HolLine Y d} (F : Frames L B) (M : HermMetric B) (s : SmoothSec B),
      (∫ y in moved P C i j S, weightedCost P j F M s k y) ≤ A * areaCost i S F M s := by
  obtain ⟨A,hA,hb⟩ := row_bdd P C i j S hc ha k
  refine ⟨A,hA,?_⟩
  intro B F M s
  let U := region P i j S
  let T := coord C i j
  let g := weightedCost P j F M s k
  let f := fun x => ∑ l, cost i.val M (F.idx i.val) s l x
  have hk : S i ⊆ i.val.K := fun _ hx => interior_subset (ha i hx).1
  have fi (l : Fin d) : IntegrableOn (cost i.val M (F.idx i.val) s l) (S i) :=
    (cost_integrable i.val M _ (F.mem i.val) s l).mono_set hk
  have fint : IntegrableOn f (S i) := integrable_finsetSum _ (fun l _ => fi l)
  have fn (x) (hx : x ∈ S i) : 0 ≤ f x :=
    Finset.sum_nonneg fun l _ => cost_nn i F M s l (hk hx)
  have hu : MeasurableSet U := (region_compact P i j S hc ha).measurableSet
  have sub : U ⊆ S i := inter_subset_left
  have open_sub : U ⊆ domain i j := region_domain P i j S ha
  have diff : ∀ x ∈ U, HasFDerivWithinAt T (fderiv ℝ T x) U x :=
    fun _ hx => (coord_differentiable C i j (open_sub hx)).hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn T U := (transport_inj C i j).mono open_sub
  have it := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hu diff hi g).mp
    ((weighted_int P j F M s k).mono_set (moved_sub P C i j S ha))
  change (∫ y in T '' U, g y) ≤ _
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hu diff hi g]
  calc
    _ ≤ ∫ x in U, A * f x := by
      apply setIntegral_mono_on it ((fint.mono_set sub).const_mul _) hu
      intro x hx
      exact (cost_shift P C i j F M s hs k x (ha i (sub hx)) (open_sub hx)).trans
        (mul_le_mul_of_nonneg_right (hb x hx) (fn x (sub hx)))
    _ = A * ∫ x in U, f x := integral_const_mul _ _
    _ ≤ A * ∫ x in S i, f x := by
      have e : 0 ≤ᵐ[volume.restrict (S i)] f :=
        ae_restrict_of_forall_mem (hc i).measurableSet fn
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set fint e (Eventually.of_forall sub)) hA
    _ = _ := by rw [show (∫ x in S i, f x) = areaCost i S F M s from
      integral_finsetSum _ (fun l _ => fi l)]

end OMA.HodgeKodaira.Pairing
