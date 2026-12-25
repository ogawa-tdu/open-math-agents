import HSPCoverCost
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

include hc ha cover hs C in
theorem compare_cost :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {B : HolLine Y d} (F : Frames L B) (M : HermMetric B) (s : SmoothSec B),
      ‖dbL2 P F M s‖^2 ≤ A * ∑ i, areaCost i S F M s := by
  choose a nn bd using fun j k i => moved_cost P C i j S hc ha hs k
  refine ⟨∑ j, ∑ k, ∑ i, a j k i, Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => nn j k i,?_⟩
  intro B F M s
  rw [db_sq,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  rw [Finset.sum_mul]
  have hn (y) (hy : y ∈ j.val.K) : 0 ≤ weightedCost P j F M s k y :=
    mul_nonneg (P.nn _ _) (cost_nn j F M s k hy)
  have hz (y) (_ : y ∈ j.val.K) (e : P.ρ j (j.val.point y) = 0) :
      weightedCost P j F M s k y = 0 := by rw [weightedCost,e,zero_mul]
  refine (weighted_union P C j S hc ha cover _ (weighted_int P j F M s k) hn hz).trans ?_
  apply Finset.sum_le_sum
  intro i _
  exact (bd j k i F M s).trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun i => areaCost i S F M s) (fun i _ => area_nn P i S hc ha F M s)
    (Finset.mem_univ i)) (nn j k i))

include hc ha in
theorem area_capture (c : Coefficients P i) {A : ℝ}
    (hA : ∀ x ∈ S i, A ≤ (c.χ x)^2)
    (F : Frames L B) (M : HermMetric B) (s : SmoothSec B) :
    A * areaCost i S F M s ≤ ∑ j, c.capture ((dbL2 P F M s).val i j) := by
  rw [areaCost,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let w := (dbL2 P F M s).val i j
  have hk : S i ⊆ i.val.K := fun _ hx => interior_subset (ha i hx).1
  have e : (fun x => w x) =ᵐ[volume.restrict (S i)]
      fun x => factor P F M i x * s.secDb (F.idx i.val) i.val.g x j := by
    apply ae_restrict_of_ae_restrict_of_subset hk
    exact pack_ae i.val (fun x => factor P F M i x * s.secDb (F.idx i.val) i.val.g x j)
      ((factor_cont P F M i).mul ((F.db_cont s i.val j).mono i.val.sub))
  have it := c.capture_int w
  have nn : ∀ x, 0 ≤ (c.χ x)^2 / P.ρ i (i.val.point x) * ‖w x‖^2 :=
    fun x => mul_nonneg (div_nonneg (sq_nonneg _) (P.nn _ _)) (sq_nonneg _)
  refine le_trans ?_ (setIntegral_le_integral (s := S i) it (Eventually.of_forall nn))
  rw [← integral_const_mul]
  refine integral_mono_ae (((cost_integrable i.val M _ (F.mem i.val) s j).mono_set hk).const_mul _)
    it.integrableOn ?_
  filter_upwards [e,ae_restrict_mem (hc i).measurableSet] with x he hx
  rw [he,factor_sq P F M i (hk hx),← mul_assoc,div_mul_cancel₀ _ (ha i hx).2.ne']
  apply (mul_le_mul_of_nonneg_right (hA x hx) (cost_nn i F M s j (hk hx))).trans_eq
  rw [cost,Complex.normSq_eq_norm_sq]
  rfl

include hc ha cover hs C in
theorem capture_threshold :
    ∃ D : ℝ, 0 < D ∧ ∀ (c : ∀ i : ↥p, Coefficients P i),
      (∀ i, ∀ x ∈ S i, D ≤ (c i).χ x) →
      ∀ {B : HolLine Y d} (F : Frames L B) (M : HermMetric B) (s : SmoothSec B),
      8 * ‖dbL2 P F M s‖^2 ≤ ∑ i, ∑ j, (c i).capture ((dbL2 P F M s).val i j) := by
  obtain ⟨A,hA,hb⟩ := compare_cost P C S hc ha cover hs
  refine ⟨8 * A + 1, by positivity,?_⟩
  intro c h B F M s
  refine (mul_le_mul_of_nonneg_left (hb F M s) (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [← mul_assoc,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => area_capture P i S hc ha (c i) ?_ F M s
  intro x hx
  nlinarith [h i x hx, sq_nonneg ((c i).χ x - 1)]

end OMA.HodgeKodaira.Pairing
