import HPLTransverse
import HMNormalInverse

/-! Completing a submersive holomorphic scalar function to an invertible
map by omitting a coordinate with nonzero partial derivative. -/

noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeKodaira
open Set Filter
open scoped Topology
variable {e : ℕ}

namespace LocalParameter

theorem complement (A : HChartSpace (e+1) →L[ℂ] ℂ) (ha : A ≠ 0) :
    ∃ B : HChartSpace (e+1) →L[ℂ] HChartSpace e, Function.Injective (A.prod B) := by
  obtain ⟨i,hi⟩ : ∃ i : Fin (e+1), A (Pi.single i 1) ≠ 0 := by
    by_contra! h
    apply ha
    ext x
    have he : ∑ j, x j • (Pi.single j 1 : HChartSpace (e+1)) = x := by
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← he,map_sum]
    simp [h]
  let B : HChartSpace (e+1) →L[ℂ] HChartSpace e :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i.succAbove j)
  refine ⟨B,(injective_iff_map_eq_zero (A.prod B)).mpr ?_⟩
  intro v h
  have hz : A v = 0 := congrArg Prod.fst h
  have hv (j : Fin e) : v (i.succAbove j) = 0 := congrFun (congrArg Prod.snd h) j
  have he : v = v i • (Pi.single i 1 : HChartSpace (e+1)) := by
    funext j
    induction j using i.succAboveCases with
    | x => simp
    | p j => simp [hv,Fin.succAbove_ne]
  rw [he,map_smul,smul_eq_mul] at hz
  rw [he,(mul_eq_zero.mp hz).resolve_right hi,zero_smul]

theorem complete {U : Set (HChartSpace (e+1))} {u : HChartSpace (e+1)}
    {f : HChartSpace (e+1) → ℂ} (ho : IsOpen U) (hu : u ∈ U)
    (hd : DifferentiableOn ℂ f U) (hz : f u = 0) (hne : fderiv ℂ f u ≠ 0) :
    ∃ F : HChartSpace (e+1) → ℂ × HChartSpace e,
      DifferentiableOn ℂ F U ∧ F u = 0 ∧ Function.Injective (fderiv ℂ F u) ∧
      ∀ t, (F t).1 = f t := by
  obtain ⟨B,hB⟩ := complement _ hne
  let F := fun t => (f t, B t - B u)
  refine ⟨F,hd.prodMk (B.differentiable.differentiableOn.sub_const _),
    Prod.ext hz (sub_self _),?_,fun t => rfl⟩
  have h := (hd.differentiableAt (ho.mem_nhds hu)).hasFDerivAt
  have hF : HasFDerivAt F ((fderiv ℂ f u).prod B) u :=
    h.prodMk (B.hasFDerivAt.sub_const (B u))
  rwa [hF.fderiv]

def split (e : ℕ) : (ℂ × HChartSpace e) ≃L[ℂ] HChartSpace (e+1) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [HChartSpace,Module.finrank_prod,Nat.add_comm])

theorem inverse {U : Set (HChartSpace (e+1))} {u : HChartSpace (e+1)}
    {F : HChartSpace (e+1) → ℂ × HChartSpace e}
    (ho : IsOpen U) (hu : u ∈ U) (hd : DifferentiableOn ℂ F U)
    (hz : F u = 0) (hi : Function.Injective (fderiv ℂ F u)) :
    ∃ (V : Set (ℂ × HChartSpace e)) (q : ℂ × HChartSpace e → HChartSpace (e+1)),
      IsOpen V ∧ 0 ∈ V ∧ q 0 = u ∧ MapsTo q V U ∧ DifferentiableOn ℂ q V ∧
      ∀ y ∈ V, F (q y) = y := by
  let A := split e
  have hd' : DifferentiableOn ℂ (A ∘ F) U := A.differentiable.comp_differentiableOn hd
  have hi' : Function.Injective (fderiv ℂ (A ∘ F) u) := by
    rw [(A.hasFDerivAt.comp u (hd.differentiableAt (ho.mem_nhds hu)).hasFDerivAt).fderiv]
    exact A.injective.comp hi
  obtain ⟨W,r,hw,hw₀,hr₀,hr,dr,he⟩ :=
    OMA.HodgeGreen.Normal.inverse_chart ho hu hd' hi'
  change A (F u) ∈ W at hw₀
  change r (A (F u)) = u at hr₀
  rw [hz] at hw₀ hr₀
  refine ⟨A ⁻¹' W,r ∘ A,hw.preimage A.continuous,hw₀,hr₀,
    fun _ hy => hr hy,dr.comp A.differentiable.differentiableOn (fun _ hy => hy),
    fun y hy => A.injective (he (A y) hy)⟩

theorem derivative {U : Set (HChartSpace (e+1))} {V : Set (ℂ × HChartSpace e)}
    {F : HChartSpace (e+1) → ℂ × HChartSpace e}
    {q : ℂ × HChartSpace e → HChartSpace (e+1)} (ho : IsOpen U)
    (hv : IsOpen V) (hd : DifferentiableOn ℂ F U) (hq : MapsTo q V U)
    (dq : DifferentiableOn ℂ q V) (he : ∀ y ∈ V, F (q y) = y)
    (y : ℂ × HChartSpace e) (hy : y ∈ V) :
    Function.Injective (fderiv ℂ q y) := by
  have eq : F ∘ q =ᶠ[𝓝 y] id := by
    filter_upwards [hv.mem_nhds hy] with t ht using he t ht
  have d := (hd.differentiableAt (ho.mem_nhds (hq hy))).hasFDerivAt.comp y
    (dq.differentiableAt (hv.mem_nhds hy)).hasFDerivAt
  have h := d.unique ((hasFDerivAt_id y).congr_of_eventuallyEq eq)
  exact Function.LeftInverse.injective (g := fderiv ℂ F (q y)) (fun v => DFunLike.congr_fun h v)

end LocalParameter
end OMA.HodgeLelong
