import HodgeFermatInfinityProjection

/-! The quotient topology and the fibres of the cyclic projection. A choice
of nonzero homogeneous representative of the base point identifies its
fibre with the three cube roots, counted without multiplicity. -/

namespace OMA.FermatFourfold.Pham.Infinity

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.ProjectorCells OMA.HolomorphicSurface
open Topology
noncomputable section

private def link : Set (Fin 6 → ℂ) :=
  Metric.sphere 0 1 ∩ {u | ∑ i, u i ^ 3 = 0}

private theorem link_compact : IsCompact link :=
  (isCompact_sphere _ _).inter_right (isClosed_eq
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 3) continuous_const)

theorem cubic_compact : IsCompact cubic := by
  have hne (u : Fin 6 → ℂ) (hu : u ∈ link) : u ≠ 0 := by
    have h : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu.1
    intro hz
    simp [hz] at h
  have hc : ContinuousOn (projPt (n := 5)) link :=
    fun u hu => (differentiableAt_projPt (hne u hu)).continuousAt.continuousWithinAt
  have he : projPt '' link = cubic := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u,hne u hu,rfl,hu.2⟩
    · rintro ⟨u,hu,rfl,hF⟩
      let c : ℂ := ((‖u‖ : ℂ))⁻¹
      have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      have hc0 : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hn)
      refine ⟨c • u, ⟨mem_sphere_zero_iff_norm.mpr ?_,?_⟩,projector_scale _ hc0 _⟩
      · rw [norm_smul]
        simp [c,Complex.norm_real,hn]
      · change ∑ i, (c • u) i ^ 3 = 0
        simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,hF,mul_zero]
  exact he ▸ link_compact.image_of_continuousOn hc

theorem projection_isQuotientMap : IsQuotientMap projection := by
  let _ : CompactSpace cubic := isCompact_iff_compactSpace.mp cubic_compact
  exact IsQuotientMap.of_surjective_continuous projection_surjective projection.continuous

abbrev basePoint (v : Fin 5 → ℂ) (hv : v ≠ 0) : points 4 := ⟨projPt v,v,hv,rfl⟩
def radicand (v : Fin 5 → ℂ) : ℂ := -∑ i, v i ^ 3

private theorem snoc_ne {v : Fin 5 → ℂ} (hv : v ≠ 0) (a : ℂ) : (Fin.snoc v a : Fin 6 → ℂ) ≠ 0 := by
  intro h
  apply hv
  funext i
  simpa only [Fin.snoc_castSucc,Pi.zero_apply] using congrFun h i.castSucc

def rootLift (v : Fin 5 → ℂ) (hv : v ≠ 0) (a : {a : ℂ // a^3 = radicand v}) :
    {x : cubic // projection x = basePoint v hv} := by
  have hn := snoc_ne hv a.val
  have hF : ∑ i, (Fin.snoc v a.val : Fin 6 → ℂ) i ^ 3 = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,a.property,radicand,add_neg_cancel]
  let x : cubic := ⟨projPt (Fin.snoc v a.val),_,hn,rfl,hF⟩
  refine ⟨x,Subtype.ext ((projection_rep x _ hn rfl).trans (congrArg projPt ?_))⟩
  funext i
  simp only [firstFive,Fin.snoc_castSucc]

theorem rootLift_bijective (v : Fin 5 → ℂ) (hv : v ≠ 0) : Function.Bijective (rootLift v hv) := by
  constructor
  · intro a b he
    have hu : projPt (Fin.snoc v a.val) = projPt (Fin.snoc v b.val) :=
      congrArg (fun x : {x : cubic // projection x = basePoint v hv} => x.val.val) he
    obtain ⟨c,hc⟩ := scalar_multiple_of_projPt_eq (snoc_ne hv b.val) hu
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by by_contra! h; exact hv (funext h)
    have h : v i = c * v i := by
      simpa only [Fin.snoc_castSucc,Pi.smul_apply,smul_eq_mul] using congrFun hc i.castSucc
    have hc1 : c = 1 := mul_right_cancel₀ hi (h.symm.trans (one_mul _).symm)
    apply Subtype.ext
    simpa only [hc1,one_smul,Fin.snoc_last] using congrFun hc (Fin.last 5)
  · rintro ⟨x,hx⟩
    obtain ⟨u,hu,he,hF⟩ := x.property
    have h : projPt (firstFive u) = projPt v :=
      (projection_rep x u hu he).symm.trans (congrArg Subtype.val hx)
    obtain ⟨c,hc⟩ := scalar_multiple_of_projPt_eq hv h
    have hc0 : c ≠ 0 := fun hz => firstFive_ne u hu (he.symm ▸ x.property) (by simpa [hz] using hc)
    let a := u (Fin.last 5) / c
    have hs : c • Fin.snoc v a = u := by
      funext i
      induction i using Fin.lastCases with
      | last => simp only [Pi.smul_apply,smul_eq_mul,Fin.snoc_last,a]; field_simp
      | cast i => simpa only [Pi.smul_apply,Fin.snoc_castSucc,firstFive] using (congrFun hc i).symm
    have hsum : ∑ i, (Fin.snoc v a : Fin 6 → ℂ) i ^ 3 = 0 := by
      rw [← hs] at hF
      simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum] at hF
      exact (mul_eq_zero.mp hF).resolve_left (pow_ne_zero _ hc0)
    have ha : a ^ 3 = radicand v := by
      rw [Fin.sum_univ_castSucc] at hsum
      simp only [Fin.snoc_castSucc,Fin.snoc_last] at hsum
      unfold radicand
      linear_combination hsum
    refine ⟨⟨a,ha⟩,Subtype.ext (Subtype.ext ?_)⟩
    change projPt (Fin.snoc v a) = x.val
    exact (projector_scale _ hc0 _).symm.trans ((congrArg projPt hs).trans he)

def projectionFibreEquiv (v : Fin 5 → ℂ) (hv : v ≠ 0) :
    {a : ℂ // a^3 = radicand v} ≃ {x : cubic // projection x = basePoint v hv} :=
  Equiv.ofBijective _ (rootLift_bijective v hv)

theorem branch_fibre (v : Fin 5 → ℂ) (hv : v ≠ 0) (h : radicand v = 0) :
    Subsingleton {x : cubic // projection x = basePoint v hv} := by
  have : Subsingleton {a : ℂ // a ^ 3 = radicand v} := ⟨fun a b => Subtype.ext
    (((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (a.property.trans h)).trans
      ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (b.property.trans h)).symm)⟩
  exact (projectionFibreEquiv v hv).symm.injective.subsingleton

/-- Over the complement of the Fermat cubic threefold the three lifts
are obtained by multiplying any chosen last coordinate by powers of ζ. -/
def regularFibreEquiv (v : Fin 5 → ℂ) (hv : v ≠ 0) (h : radicand v ≠ 0) :
    Fin 3 ≃ {x : cubic // projection x = basePoint v hv} := by
  let a := (IsAlgClosed.exists_pow_nat_eq (radicand v) (by decide : 0 < 3)).choose
  have ha : a ^ 3 = radicand v := (IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 3)).choose_spec
  have ha0 : a ≠ 0 := fun hz => h (by simpa [hz] using ha.symm)
  let f (k : Fin 3) : {a : ℂ // a^3 = radicand v} := ⟨cubicRoot ^ k.val * a,by
    rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul,primitive_cubicRoot.pow_eq_one,one_pow,one_mul,ha]⟩
  refine (Equiv.ofBijective f ⟨?_,?_⟩).trans (projectionFibreEquiv v hv)
  · intro i j he
    exact Fin.ext (primitive_cubicRoot.pow_inj i.isLt j.isLt
      (mul_right_cancel₀ ha0 (congrArg Subtype.val he)))
  · intro b
    have he : (b.val/a)^3 = 1 := by rw [div_pow,b.property,ha,div_self h]
    obtain ⟨k,hk,he⟩ := primitive_cubicRoot.eq_pow_of_pow_eq_one he
    exact ⟨⟨k,hk⟩,Subtype.ext ((eq_div_iff ha0).mp he)⟩

end
end OMA.FermatFourfold.Pham.Infinity
