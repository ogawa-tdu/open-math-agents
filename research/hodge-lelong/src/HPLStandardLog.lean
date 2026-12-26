import HPLStandardLocal

/-! A single integer on each triple intersection, without any
connectedness hypothesis on the overlap. -/

noncomputable section
namespace OMA.HodgeKodaira
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgePD OMA.HodgeCut OMA.HodgeFourCycles OMA.HodgeBlocks
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)}
namespace StandardLog

theorem unique_small {a b : ℤ} (h : ‖(a : ℂ) - (b : ℂ)‖ < 1) : a = b := by
  have hu := (Complex.abs_re_le_norm ((a : ℂ) - (b : ℂ))).trans_lt h
  simp only [Complex.sub_re,Complex.intCast_re] at hu
  have hl : (-1 : ℤ) < a - b := by exact_mod_cast (abs_lt.mp hu).1
  have hr : a - b < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hu).2
  omega

theorem delta_constant {T : Type} (D : Set T) (a b c : T → ℂ)
    (he : ∀ x ∈ D, expZ (c x) * expZ (a x) = expZ (b x))
    (ha : ∀ x ∈ D, ∀ y ∈ D, dist (a x) (a y) < 1/4)
    (hb : ∀ x ∈ D, ∀ y ∈ D, dist (b x) (b y) < 1/4)
    (hc : ∀ x ∈ D, ∀ y ∈ D, dist (c x) (c y) < 1/4) :
    ∃ m : ℤ, ∀ x ∈ D, a x - b x + c x = (↑(-m) : ℂ) := by
  have hi : ∀ x ∈ D, ∃ m : ℤ, a x - b x + c x = (m : ℂ) := by
    intro x hx
    obtain ⟨m,hm⟩ := (expZ_eq_iff (c x + a x) (b x)).mp (by rw [expZ_add,he x hx])
    exact ⟨m,by rw [← hm]; ring⟩
  by_cases hd : D.Nonempty
  · obtain ⟨y,hy⟩ := hd
    obtain ⟨k,hk⟩ := hi y hy
    refine ⟨-k,fun x hx => ?_⟩
    obtain ⟨l,hl⟩ := hi x hx
    have eq : l = k := by
      apply unique_small
      rw [← hl,← hk,show a x - b x + c x - (a y - b y + c y) =
        (a x - a y) - (b x - b y) + (c x - c y) by ring]
      refine (norm_add_le _ _).trans_lt ((add_le_add_left (norm_sub_le _ _) _).trans_lt ?_)
      have ha' := ha x hx y hy
      have hb' := hb x hx y hy
      have hc' := hc x hx y hy
      rw [dist_eq_norm] at ha' hb' hc'
      linarith
    rw [hl,eq,neg_neg]
  · exact ⟨0,fun x hx => (hd ⟨x,hx⟩).elim⟩

theorem overlap (hs : SmoothProj n d Y) {x u v : HSpace n} (hx : x ∈ Y)
    {i j : Fin (n+1)} (hi : Good i u x) (hj : Good j v x) :
    Fits (ratio i j u) (ratio i j x) := by
  refine (hi.2 j).2.resolve_left fun h => ?_
  have hprod := congrArg (fun z : ℂ => ‖z‖) (ratio_mul hs i j i hx hj.1)
  change ‖ratio i j x * ratio j i x‖ = ‖ratio i i x‖ at hprod
  rw [norm_mul,show ratio i i x = 1 from div_self (show x (i,i) ≠ 0 from hi.1),norm_one] at hprod
  have hlt := mul_le_mul_of_nonneg_right h.le (norm_nonneg (ratio j i x))
  have h2 := (hj.2 i).1
  linarith

theorem logs (hs : SmoothProj n d Y) :
    ∃ (p : Y → Fin (n+1)) (U : Y → Set (HSpace n))
      (g : Y → Y → HSpace n → ℂ) (c : Y → Y → Y → ℤ),
      LogData Y d U g (fun i j k _ => -c i j k) ∧
      (∀ i, U i ⊆ chartOpen (p i)) ∧ ∀ i j x, x ∈ Y → x ∈ U i → x ∈ U j →
        expZ (g i j x) = ratio (p i) (p j) x := by
  choose p U h using window hs
  have good (i : Y) {x} (hi : x ∈ U i) := (h i).2.2 x hi
  let a := fun i j : Y => ratio (p i) (p j) i.val
  let g := fun (i j : Y) (x : HSpace n) => branch (a i j) (ratio (p i) (p j) x)
  have he : ∀ i j x, x ∈ Y → x ∈ U i → x ∈ U j →
      expZ (g i j x) = ratio (p i) (p j) x :=
    fun i j x hx hi hj => exp_branch (overlap hs hx (good i hi) (good j hj))
      ((standard hs).ne (p i) (p j) _ hx (good i hi).1 (good j hj).1)
  have hd (i j : Y) {x y} (hx : x ∈ Y) (hi : x ∈ U i) (hj : x ∈ U j)
      (hy : y ∈ Y) (hi' : y ∈ U i) (hj' : y ∈ U j) :
      dist (g i j x) (g i j y) < 1/4 := by
    have hx' := (overlap hs hx (good i hi) (good j hj)).2.2
    have hy' := (overlap hs hy (good i hi') (good j hj')).2.2
    exact (dist_triangle_right _ _ (branch (a i j) (a i j))).trans_lt
      ((add_lt_add hx' hy').trans (by norm_num))
  have hc (i j k : Y) : ∃ m : ℤ, ∀ x ∈ Y ∩ U i ∩ U j ∩ U k,
      g j k x - g i k x + g i j x = (↑(-m) : ℂ) := by
    apply delta_constant
    · rintro x ⟨⟨⟨hx,hi⟩,hj⟩,hk⟩
      rw [he i j x hx hi hj,he j k x hx hj hk,he i k x hx hi hk]
      exact ratio_mul hs _ _ _ hx (good j hj).1
    · exact fun _ x _ y => hd _ _ x.1.1.1 x.1.2 x.2 y.1.1.1 y.1.2 y.2
    · exact fun _ x _ y => hd _ _ x.1.1.1 x.1.1.2 x.2 y.1.1.1 y.1.1.2 y.2
    · exact fun _ x _ y => hd _ _ x.1.1.1 x.1.1.2 x.1.2 y.1.1.1 y.1.1.2 y.1.2
  choose c hδ using hc
  refine ⟨p,U,g,c,⟨fun i => (h i).1.preimage continuous_subtype_val,
    fun x hx => ⟨⟨x,hx⟩,(h ⟨x,hx⟩).2.1⟩,?_,
    fun i j k x hx hi hj hk => hδ i j k x ⟨⟨⟨hx,hi⟩,hj⟩,hk⟩⟩,
    fun i _ hi => (good i hi).1,he⟩
  intro i j W f hf u hu hx
  have fit := overlap hs (hf.2.2 u hu).2 (good i hx.1) (good j hx.2)
  have hr := ratio_hol (p i) (p j) hf u hu (good i hx.1).1
  have hdr : DifferentiableAt ℂ (fun y => ratio (p i) (p j) (projPt (f y)) / (a i j)) u := by
    simp only [div_eq_mul_inv]
    exact hr.mul_const _
  have hlog := hdr.clog fit.2.1
  unfold g branch
  simp only [div_eq_mul_inv]
  simp only [div_eq_mul_inv] at hlog
  exact (hlog.add_const (Complex.log (a i j))).mul_const _

end StandardLog
end OMA.HodgeKodaira
