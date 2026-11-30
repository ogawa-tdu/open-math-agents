import HodgeCellularRelative

namespace OMA.SegreSkeleton
open OMA.S_wp_hodge_conjecture OMA.SegreGeometry OMA.ProjectorCells
noncomputable section

/-- The standard coordinate embedding of one projective space as a hyperplane. -/
private def lower {n : ℕ} (x : points n) : points (n+1) :=
  ⟨(hyperplaneHomeomorph n x).val, by
    obtain ⟨v,hv,e,_⟩ := (hyperplaneHomeomorph n x).property
    exact ⟨v,hv,e⟩⟩

private theorem lower_cont (n : ℕ) : Continuous (@lower n) :=
  (continuous_subtype_val.comp (hyperplaneHomeomorph n).continuous).subtype_mk _

/-- The closed flag subspaces in the chosen plane, parametrized by P⁰, P¹, P². -/
def flagMap : (i : Fin 3) → points i.val → points 2
  | ⟨0,_⟩ => fun x => lower (lower x)
  | ⟨1,_⟩ => lower
  | ⟨2,_⟩ => id

theorem flagMap_continuous (i : Fin 3) : Continuous (flagMap i) := by
  fin_cases i
  · exact (lower_cont 1).comp (lower_cont 0)
  · exact lower_cont 1
  · exact continuous_id

theorem flagMap_range_iff (i : Fin 3) (x : points 2) :
    x ∈ Set.range (flagMap i) ↔ planeCellIndex x ≤ i := by
  fin_cases i
  · constructor
    · rintro ⟨z,rfl⟩
      exact (planeCellIndex_point z).le
    · intro h
      rcases planeCell_cover x with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
      · rw [planeCellIndex_top] at h
        contradiction
      · rw [planeCellIndex_line] at h
        contradiction
      · exact ⟨z,rfl⟩
  · constructor
    · rintro ⟨z,rfl⟩
      have hh : (flagMap (1 : Fin 3) z).val ∈ hyperplane 2 := (hyperplaneHomeomorph 1 z).property
      classical
      change planeCellIndex (flagMap 1 z) ≤ (1 : Fin 3)
      unfold planeCellIndex
      rw [if_pos hh]
      split <;> decide
    · intro h
      rcases planeCell_cover x with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
      · rw [planeCellIndex_top] at h
        contradiction
      · exact ⟨_,rfl⟩
      · exact ⟨lower z,rfl⟩
  · exact ⟨fun _ => Fin.le_last _, fun _ => ⟨x,rfl⟩⟩

/-- The characteristic map for the product stratum indexed by (i,j), with
values in the ambient projector space. -/
def productDiskMap (ij : Fin 3 × Fin 3) (z : disk ij.1.val × disk ij.2.val) : HSpace 8 :=
  (segreHomeomorph (flagMap ij.1 (characteristic _ z.1), flagMap ij.2 (characteristic _ z.2))).val

theorem productDiskMap_continuous (ij : Fin 3 × Fin 3) : Continuous (productDiskMap ij) :=
  continuous_subtype_val.comp (segreHomeomorph.continuous.comp
    (((flagMap_continuous _).comp ((characteristic_continuous _).comp continuous_fst)).prodMk
     ((flagMap_continuous _).comp ((characteristic_continuous _).comp continuous_snd))))

theorem productDiskMap_range (ij : Fin 3 × Fin 3) (x : HSpace 8) :
    x ∈ Set.range (productDiskMap ij) ↔
      ∃ hx : x ∈ segreFourfold, (segreCellIndex ⟨x,hx⟩).1 ≤ ij.1 ∧
        (segreCellIndex ⟨x,hx⟩).2 ≤ ij.2 := by
  constructor
  · rintro ⟨⟨s,t⟩,rfl⟩
    let xy : projectorPlane × projectorPlane := (flagMap ij.1 (characteristic _ s), flagMap ij.2 (characteristic _ t))
    refine ⟨(segreHomeomorph xy).property, ?_⟩
    change planeCellIndex (segreHomeomorph.symm (segreHomeomorph xy)).1 ≤ ij.1 ∧
      planeCellIndex (segreHomeomorph.symm (segreHomeomorph xy)).2 ≤ ij.2
    rw [segreHomeomorph.symm_apply_apply xy]
    exact ⟨(flagMap_range_iff _ _).mp ⟨_,rfl⟩, (flagMap_range_iff _ _).mp ⟨_,rfl⟩⟩
  · rintro ⟨hx,h₁,h₂⟩
    let xy := segreHomeomorph.symm ⟨x,hx⟩
    obtain ⟨a,ha⟩ := (flagMap_range_iff ij.1 xy.1).mpr h₁
    obtain ⟨b,hb⟩ := (flagMap_range_iff ij.2 xy.2).mpr h₂
    obtain ⟨s,hs⟩ := characteristic_surjective _ a
    obtain ⟨t,ht⟩ := characteristic_surjective _ b
    refine ⟨(s,t),?_⟩
    change (segreHomeomorph (flagMap ij.1 (characteristic _ s),flagMap ij.2 (characteristic _ t))).val = x
    rw [hs,ht,ha,hb]
    exact congrArg Subtype.val (segreHomeomorph.apply_symm_apply ⟨x,hx⟩)

theorem productDiskMap_closed (ij : Fin 3 × Fin 3) : IsClosed (Set.range (productDiskMap ij)) :=
  (isCompact_range (productDiskMap_continuous ij)).isClosed

/-- The closed product disks of dimension at most k cover the k-skeleton. -/
theorem skeleton_disk_cover (k : ℕ) :
    skeleton k = ⋃ ij : {ij : Fin 3 × Fin 3 // realCellDimension ij ≤ k},
      Set.range (productDiskMap ij.val) := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨hx,hd⟩
    exact ⟨⟨segreCellIndex ⟨x,hx⟩,hd⟩,(productDiskMap_range _ _).mpr ⟨hx,le_rfl,le_rfl⟩⟩
  · rintro ⟨⟨⟨i,j⟩,hd⟩,hp⟩
    obtain ⟨hx,h₁,h₂⟩ := (productDiskMap_range _ _).mp hp
    refine ⟨hx,le_trans ?_ hd⟩
    exact Nat.mul_le_mul_left _ (Nat.add_le_add h₁ h₂)

theorem skeleton_closed (k : ℕ) : IsClosed (skeleton k) := by
  rw [skeleton_disk_cover]
  exact isClosed_iUnion_of_finite fun ij => productDiskMap_closed ij.val

private theorem lower_on_sphere {n : ℕ} (z : disk (n+1)) (h : ‖z.val‖ = 1) :
    ∃ y : points n, characteristic (n+1) z = lower y := by
  have hh := (characteristic_on_boundary_iff z).mpr h
  obtain ⟨y,hy⟩ := (hyperplaneHomeomorph n).surjective ⟨_,hh⟩
  exact ⟨y,Subtype.ext (congrArg (fun p : hyperplane (n+1) => p.val) hy).symm⟩

private theorem flagMap_index_lt_iff (i : Fin 3) (z : disk i.val) :
    planeCellIndex (flagMap i (characteristic _ z)) < i ↔ ‖z.val‖ = 1 := by
  fin_cases i
  · have hz : z.val = 0 := Subsingleton.elim _ _
    simp [hz]
  · by_cases h : ‖z.val‖ = 1
    · obtain ⟨y,hy⟩ := lower_on_sphere z h
      rw [hy]
      have hi := planeCellIndex_point y
      exact iff_of_true (hi.trans_lt (by decide)) h
    · let w : ↥(Metric.ball (0 : V 1) 1) :=
        ⟨z.val, mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.property) h)⟩
      have hi : planeCellIndex (flagMap 1 (characteristic _ z)) = 1 := planeCellIndex_line w
      exact iff_of_false (not_lt_of_ge hi.ge) h
  · by_cases h : ‖z.val‖ = 1
    · obtain ⟨y,hy⟩ := lower_on_sphere z h
      have hi := (flagMap_range_iff 1 (characteristic _ z)).mp ⟨y,hy.symm⟩
      exact iff_of_true (hi.trans_lt (by decide)) h
    · let w : ↥(Metric.ball (0 : V 2) 1) :=
        ⟨z.val, mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.property) h)⟩
      have hi : planeCellIndex (flagMap 2 (characteristic _ z)) = 2 := planeCellIndex_top w
      exact iff_of_false (not_lt_of_ge hi.ge) h

/-- The inverse image of the previous skeleton is exactly the boundary
of the product disk, for every positive-dimensional product cell. -/
theorem productDiskMap_boundary_iff (ij : Fin 3 × Fin 3) (k : ℕ)
    (hd : realCellDimension ij = k+2) (z : disk ij.1.val × disk ij.2.val) :
    productDiskMap ij z ∈ skeleton k ↔ ‖z.1.val‖ = 1 ∨ ‖z.2.val‖ = 1 := by
  let a := flagMap ij.1 (characteristic _ z.1)
  let b := flagMap ij.2 (characteristic _ z.2)
  have ha : planeCellIndex a ≤ ij.1 := (flagMap_range_iff _ _).mp ⟨_,rfl⟩
  have hb : planeCellIndex b ≤ ij.2 := (flagMap_range_iff _ _).mp ⟨_,rfl⟩
  have he : segreCellIndex (segreHomeomorph (a,b)) = (planeCellIndex a,planeCellIndex b) := by
    simp [segreCellIndex]
  rw [← flagMap_index_lt_iff, ← flagMap_index_lt_iff]
  change _ ↔ planeCellIndex a < ij.1 ∨ planeCellIndex b < ij.2
  have har : (planeCellIndex a).val ≤ ij.1.val := ha
  have hbr : (planeCellIndex b).val ≤ ij.2.val := hb
  change 2 * (ij.1.val + ij.2.val) = k+2 at hd
  constructor
  · rintro ⟨_,hr⟩
    change realCellDimension (segreCellIndex (segreHomeomorph (a,b))) ≤ k at hr
    rw [he] at hr
    change 2 * ((planeCellIndex a).val + (planeCellIndex b).val) ≤ k at hr
    change (planeCellIndex a).val < ij.1.val ∨ (planeCellIndex b).val < ij.2.val
    omega
  · intro h
    refine ⟨(segreHomeomorph (a,b)).property,?_⟩
    change realCellDimension (segreCellIndex (segreHomeomorph (a,b))) ≤ k
    rw [he]
    change 2 * ((planeCellIndex a).val + (planeCellIndex b).val) ≤ k
    change (planeCellIndex a).val < ij.1.val ∨ (planeCellIndex b).val < ij.2.val at h
    omega

theorem skeleton_compact (k : ℕ) : IsCompact (skeleton k) := by
  rw [skeleton_disk_cover]
  exact isCompact_iUnion fun ij => isCompact_range (productDiskMap_continuous ij.val)

abbrev stageDisks (k : ℕ) :=
  Σ ij : productCellIndices (k+2), disk ij.val.1.val × disk ij.val.2.val

private theorem disk_in_own_skeleton (ij : Fin 3 × Fin 3) (z : disk ij.1.val × disk ij.2.val) :
    productDiskMap ij z ∈ skeleton (realCellDimension ij) := by
  rw [skeleton_disk_cover]
  exact Set.mem_iUnion.mpr ⟨⟨ij,le_rfl⟩,z,rfl⟩

/-- Attach the closed product disks of real dimension k+2 to the old skeleton. -/
def attach (k : ℕ) : skeleton k ⊕ stageDisks k → skeleton (k+2)
  | .inl x => ⟨x.val, step k x.property⟩
  | .inr ⟨ij,z⟩ => ⟨productDiskMap ij.val z,
      skeleton_mono ij.property.le (disk_in_own_skeleton ij.val z)⟩

theorem attach_continuous (k : ℕ) : Continuous (attach k) := by
  apply continuous_sum_dom.mpr
  refine ⟨continuous_subtype_val.subtype_mk _, ?_⟩
  apply continuous_sigma
  intro ij
  exact (productDiskMap_continuous ij.val).subtype_mk _

theorem attach_surjective (k : ℕ) (hk : Even k) : Function.Surjective (attach k) := by
  rintro ⟨x,hx⟩
  obtain ⟨hx,hd⟩ := hx
  by_cases old : realCellDimension (segreCellIndex ⟨x,hx⟩) ≤ k
  · exact ⟨.inl ⟨x,hx,old⟩,rfl⟩
  · let ij := segreCellIndex ⟨x,hx⟩
    have hdim : realCellDimension ij = k+2 := by
      obtain ⟨m,hm⟩ := hk
      change 2 * (ij.1.val + ij.2.val) = k + 2
      change 2 * (ij.1.val + ij.2.val) ≤ k + 2 at hd
      change ¬ 2 * (ij.1.val + ij.2.val) ≤ k at old
      omega
    obtain ⟨z,hz⟩ := (productDiskMap_range ij x).mpr ⟨hx,le_rfl,le_rfl⟩
    exact ⟨.inr ⟨⟨ij,hdim⟩,z⟩,Subtype.ext hz⟩

/-- Each even skeleton has precisely the quotient topology for the attachment
of the next product disks to the previous skeleton. -/
theorem attach_quotient (k : ℕ) (hk : Even k) : Topology.IsQuotientMap (attach k) := by
  let _ : CompactSpace (skeleton k) := isCompact_iff_compactSpace.mp (skeleton_compact k)
  exact Topology.IsQuotientMap.of_surjective_continuous (attach_surjective k hk) (attach_continuous k)

private theorem lower_injective {n : ℕ} : Function.Injective (@lower n) := by
  intro a b h
  apply (hyperplaneHomeomorph n).injective
  exact Subtype.ext (congrArg (fun p : points (n+1) => p.val) h)

private theorem flagMap_injective (i : Fin 3) : Function.Injective (flagMap i) := by
  fin_cases i
  · exact lower_injective.comp lower_injective
  · exact lower_injective
  · exact Function.injective_id

private theorem characteristic_interior_unique (n : ℕ) (z t : disk n) (hz : ‖z.val‖ ≠ 1)
    (e : characteristic n z = characteristic n t) : z = t := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    rcases (characteristic_eq_iff z t).mp e with h | ⟨h,_⟩
    · exact h
    · exact (hz h).elim

theorem productDiskMap_interior_unique (ij : Fin 3 × Fin 3)
    (z t : disk ij.1.val × disk ij.2.val) (ha : ‖z.1.val‖ ≠ 1) (hb : ‖z.2.val‖ ≠ 1)
    (he : productDiskMap ij z = productDiskMap ij t) : z = t := by
  have ep := segreHomeomorph.injective (Subtype.ext he)
  apply Prod.ext
  · exact characteristic_interior_unique _ _ _ ha ((flagMap_injective ij.1) (congrArg Prod.fst ep))
  · exact characteristic_interior_unique _ _ _ hb ((flagMap_injective ij.2) (congrArg Prod.snd ep))

/-- Different attaching disks of the same stage meet only in the previous
skeleton. Within each disk the characteristic map is injective off its boundary. -/
theorem stageDisks_injective_off_skeleton (k : ℕ) {u v : stageDisks k}
    (hu : productDiskMap u.1.val u.2 ∉ skeleton k)
    (he : productDiskMap u.1.val u.2 = productDiskMap v.1.val v.2) : u = v := by
  obtain ⟨⟨i,hi⟩,z⟩ := u
  obtain ⟨⟨j,hj⟩,t⟩ := v
  change productDiskMap i z ∉ skeleton k at hu
  change productDiskMap i z = productDiskMap j t at he
  obtain ⟨hx,hi₁,hi₂⟩ := (productDiskMap_range i _).mp ⟨z,rfl⟩
  obtain ⟨_,hj₁,hj₂⟩ := (productDiskMap_range j (productDiskMap i z)).mp ⟨t,he.symm⟩
  let p := segreCellIndex ⟨productDiskMap i z,hx⟩
  have hd : ¬ realCellDimension p ≤ k := fun h => hu ⟨hx,h⟩
  have indices (m : Fin 3 × Fin 3) (hm : realCellDimension m = k+2)
      (h₁ : p.1 ≤ m.1) (h₂ : p.2 ≤ m.2) : p = m := by
    have hp : k < 2 * (p.1.val + p.2.val) := Nat.lt_of_not_ge hd
    change 2 * (m.1.val + m.2.val) = k+2 at hm
    change p.1.val ≤ m.1.val at h₁
    change p.2.val ≤ m.2.val at h₂
    apply Prod.ext <;> apply Fin.ext <;> omega
  have hij := (indices i hi hi₁ hi₂).symm.trans (indices j hj hj₁ hj₂)
  subst j
  have hz := not_or.mp (hu ∘ (productDiskMap_boundary_iff i k hi z).mpr)
  cases productDiskMap_interior_unique i z t hz.1 hz.2 he
  rfl

end
end OMA.SegreSkeleton
