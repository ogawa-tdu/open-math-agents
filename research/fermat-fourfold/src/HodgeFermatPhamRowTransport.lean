import HodgeFermatPhamRowCertificates
import HodgeFermatPhamAxisRotation
import HodgeFermatPhamSwapSign

/-! Transport of the actual normalized intersection map for both rows.
The finite certificate is used only for the homogeneous coordinate identity
and the parity of a permutation. -/
namespace OMA.FermatFourfold.Pham.RowTransport
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles RowSwap PlaneTransport
noncomputable section

theorem permute_word (w : Word) (hw : ∀ p ∈ w, p.1 ≠ p.2) :
    moveFourHomology (permute (wordPerm w)) (dsOrderedClass false) =
      ((-1 : ℚ)^w.length) • dsOrderedClass false := by
  induction w with
  | nil =>
    have he : permute (wordPerm []) = ContinuousMap.id cubic := by
      ext x : 1
      apply Subtype.ext
      rfl
    rw [he,moveFourHomology_id,List.length_nil,pow_zero,one_smul]
  | cons p tail ih =>
    obtain ⟨a,b⟩ := p
    have he : permute (wordPerm ((a,b) :: tail)) =
        (permute (Equiv.swap a.succ b.succ)).comp (permute (wordPerm tail)) := by
      ext x : 1
      apply Subtype.ext
      rfl
    rw [he,← moveFourHomology_comp,ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)),
      map_smul,ordered_base_swap_neg a b (hw (a,b) (List.mem_cons_self ..)),
      List.length_cons,pow_succ,mul_smul,neg_one_smul]

def spin (i : Fin 21) (m : Fin 3) : C(cubic,cubic) :=
  let R := AxisRotation.rotate (dsAnchorIndex i)
  if m = 0 then ContinuousMap.id _ else if m = 1 then R else R.comp R

private theorem spin_rep (i : Fin 21) (m : Fin 3) (x : cubic) {v : StandardPlane.Vec}
    (he : projPt v = x.val) :
    (spin i m x).val = projPt (fun j => cubicRoot ^ axisExp i m j * v j) := by
  let R := AxisRotation.rotate (dsAnchorIndex i)
  have h₁ := AxisRotation.rotate_rep (dsAnchorIndex i) x he
  have h₂ := AxisRotation.rotate_rep (dsAnchorIndex i) (R x) h₁.symm
  fin_cases m
  · change x.val = _
    simpa [axisExp] using he.symm
  · change (R x).val = _
    rw [h₁]
    apply congrArg projPt
    funext j
    by_cases hj : j = (dsAnchorIndex i).succ <;> simp [axisExp,hj]
  · change (R (R x)).val = _
    rw [h₂]
    apply congrArg projPt
    funext j
    by_cases hj : j = (dsAnchorIndex i).succ <;> simp [axisExp,hj,pow_two,mul_assoc]

private theorem slot_normalization (i : Fin 21) (v : StandardPlane.Vec) (j : Fin 6) :
    normalizeVector (yangYuPlane i) v j = cubicRoot ^ phaseExp i j * v (slot i j) := by
  fin_cases j <;> rfl

private theorem root_ne : cubicRoot ≠ 0 := primitive_cubicRoot.ne_zero (by decide)

private theorem normalization_ne (i : Fin 21) {v : StandardPlane.Vec} (hv : v ≠ 0) :
    normalizeVector (yangYuPlane i) v ≠ 0 := by
  intro h
  apply hv
  funext k
  obtain ⟨j,rfl⟩ := (yangYuPlane i).order.surjective k
  have e := congrFun h j
  rw [slot_normalization,Pi.zero_apply] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ root_ne)

private theorem power_mod (n : ℕ) : cubicRoot ^ (n % 3) = cubicRoot ^ n := by
  conv => rhs; rw [← Nat.mod_add_div n 3, pow_add, pow_mul, primitive_cubicRoot.pow_eq_one,
    one_pow, mul_one]

private theorem rotated_rep (b : Bool) (i : Fin 21) (m : Fin 3) (x : cubic)
    {v : StandardPlane.Vec} (hv : v ≠ 0) (he : projPt v = x.val) :
    let u := fun j => cubicRoot ^ (rowExp b j + axisExp i m j) * v j
    u ≠ 0 ∧ projPt u = (RowRotation.rotate b (spin i m x)).val := by
  have hn (a : Fin 6 → ℕ) : (fun j => cubicRoot ^ a j * v j) ≠ 0 := by
    intro h
    apply hv
    funext j
    exact (mul_eq_zero.mp (congrFun h j)).resolve_left (pow_ne_zero _ root_ne)
  refine ⟨hn _,?_⟩
  rw [RowRotation.rotate_rep b _ (hn (axisExp i m)) (spin_rep i m x he).symm]
  apply congrArg projPt
  funext j
  simp only [pow_add,mul_assoc]
  unfold RowRotation.weight rowExp
  split <;> simp

def weights (b : Bool) (i : Fin 21) (m : Fin 3) (r : Fin 3) := cubicRoot ^ offset b i m r

theorem transport (b : Bool) (i : Fin 21) (m : Fin 3) (h : Needed b i m)
    (x : FourHomology cubic) :
    (yangYuPlane i).intersectionFunctional
      (moveFourHomology (RowRotation.rotate b) (moveFourHomology (spin i m) x)) =
    (yangYuPlane (refIndex m)).intersectionFunctional
      (moveFourHomology (permute (wordPerm (word b i m))) x) := by
  simp only [PlaneData.intersectionFunctional,LinearMap.comp_apply,moveFourHomology_comp]
  refine Covariance.compare (weights b i m) (fun r => ?_) (flips b i) _ _ ?_ x
  · rw [weights,← pow_mul,Nat.mul_comm,pow_mul,primitive_cubicRoot.pow_eq_one,one_pow]
  intro y
  obtain ⟨v,hv,he,_⟩ := y.property
  let τ := wordPerm (word b i m)
  have hp : (fun j => v (τ j)) ≠ 0 := by
    intro hh
    apply hv
    funext j
    obtain ⟨k,rfl⟩ := τ.surjective j
    exact congrFun hh k
  obtain ⟨hn,hr⟩ := rotated_rep b i m y hv he
  refine ⟨_,normalization_ne (refIndex m) hp,
    (normalize_rep _ _ hp (permute_rep τ y he).symm).symm,?_⟩
  simp only [ContinuousMap.comp_apply]
  rw [normalize_rep _ _ hn hr]
  apply congrArg projPt
  funext j
  let k := Covariance.withinPair (flips b i) j
  rw [slot_normalization,slot_normalization,← mul_assoc,← pow_add,← mul_assoc]
  change cubicRoot ^ totalExp b i m j * v (slot i j) =
    (cubicRoot ^ offset b i m (block j) * cubicRoot ^ phaseExp (refIndex m) k) *
      v (τ (slot (refIndex m) k))
  obtain ⟨hs,he'⟩ := slot_data b i m h j
  rw [← pow_add,← power_mod (totalExp b i m j),he',power_mod,hs]

end
end OMA.FermatFourfold.Pham.RowTransport
