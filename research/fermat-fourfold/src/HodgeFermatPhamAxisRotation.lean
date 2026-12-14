import HodgeFermatPhamRowSwap
import HodgeFermatPhamPositiveVertex

/-! The three coordinate rotations of the ordered Pham chain cancel on the
cubic. The affine anchor is homogeneous coordinate zero. -/
namespace OMA.FermatFourfold.Pham.AxisRotation
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains OMA.SegreProducts
noncomputable section

private abbrev exchange (j : Fin 5) := RowSwap.permute (Equiv.swap (0 : Fin 6) j.succ)

/-- Multiply homogeneous coordinate `j.succ` by the primitive cubic root. -/
def rotate (j : Fin 5) : C(cubic,cubic) := (exchange j).comp (rotateCubic.comp (exchange j))

theorem rotate_rep (j : Fin 5) (x : cubic) {v : Fin 6 → ℂ} (he : projPt v = x.val) :
    (rotate j x).val = projPt (fun i => (if i = j.succ then cubicRoot else 1) * v i) := by
  let e := Equiv.swap (0 : Fin 6) j.succ
  have h₁ := RowSwap.permute_rep e x he
  have h₂ : (rotateCubic (exchange j x)).val = projPt (rotateVector (fun i => v (e i))) := by
    change rotateProjector (exchange j x).val = _
    rw [h₁,rotate_projPt]
  rw [show rotate j x = exchange j (rotateCubic (exchange j x)) from rfl,RowSwap.permute_rep _ _ h₂.symm]
  apply congrArg projPt
  funext i
  have e₀ : e i = 0 ↔ i = j.succ := by simp [e,Equiv.swap_apply_def]; grind
  change (if e i = 0 then cubicRoot else 1) * v (e (e i)) = _
  simp [e₀,e]

theorem rotate_three (j : Fin 5) (x : cubic) : rotate j (rotate j (rotate j x)) = x := by
  obtain ⟨v,hv,he,_⟩ := x.property
  have h₁ := rotate_rep j x he
  have h₂ := rotate_rep j _ h₁.symm
  apply Subtype.ext
  rw [rotate_rep j _ h₂.symm,← he]
  apply congrArg projPt
  funext i
  by_cases h : i = j.succ
  · simp [h]
    linear_combination (v j.succ) * primitive_cubicRoot.pow_eq_one
  · simp [h]

private def chamberOn (s : Finset (Fin 5)) : Simplex 4 cubic :=
  ⟨fun t => ⟨dsOrderedChamber false s t,positiveChamber_mem_cubic s t⟩,
    (dsOrderedChamber false s).continuous.subtype_mk _⟩

private theorem rotate_insert (j : Fin 5) (s : Finset (Fin 5)) (hj : j ∉ s) :
    (rotate j).comp (chamberOn (insert j s)) = chamberOn s := by
  ext t : 1
  apply Subtype.ext
  rw [show ((rotate j).comp _ t).val = (rotate j (chamberOn (insert j s) t)).val from rfl,
    rotate_rep j _ (dsOrderedChamber_false_rep (insert j s) t).symm]
  change projPt _ = dsOrderedChamber false s t
  rw [dsOrderedChamber_false_rep]
  apply congrArg projPt
  funext i
  cases i using Fin.cases with
  | zero => simp [positiveVector,(Fin.succ_ne_zero j).symm]
  | succ k =>
    by_cases h : k = j
    · subst k
      simp [positiveVector,positivePhase,hj]
      ring
    · simp [positiveVector,positivePhase,h]

private abbrev forget : C(cubic,HSpace 5) := ⟨Subtype.val,continuous_subtype_val⟩
private def term (f : Simplex 4 cubic) : Chain 4 (HSpace 5) := unitChain (forget.comp f)
private def normMap (j : Fin 5) : Chain 4 (HSpace 5) →ₗ[ℚ] Chain 4 (HSpace 5) :=
  let d := moveChain (rotate j) 4
  LinearMap.id + d + d.comp d

private theorem move_term (j : Fin 5) (f : Simplex 4 cubic) :
    moveChain (rotate j) 4 (term f) = term ((rotate j).comp f) := by
  change moveChain (rotate j) 4 (Finsupp.single (forget.comp f) 1) = _
  rw [moveChain_single_on _ _ (fun t => (f t).property)]
  rfl

private theorem norm_preserves_orbit (j : Fin 5) (f : Simplex 4 cubic) :
    normMap j (term ((rotate j).comp f)) = normMap j (term f) := by
  have e : (rotate j).comp ((rotate j).comp ((rotate j).comp f)) = f := by
    ext t : 1
    exact rotate_three j _
  simp only [normMap,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,move_term,e]
  abel

private def toggle (j : Fin 5) (s : Finset (Fin 5)) := if j ∈ s then s.erase j else insert j s

private theorem norm_toggle (j : Fin 5) (s : Finset (Fin 5)) :
    normMap j (term (chamberOn (toggle j s))) = normMap j (term (chamberOn s)) := by
  by_cases h : j ∈ s
  · have e := rotate_insert j (s.erase j) (by simp)
    rw [Finset.insert_erase h] at e
    rw [toggle,if_pos h,← e,norm_preserves_orbit]
  · rw [toggle,if_neg h,← rotate_insert j s h,norm_preserves_orbit]

/-- The norm relation already holds in supported singular chains with their
original signed chamber coefficients. -/
theorem norm_cycle (j : Fin 5) : dsOrderedCycle false + moveFourCycles (rotate j) (dsOrderedCycle false) +
    moveFourCycles (rotate j) (moveFourCycles (rotate j) (dsOrderedCycle false)) = 0 := by
  apply Subtype.ext
  change normMap j (dsOrderedCycle false).val = 0
  rw [dsOrderedCycle_chain,map_sum]
  have hterm (s : Finset (Fin 5)) : Finsupp.single (dsOrderedChamber false s) ((-1 : ℚ)^s.card) =
      (-1 : ℚ)^s.card • term (chamberOn s) := by simp [term,unitChain,Finsupp.smul_single]; rfl
  simp_rw [hterm,map_smul]
  refine Finset.sum_involution (fun s _ => toggle j s) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro s _
    rw [norm_toggle,← add_smul]
    have h : (-1 : ℚ)^s.card + (-1 : ℚ)^(toggle j s).card = 0 := by
      by_cases hs : j ∈ s
      · have hc := Finset.card_erase_add_one hs
        simp only [toggle,if_pos hs]
        nth_rw 1 [← hc]
        rw [pow_succ]; ring
      · simp [toggle,hs,pow_succ]
    rw [h,zero_smul]
  · intro s _ _ he
    by_cases h : j ∈ s <;> simpa [toggle,h] using congrArg (j ∈ ·) he
  · intro s _
    by_cases h : j ∈ s <;> simp [toggle,h]

theorem norm_base (j : Fin 5) :
    dsOrderedClass false + moveFourHomology (rotate j) (dsOrderedClass false) +
      moveFourHomology (rotate j) (moveFourHomology (rotate j) (dsOrderedClass false)) = 0 := by
  have h := congrArg (fourCycleClass cubic) (norm_cycle j)
  rw [map_add,map_add,map_zero] at h
  exact h

end
end OMA.FermatFourfold.Pham.AxisRotation
