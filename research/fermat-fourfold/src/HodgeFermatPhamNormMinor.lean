import HodgeFermatBetti
import Mathlib.Tactic.FinCases

/-! Saturation of the ten diagonal norm relations. Ten coordinates of the
raw norm columns have an integral right inverse. The rational rank computation
then shows that these coordinates detect every relation, even over ℚ. -/
namespace OMA.FermatFourfold.Pham.NormMinor
open Matrix
noncomputable section

/-- The unscaled norm, before division by three. -/
def raw : Matrix Monomial Monomial ℚ := 1 + fiveFactors rotation + fiveFactors rotationSq

private def tensor (m : Matrix Binary Binary ℤ) (i j : Monomial) : ℤ :=
  m i.1 j.1 * (m i.2.1 j.2.1 * (m i.2.2.1 j.2.2.1 *
    (m i.2.2.2.1 j.2.2.2.1 * m i.2.2.2.2 j.2.2.2.2)))

private def entry (i j : Monomial) : ℤ :=
  (if i = j then 1 else 0) + tensor !![0,-1;1,-1] i j + tensor !![-1,1;-1,0] i j

private theorem raw_entry (i j : Monomial) : raw i j = (entry i j : ℚ) := by
  have h₁ (r s : Binary) : rotation r s = ((!![0,-1;1,-1] r s : ℤ) : ℚ) := by
    fin_cases r <;> fin_cases s <;> norm_num [rotation]
  have h₂ (r s : Binary) : rotationSq r s = ((!![-1,1;-1,0] r s : ℤ) : ℚ) := by
    fin_cases r <;> fin_cases s <;> norm_num [rotationSq]
  simp [raw,entry,tensor,fiveFactors,Matrix.one_apply,apply_ite,h₁,h₂]

def pivot : Fin 10 → Monomial :=
  ![(0,0,0,0,0),
    (0,0,0,0,1),
    (0,0,0,1,0),
    (0,0,0,1,1),
    (0,0,1,0,0),
    (0,0,1,0,1),
    (0,0,1,1,0),
    (0,0,1,1,1),
    (0,1,0,0,0),
    (0,1,0,0,1)]

def corner : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0,1,1,-1,1,-1,-1,1,1,-1;
     -1,1,1,0,1,0,-1,0,1,0;
     -1,1,1,0,1,-1,0,0,1,-1;
     -1,0,0,1,1,0,0,0,1,0;
     -1,1,1,-1,1,0,0,0,1,-1;
     -1,0,1,0,0,1,0,0,1,0;
     -1,1,0,0,0,0,1,0,1,-1;
     -1,0,0,0,0,0,0,1,1,0;
     -1,1,1,-1,1,-1,-1,1,1,0;
     -1,0,1,0,1,0,-1,0,0,1]

def inverse : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1,-1,-1,1,-1,1,1,-2,1,0;
     1,0,-1,0,-1,0,2,-1,0,1;
     1,-1,0,0,-1,1,1,-1,0,1;
     1,0,0,0,-1,0,1,0,-1,1;
     1,-1,-1,1,0,0,1,-1,0,1;
     1,0,-1,0,0,0,1,0,-1,1;
     1,-2,-1,1,-1,1,2,-2,1,1;
     2,-1,-1,0,-1,0,2,0,-1,2;
     -1,0,0,1,0,1,-1,-1,2,-2;
     0,-1,-1,1,-1,1,1,-2,2,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem corner_apply (r s : Fin 10) :
    raw (pivot r) (pivot s) = (corner r s : ℚ) := by
  rw [raw_entry]
  apply congrArg (Int.cast (R := ℚ))
  fin_cases r <;> fin_cases s <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem corner_inverse : corner * inverse = 1 := by
  apply Matrix.ext
  intro i
  fin_cases i <;> decide

/-- The integral inverse proves the corner is a unit over ℤ. -/
theorem corner_unimodular : IsUnit corner.det := by
  have h := congrArg Matrix.det corner_inverse
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact ⟨⟨_,_,h,(mul_comm _ _).trans h⟩,rfl⟩

def column (s : Fin 10) : normRelations := by
  let v : AffineModule := Pi.single (pivot s) 1
  refine ⟨raw.toLin' v, (3 : ℚ) • v, ?_⟩
  change ((1/3 : ℚ) • raw).toLin' ((3 : ℚ) • v) = _
  rw [map_smul,map_smul,LinearMap.smul_apply,smul_smul]
  norm_num

theorem column_apply (r s : Fin 10) : (column s).val (pivot r) = (corner r s : ℚ) := by
  change raw.toLin' (Pi.single (pivot s) 1) (pivot r) = _
  rw [← corner_apply,Matrix.toLin'_apply]
  simp [Matrix.mulVec,dotProduct, Pi.single_apply]

def restrict : normRelations →ₗ[ℚ] (Fin 10 → ℚ) :=
  LinearMap.pi fun r => (LinearMap.proj (pivot r) : AffineModule →ₗ[ℚ] ℚ).comp normRelations.subtype

theorem restrict_sum (a : Fin 10 → ℤ) :
    restrict (∑ s, a s • column s) = fun r => ((corner *ᵥ a) r : ℚ) := by
  funext r
  change (∑ s, a s • column s : normRelations).val (pivot r) = _
  simp [column_apply,Matrix.mulVec,dotProduct,
    zsmul_eq_mul,mul_comm]

theorem restrict_injective : Function.Injective restrict := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
  · intro v
    let u (k : Fin 10) := ∑ s, (inverse *ᵥ Pi.single k 1) s • column s
    have hu (k : Fin 10) : restrict (u k) = Pi.single k 1 := by
      rw [show u k = _ from rfl,restrict_sum,Matrix.mulVec_mulVec,corner_inverse,Matrix.one_mulVec]
      funext r
      simp [Pi.single_apply]
    refine ⟨∑ k, v k • u k,?_⟩
    funext r
    simp [map_sum,hu,Pi.single_apply]
  · rw [normRelations_finrank]
    simp

/-- A rational relation with integral coordinates is an integral sum
of ten honest orbit sums. There is no denominator in this expression. -/
theorem integral_relations (v : AffineModule) (hv : v ∈ normRelations)
    (hz : ∀ j, ∃ n : ℤ, v j = (n : ℚ)) :
    ∃ a : Fin 10 → ℤ, v = ∑ s, a s • (raw.toLin' (Pi.single (pivot s) 1)) := by
  choose n hn using hz
  let a := inverse *ᵥ (fun r => n (pivot r))
  have h : (⟨v,hv⟩ : normRelations) = ∑ s, a s • column s := by
    apply restrict_injective
    rw [restrict_sum,show a = inverse *ᵥ _ from rfl,Matrix.mulVec_mulVec,corner_inverse,
      Matrix.one_mulVec]
    exact funext fun r => hn (pivot r)
  refine ⟨a,?_⟩
  have e := congrArg Subtype.val h
  rw [Submodule.coe_sum] at e
  exact e

theorem raw_apply (v : AffineModule) :
    raw.toLin' v = v + (fiveFactors rotation).toLin' v +
      (fiveFactors rotation).toLin' ((fiveFactors rotation).toLin' v) := by
  have hr : rotation * rotation = rotationSq := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotation,rotationSq,Matrix.mul_apply,Fin.sum_univ_two]
  have ht : fiveFactors rotationSq = fiveFactors rotation * fiveFactors rotation := by
    simp only [fiveFactors,← Matrix.mul_kronecker_mul,hr]
  simp only [raw,ht,map_add,LinearMap.add_apply,Matrix.toLin'_one,LinearMap.id_apply,
    Matrix.toLin'_mul,LinearMap.comp_apply]

end
end OMA.FermatFourfold.Pham.NormMinor
