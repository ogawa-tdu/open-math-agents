import HodgeProjectiveLineCycle

namespace OMA.SegreQuadratic

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.SegreProducts OMA.ProjectiveLineCycle
open scoped BigOperators

noncomputable def binaryProduct (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 0*v 0, u 0*v 1+u 1*v 0, u 1*v 1]

/-- Nonzero binary linear forms have a nonzero product, including the chart at infinity. -/
theorem binaryProduct_ne_zero {u v : Fin 3 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hu2 : u 2 = 0) (hv2 : v 2 = 0) : binaryProduct u v ≠ 0 := by
  have hn {w : Fin 3 → ℂ} (hw : w ≠ 0) (h2 : w 2 = 0) (h0 : w 0 = 0) : w 1 ≠ 0 := by
    intro h1
    exact hw (funext (fun i => by fin_cases i <;> assumption))
  intro e
  have e0 : u 0*v 0 = 0 := congrFun e 0
  have e1 : u 0*v 1+u 1*v 0 = 0 := congrFun e 1
  have e2 : u 1*v 1 = 0 := congrFun e 2
  rcases mul_eq_zero.mp e0 with h0|h0
  · have hu1 := hn hu hu2 h0
    have hv1 := (mul_eq_zero.mp e2).resolve_left hu1
    have hv0 : v 0 ≠ 0 := fun hz => hn hv hv2 hz hv1
    exact mul_ne_zero hu1 hv0 (by simpa [h0] using e1)
  · have hv1 := hn hv hv2 h0
    have hu1 := (mul_eq_zero.mp e2).resolve_right hv1
    have hu0 : u 0 ≠ 0 := fun hz => hn hu hu2 hz hu1
    exact mul_ne_zero hu0 hv1 (by simpa [h0] using e1)

private def collect (i : Fin 3) (f : Fin 3 → Fin 3 → ℂ) : ℂ :=
  ![f 0 0, f 0 1+f 1 0, f 1 1] i

/-- Numerator of the projector written in the entries of two projectors;
each index collects the coefficients of a degree-two binary product. -/
noncomputable def quadraticGram (x y : HSpace 2) (ij : Fin 3 × Fin 3) : ℂ :=
  collect ij.1 fun a b => collect ij.2 fun c d => x (a,c) * y (b,d)

noncomputable def quadraticValue (x y : HSpace 2) : HSpace 2 :=
  fun ij => quadraticGram x y ij / (∑ k, quadraticGram x y (k,k))

private noncomputable def denom (u : Fin 3 → ℂ) := ∑ j, u j * star (u j)

private theorem denom_ne {u : Fin 3 → ℂ} (hu : u ≠ 0) : denom u ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by by_contra! h; exact hu (funext h)
  have hp : 0 < ∑ j, Complex.normSq (u j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i,Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  simpa only [denom,Complex.star_def,Complex.mul_conj, ← Complex.ofReal_sum,
    ne_eq,Complex.ofReal_eq_zero] using hp.ne'

private theorem gram_projectors (u v : Fin 3 → ℂ) (i j : Fin 3) :
    quadraticGram (projPt u) (projPt v) (i,j) =
    (binaryProduct u v i * star (binaryProduct u v j)) / (denom u * denom v) := by
  have pr (z : Fin 3 → ℂ) (i j : Fin 3) : projPt z (i,j) = z i * star (z j) / denom z := rfl
  have v0 (a b c : ℂ) : (![a,b,c] : Fin 3 → ℂ) 0 = a := rfl
  have v1 (a b c : ℂ) : (![a,b,c] : Fin 3 → ℂ) 1 = b := rfl
  have v2 (a b c : ℂ) : (![a,b,c] : Fin 3 → ℂ) 2 = c := rfl
  fin_cases i <;> fin_cases j <;>
    simp only [quadraticGram, collect, binaryProduct, Fin.isValue, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Matrix.cons_val_zero, Matrix.cons_val_succ, v0,v1,v2, pr,
      star_add,star_mul,div_eq_mul_inv,mul_inv_rev] <;> ring

private theorem gram_trace (u v : Fin 3 → ℂ) :
    (∑ k, quadraticGram (projPt u) (projPt v) (k,k)) = denom (binaryProduct u v)/(denom u * denom v) := by
  simp only [gram_projectors,← Finset.sum_div,denom]

theorem quadraticValue_projectors {u v : Fin 3 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    quadraticValue (projPt u) (projPt v) = projPt (binaryProduct u v) := by
  funext ij
  rcases ij with ⟨i,j⟩
  rw [quadraticValue,gram_projectors,gram_trace]
  change _ = (binaryProduct u v i * star (binaryProduct u v j)) / (denom (binaryProduct u v))
  field_simp [denom_ne hu,denom_ne hv]

theorem quadraticValue_mem {x y : HSpace 2}
    (hx : x ∈ planeCoordinates {0,1}) (hy : y ∈ planeCoordinates {0,1}) :
    quadraticValue x y ∈ projectorPlane := by
  obtain ⟨u,hu,rfl,hU⟩ := hx
  obtain ⟨v,hv,rfl,hV⟩ := hy
  exact ⟨binaryProduct u v,binaryProduct_ne_zero hu hv (hU 2 (by decide)) (hV 2 (by decide)),
    (quadraticValue_projectors hu hv).symm⟩

private theorem trace_ne {x y : HSpace 2}
    (hx : x ∈ planeCoordinates {0,1}) (hy : y ∈ planeCoordinates {0,1}) :
    (∑ k, quadraticGram x y (k,k)) ≠ 0 := by
  obtain ⟨u,hu,rfl,hU⟩ := hx
  obtain ⟨v,hv,rfl,hV⟩ := hy
  rw [gram_trace]
  exact div_ne_zero (denom_ne (binaryProduct_ne_zero hu hv (hU 2 (by decide)) (hV 2 (by decide))))
    (mul_ne_zero (denom_ne hu) (denom_ne hv))

private theorem continuous_gram (i j : Fin 3) :
    Continuous (fun z : HSpace 2 × HSpace 2 => quadraticGram z.1 z.2 (i,j)) := by
  fin_cases i <;> fin_cases j <;> dsimp [quadraticGram,collect] <;> fun_prop

/-- The symmetric square map on the actual projector-coordinate carriers. -/
noncomputable def quadraticMap : C(↥(planeCoordinates {0,1} ×ˢ planeCoordinates {0,1}), ↥projectorPlane) :=
  ⟨fun z => ⟨quadraticValue z.val.1 z.val.2,quadraticValue_mem z.property.1 z.property.2⟩, by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro ij
    exact ((continuous_gram ij.1 ij.2).comp continuous_subtype_val).div
      (continuous_finsetSum _ fun k _ => (continuous_gram k k).comp continuous_subtype_val)
      (fun z => trace_ne z.property.1 z.property.2)⟩

theorem quadraticMap_projectors {u v : Fin 3 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : (projPt u, projPt v) ∈ planeCoordinates {0,1} ×ˢ planeCoordinates {0,1}) :
    (quadraticMap ⟨(projPt u,projPt v),h⟩).val = projPt (binaryProduct u v) :=
  quadraticValue_projectors hu hv

theorem infinity_mem : infinityPoint ∈ planeCoordinates {0,1} := by
  refine ⟨![1,0,0], fun e => one_ne_zero (congrFun e 0),rfl,?_⟩
  intro i hi
  fin_cases i <;> simp_all

theorem quadraticMap_infinity_left (x : ↥(planeCoordinates {0,1})) :
    (quadraticMap ⟨(infinityPoint,x.val),infinity_mem,x.property⟩).val = x.val := by
  obtain ⟨v,hv,ev,hV⟩ := x.property
  change quadraticValue infinityPoint x.val = x.val
  rw [← ev, infinityPoint, quadraticValue_projectors (fun e => one_ne_zero (congrFun e 0)) hv]
  apply congrArg (projPt (n := 2))
  funext i
  have h₂ := hV 2 (by decide)
  fin_cases i <;> simp [binaryProduct,h₂]

theorem quadraticMap_infinity_right (x : ↥(planeCoordinates {0,1})) :
    (quadraticMap ⟨(x.val,infinityPoint),x.property,infinity_mem⟩).val = x.val := by
  obtain ⟨v,hv,ev,hV⟩ := x.property
  change quadraticValue x.val infinityPoint = x.val
  rw [← ev, infinityPoint, quadraticValue_projectors hv (fun e => one_ne_zero (congrFun e 0))]
  apply congrArg (projPt (n := 2))
  funext i
  have h₂ := hV 2 (by decide)
  fin_cases i <;> simp [binaryProduct,h₂]

noncomputable def lineSquareCycle : fourCycles (planeCoordinates {0,1} ×ˢ planeCoordinates {0,1}) :=
  ⟨shuffle22 explicitLineCycle.val explicitLineCycle.val,
    chainIn_shuffle22 explicitLineCycle.property.1 explicitLineCycle.property.1,
    isCycle_shuffle22 explicitLineCycle.property.2 explicitLineCycle.property.2⟩

/-- A named, supported rational four-cycle in the plane. Its normalization by
one half reflects the generic ordered factorization count. -/
noncomputable def namedPlaneCycle : fourCycles projectorPlane :=
  (1/2 : ℚ) • moveFourCycles quadraticMap lineSquareCycle

end OMA.SegreQuadratic
