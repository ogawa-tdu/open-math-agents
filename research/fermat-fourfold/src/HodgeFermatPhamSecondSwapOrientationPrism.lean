import HodgeFermatPhamAnchorIntersection
import HodgeSegreFourfold

/-! Reorientation of the alternating chamber chain by interchanging barycentric
vertices 0 and 2. The three five-simplices below implement adjacent exchanges;
the face relations are valid for either rotation of the Pham chamber. -/
namespace OMA.FermatFourfold.Pham.SecondSwap
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains OMA.SegreGeometry
open OMA.SegreProducts
noncomputable section

abbrev barySwap : Equiv.Perm (Fin 5) := Equiv.swap 0 2

private def rot (b : Bool) (j : Fin 5) : ℂ := if b = true ∧ j.succ = 5 then cubicRoot else 1
private def ray (s : Finset (Fin 5)) (j : Fin 5) : ℂ := if j ∈ s then -cubicRoot else -cubicRoot^2

def chamberCoordinates (b : Bool) (s : Finset (Fin 5)) (t : BarySimplex 4) : Fin 6 → ℂ :=
  Fin.cons 1 (fun j => rot b j * ray s j * (realCoordinates (affine t) j : ℂ))

theorem chamber_coordinates (b : Bool) (s : Finset (Fin 5)) (t : BarySimplex 4) :
    dsOrderedChamber b s t = projPt (chamberCoordinates b s t) := dsOrderedChamber_rep b s t

theorem chamberCoordinates_succ (b : Bool) (s : Finset (Fin 5)) (t : BarySimplex 4) (j : Fin 5) :
    chamberCoordinates b s t j.succ = (if b = true ∧ j.succ = 5 then cubicRoot else 1) *
      (if j ∈ s then -cubicRoot else -cubicRoot^2) * (realCoordinates (affine t) j : ℂ) := rfl

theorem chamber_supported (b : Bool) (s : Finset (Fin 5)) (t : BarySimplex 4) :
    dsOrderedChamber b s t ∈ cubic := by
  rw [chamber_coordinates]
  refine ⟨_, fun he => one_ne_zero (congrFun he 0),rfl,?_⟩
  have hz := primitive_cubicRoot.pow_eq_one
  have hz₂ : (cubicRoot^2)^3 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hz,one_pow]
  have hw (j : Fin 5) : rot b j ^ 3 = 1 := by unfold rot; split <;> simp [hz]
  have hp (j : Fin 5) : ray s j ^ 3 = -1 := by
    unfold ray
    split
    · linear_combination -hz
    · linear_combination -hz₂
  have he : ∑ j, (realCoordinates (affine t) j : ℂ)^3 = 1 := by
    exact_mod_cast realCoordinates_cubic (affine t)
  rw [Fin.sum_univ_succ]
  simp [chamberCoordinates,mul_pow,hw,hp,Finset.sum_neg_distrib,he]

/-- Alternating sum of the ordered chambers after an affine map of simplices. -/
def sheets (b : Bool) {k : ℕ} (f : Fin (k+1) → Fin 5) : Chain k (HSpace 5) :=
  ∑ s : Finset (Fin 5), Finsupp.single (vertexPull (dsOrderedChamber b s) f) ((-1 : ℚ)^s.card)

private theorem sheets_supported (b : Bool) {k : ℕ} (f : Fin (k+1) → Fin 5) : ChainIn cubic (sheets b f) := by
  apply (chainsIn cubic k).sum_mem
  intro s _
  have h : ∀ t, vertexPull (dsOrderedChamber b s) f t ∈ cubic := fun t =>
    chamber_supported b s (_root_.stdSimplex.map f t)
  simpa only [unitChain,Finsupp.smul_single,smul_eq_mul,mul_one] using
    (chainsIn cubic k).smul_mem ((-1 : ℚ)^s.card) (unitChain_in _ h)

private def toggle (i : Fin 5) (s : Finset (Fin 5)) := if i ∈ s then s.erase i else insert i s

private theorem toggle_at_zero (b : Bool) (i : Fin 5) (s : Finset (Fin 5)) (t : BarySimplex 4) (hi : t.val i = 0) :
    dsOrderedChamber b (toggle i s) t = dsOrderedChamber b s t := by
  rw [chamber_coordinates,chamber_coordinates]
  apply congrArg projPt
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    by_cases hj : j = i
    · subst j
      simp [chamberCoordinates,realCoordinates,numerators,bary_affine,hi]
    · by_cases hs : i ∈ s <;> simp [chamberCoordinates,ray,toggle,hs,hj]

private theorem miss (b : Bool) {k : ℕ} (f : Fin (k+1) → Fin 5) (i : Fin 5) (hi : ∀ j, f j ≠ i) :
    sheets b f = 0 := by
  unfold sheets
  refine Finset.sum_involution (fun s _ => toggle i s) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro s _
    have e : vertexPull (dsOrderedChamber b (toggle i s)) f = vertexPull (dsOrderedChamber b s) f := by
      ext t : 1
      apply toggle_at_zero
      change (FunOnFinite.linearMap ℝ ℝ f t.val) i = 0
      simp [FunOnFinite.linearMap_apply_apply,hi]
    rw [e,← Finsupp.single_add]
    have hc : (-1 : ℚ)^s.card + (-1 : ℚ)^(toggle i s).card = 0 := by
      by_cases hs : i ∈ s
      · have ht := Finset.card_erase_add_one hs
        simp only [toggle,if_pos hs]
        nth_rw 1 [← ht]
        rw [pow_succ]; ring
      · simp [toggle,hs,pow_succ]
    rw [hc,Finsupp.single_zero]
  · intro s _ _ he
    by_cases hi : i ∈ s <;> simpa [toggle,hi] using congrArg (i ∈ ·) he
  · intro s _
    by_cases hi : i ∈ s <;> simp [toggle,hi]

private theorem sheets_boundary (b : Bool) (f : Fin 6 → Fin 5) :
    boundary 4 (sheets b f) = ∑ i : Fin 6, ((-1 : ℚ)^i.val) • sheets b (f ∘ i.succAbove) := by
  simp only [sheets,map_sum,boundary_single,Finset.smul_sum,Finsupp.smul_single,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s _
  rw [simplexFace_eq_vertexPull,vertexPull_comp,mul_comm]

private abbrev p0 : Fin 5 → Fin 5 := ![0,1,2,3,4]
private abbrev p1 : Fin 5 → Fin 5 := ![1,0,2,3,4]
private abbrev p2 : Fin 5 → Fin 5 := ![1,2,0,3,4]
private abbrev p3 : Fin 5 → Fin 5 := ![2,1,0,3,4]
private abbrev w0 : Fin 6 → Fin 5 := ![0,1,0,2,3,4]
private abbrev w1 : Fin 6 → Fin 5 := ![1,0,2,0,3,4]
private abbrev w2 : Fin 6 → Fin 5 := ![1,2,1,0,3,4]

private theorem boundary0 (b : Bool) : boundary 4 (sheets b w0) = sheets b p0 + sheets b p1 := by
  rw [sheets_boundary,Fin.sum_univ_six]
  rw [show (w0 ∘ (0 : Fin 6).succAbove) = p1 by decide]
  rw [miss b (w0 ∘ (1 : Fin 6).succAbove) 1 (by decide)]
  rw [show (w0 ∘ (2 : Fin 6).succAbove) = p0 by decide]
  rw [miss b (w0 ∘ (3 : Fin 6).succAbove) 2 (by decide)]
  rw [miss b (w0 ∘ (4 : Fin 6).succAbove) 3 (by decide)]
  rw [miss b (w0 ∘ (5 : Fin 6).succAbove) 4 (by decide)]
  norm_num
  abel

private theorem boundary1 (b : Bool) : boundary 4 (sheets b w1) = -sheets b p1 - sheets b p2 := by
  rw [sheets_boundary,Fin.sum_univ_six]
  rw [miss b (w1 ∘ (0 : Fin 6).succAbove) 1 (by decide)]
  rw [show (w1 ∘ (1 : Fin 6).succAbove) = p2 by decide]
  rw [miss b (w1 ∘ (2 : Fin 6).succAbove) 2 (by decide)]
  rw [show (w1 ∘ (3 : Fin 6).succAbove) = p1 by decide]
  rw [miss b (w1 ∘ (4 : Fin 6).succAbove) 3 (by decide)]
  rw [miss b (w1 ∘ (5 : Fin 6).succAbove) 4 (by decide)]
  norm_num
  abel

private theorem boundary2 (b : Bool) : boundary 4 (sheets b w2) = sheets b p2 + sheets b p3 := by
  rw [sheets_boundary,Fin.sum_univ_six]
  rw [show (w2 ∘ (0 : Fin 6).succAbove) = p3 by decide]
  rw [miss b (w2 ∘ (1 : Fin 6).succAbove) 2 (by decide)]
  rw [show (w2 ∘ (2 : Fin 6).succAbove) = p2 by decide]
  rw [miss b (w2 ∘ (3 : Fin 6).succAbove) 0 (by decide)]
  rw [miss b (w2 ∘ (4 : Fin 6).succAbove) 3 (by decide)]
  rw [miss b (w2 ∘ (5 : Fin 6).succAbove) 4 (by decide)]
  norm_num
  abel

/-- The boundary is the sum of the original chain and its reorientation
by the transposition of barycentric vertices 0 and 2. -/
theorem swap_bounds (b : Bool) : ∃ c : Chain 5 (HSpace 5), ChainIn cubic c ∧
    boundary 4 c = sheets b (id : Fin 5 → Fin 5) + sheets b barySwap := by
  refine ⟨sheets b w0 + sheets b w1 + sheets b w2, (chainsIn cubic 5).add_mem
    ((chainsIn cubic 5).add_mem (sheets_supported b w0) (sheets_supported b w1)) (sheets_supported b w2), ?_⟩
  rw [map_add,map_add,boundary0,boundary1,boundary2,
    show (id : Fin 5 → Fin 5) = p0 by decide,show (barySwap : Fin 5 → Fin 5) = p3 by decide]
  abel

end
end OMA.FermatFourfold.Pham.SecondSwap
