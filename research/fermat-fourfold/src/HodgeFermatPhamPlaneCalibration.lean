import HodgeFermatIntegralPlaneClasses
import HodgeQuadraticDegree
import HodgeProjectiveLineQuotient

/-! A regular value for the explicit normalized symmetric-square cycle of CP².
The first of its three signed shuffles is the unique incident simplex. -/
namespace OMA.FermatFourfold.Pham.PlaneCalibration
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.SegreProducts
open OMA.SegreQuadratic OMA.ProjectiveLineCycle OMA.IntegralChains
noncomputable section
set_option maxRecDepth 4096

def parameter : BarySimplex 4 := ⟨![1/14,2/14,1/14,5/14,5/14], by
  intro i; fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_succ]⟩
def left : BarySimplex 2 := ⟨![1/14,2/14,11/14], by
  intro i; fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_succ]⟩
def right : BarySimplex 2 := ⟨![4/14,5/14,5/14], by
  intro i; fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_succ]⟩

def leftRoot : ℂ := ⟨-1,-10⟩
def rightRoot : ℂ := ⟨-1/4,-1/4⟩
def value := monicQuadratic (-(leftRoot+rightRoot)) (leftRoot*rightRoot)

@[local simp] private theorem lastEntry (a b c : ℝ) : ![a,b,c] (2 : Fin 3) = c := rfl

theorem triangle_roots : lineSimplex left = (rootPoint leftRoot).val ∧
    lineSimplex right = (rootPoint rightRoot).val := by
  have normalize (a : BarySimplex 2) (r : ℂ) (c : ℂ) (hc : c ≠ 0)
      (h : OMA.ProjectiveLineCycle.lift a = c • (![-r,1,0] : Fin 3 → ℂ)) :
      lineSimplex a = (rootPoint r).val := by
    change projPt (OMA.ProjectiveLineCycle.lift a) = projPt ![-r,1,0]
    rw [h,OMA.ProjectorCells.projector_scale _ hc]
  constructor
  · apply normalize left leftRoot (1/14) (by norm_num)
    funext i
    fin_cases i <;> apply Complex.ext <;>
      norm_num [OMA.ProjectiveLineCycle.lift,triangleMin,left,leftRoot,Complex.mul_re,Complex.mul_im]
  · apply normalize right rightRoot (4/14) (by norm_num)
    funext i
    fin_cases i <;> apply Complex.ext <;>
      norm_num [OMA.ProjectiveLineCycle.lift,triangleMin,right,rightRoot,Complex.mul_re,Complex.mul_im]

def xPath : Fin 3 → Fin 5 → Fin 3 := ![![0,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2]]
def yPath : Fin 3 → Fin 5 → Fin 3 := ![![0,0,0,1,2],![0,0,1,1,2],![0,0,1,2,2]]
private abbrev push (f : Fin 5 → Fin 3) (t : BarySimplex 4) := _root_.stdSimplex.map f t

private theorem push_coord (f : Fin 5 → Fin 3) (t : BarySimplex 4) (j : Fin 3) :
    (push f t).val j = ∑ i : Fin 5, if f i = j then t.val i else 0 := by
  simp [push,_root_.stdSimplex.map,FunOnFinite.linearMap_apply_apply,Finset.sum_filter,eq_comm]
  rfl

private theorem shuffle_weights (i : Fin 3) (t : BarySimplex 4) :
    (push (xPath i) t = left ∧ push (yPath i) t = right ∨
     push (xPath i) t = right ∧ push (yPath i) t = left) ↔
      i = 0 ∧ t = parameter := by
  have h (f : Fin 5 → Fin 3) {b : BarySimplex 2} (e : push f t = b) (j : Fin 3) :=
    (push_coord f t j).symm.trans (congrArg (fun u : BarySimplex 2 => u.val j) e)
  constructor
  · rintro (⟨hx,hy⟩ | ⟨hx,hy⟩) <;>
      obtain ⟨a,b,c,d⟩ := And.intro (h _ hx 0) (And.intro (h _ hx 1)
        (And.intro (h _ hy 0) (h _ hy 1))) <;>
      have e := h _ hy 2 <;> have hn := t.property.1 <;> fin_cases i <;>
      simp (config := {decide := true}) [xPath,yPath,left,right,Fin.sum_univ_succ] at a b c d e
    all_goals first
      | exact False.elim (by linarith [hn 0,hn 1,hn 2,hn 3,hn 4])
      | refine ⟨rfl,Subtype.ext ?_⟩
        funext j
        fin_cases j <;> simp [parameter] <;> linarith
  · rintro ⟨rfl,rfl⟩
    left
    constructor <;> apply Subtype.ext <;> funext j <;> rw [push_coord] <;>
      fin_cases j <;> norm_num (config := {decide := true})
        [xPath,yPath,parameter,left,right,Fin.sum_univ_succ]

private abbrev line := planeCoordinates {0,1}
private abbrev LS := {s : Simplex 2 (HSpace 2) // ∀ t, s t ∈ line}
private def factor : Bool → LS
  | true => ⟨lineSimplex,lineSimplex_mem⟩
  | false => ⟨ContinuousMap.const _ infinityPoint,fun _ => infinity_mem⟩

def referenceSimplex (b c : Bool) (i : Fin 3) : Simplex 4 projectorPlane :=
  imageSimplexOn ((⟨(Homeomorph.Set.univ projectorPlane).symm,
    (Homeomorph.Set.univ projectorPlane).symm.continuous⟩ :
      C(projectorPlane, (Set.univ : Set projectorPlane))).comp quadraticMap)
    (stair (factor b).val (factor c).val (xPath i) (yPath i)) (fun _ => ⟨(factor b).property _,(factor c).property _⟩)

private theorem factor_left (b : Bool) (t : BarySimplex 2) :
    (factor b).val t = (rootPoint leftRoot).val ↔ b = true ∧ t = left := by
  rw [← triangle_roots.1]
  have hm : 0 < triangleMin left := by norm_num [triangleMin,left]
  cases b
  · simp [factor]
    exact fun h => hm.ne' ((lineSimplex_eq_infinity_iff _).mp h.symm)
  · simp only [factor,true_and]
    exact ⟨fun e => ((lineSimplex_fiber_iff t left).mp e).resolve_right
      (fun h => hm.ne' h.2),fun e => congrArg _ e⟩

private theorem factor_right (b : Bool) (t : BarySimplex 2) :
    (factor b).val t = (rootPoint rightRoot).val ↔ b = true ∧ t = right := by
  rw [← triangle_roots.2]
  have hm : 0 < triangleMin right := by norm_num [triangleMin,right]
  cases b
  · simp [factor]
    exact fun h => hm.ne' ((lineSimplex_eq_infinity_iff _).mp h.symm)
  · simp only [factor,true_and]
    exact ⟨fun e => ((lineSimplex_fiber_iff t right).mp e).resolve_right
      (fun h => hm.ne' h.2),fun e => congrArg _ e⟩

theorem referenceSimplex_fiber (b c : Bool) (i : Fin 3) (t : BarySimplex 4) :
    referenceSimplex b c i t = value ↔ b = true ∧ c = true ∧ i = 0 ∧ t = parameter := by
  let z : ↥(line ×ˢ line) := ⟨((factor b).val (push (xPath i) t),(factor c).val (push (yPath i) t)),
    (factor b).property _,(factor c).property _⟩
  change z ∈ quadraticMap ⁻¹' {monicQuadratic (-(leftRoot+rightRoot)) (leftRoot*rightRoot)} ↔ _
  rw [quadratic_fiber_roots,Set.mem_insert_iff,Set.mem_singleton_iff]
  have eqroots (r s : ℂ) : z = orderedRoots r s ↔
      (factor b).val (push (xPath i) t) = (rootPoint r).val ∧
      (factor c).val (push (yPath i) t) = (rootPoint s).val :=
    ⟨fun e => ⟨congrArg (fun u : ↥(line ×ˢ line) => u.val.1) e,
      congrArg (fun u : ↥(line ×ˢ line) => u.val.2) e⟩,
      fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  rw [eqroots,eqroots,factor_left,factor_right,factor_right,factor_left,
    ← shuffle_weights i t]
  tauto

/-- At this regular value the normalized projective-plane chain has the
same relative representative as a single simplex with coefficient +1. -/
theorem reference_difference :
    ChainIn ({value}ᶜ : Set projectorPlane)
      (rat integralStandardPlaneChain - unitChain (referenceSimplex true true 0)) := by
  let half (b c : Bool) : ZChain 4 projectorPlane :=
    Finsupp.single (referenceSimplex b c 0) 1 - Finsupp.single (referenceSimplex b c 1) 1 +
      Finsupp.single (referenceSimplex b c 2) 1
  change ChainIn _ (rat (half true true - half false true - half true false + half false false) - _)
  have away (b c : Bool) (i : Fin 3) (h : ¬ (b = true ∧ c = true ∧ i = 0)) :
      unitChain (referenceSimplex b c i) ∈ chainsIn ({value}ᶜ : Set projectorPlane) 4 :=
    unitChain_in _ (fun t he => by
      obtain ⟨hb,hc,hi,_⟩ := (referenceSimplex_fiber b c i t).mp he
      exact h ⟨hb,hc,hi⟩)
  simp only [half,map_add,map_sub,rat_single,Int.cast_one,unitChain]
  abel_nf
  simp only [neg_one_zsmul]
  change _ ∈ chainsIn ({value}ᶜ : Set projectorPlane) 4
  repeat' first | apply Submodule.add_mem | apply Submodule.neg_mem |
    apply Submodule.sub_mem | exact away _ _ _ (by decide)

end
end OMA.FermatFourfold.Pham.PlaneCalibration
