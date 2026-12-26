import HPLBase

/-! Compare the actual singular Chern cocycle with the logarithmic atlas.
Use the fixed ambient edge frame at both ends of the comparison so its
contribution cancels in the difference of chart potentials. -/

noncomputable section
namespace OMA.HodgeKodaira
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgePD OMA.HodgeCut OMA.HodgeFourCycles OMA.HodgeBlocks
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)}
namespace StandardLog

open OMA.Chern (periodCoefficient logIncrement)

def proj (i : Fin (n+1)) : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i

def potential (i : Fin (n+1)) : Cochain n 1 := fun s => (chartPotential (proj i) s : ℂ)

def potential₀ (g : HSpace n → ℂ) : Cochain n 0 :=
  fun s => -(periodCoefficient (g (pointOf s) * OMA.Chern.period) : ℂ)

theorem face (hy : ProjAlg n Y) (i : Fin (n+1))
    (s : Simplex 2 (HSpace n)) (hi : ∀ t, s t ∈ Y ∩ chartOpen i) :
    cob (potential i) s = (hyperplane n s : ℂ) := by
  have ho : ∀ t, s t ∈ Y \ projectivized (proj i).ker := by
    intro t
    refine ⟨(hi t).1,?_⟩
    rintro ⟨z,hz,_,he⟩
    exact (projPt_mem_chartOpen i z).mp (he.symm ▸ (hi t).2) hz
  rw [hyperplane_exact_off (proj i) hy s ho,cob_faces,Fin.sum_univ_three]
  norm_num [potential,OMA.Chern.coboundaryOne]
  ring

theorem edge (hy : ProjAlg n Y) (i j : Fin (n+1))
    (s : Simplex 1 (HSpace n)) (h : ∀ t, s t ∈ Y ∩ chartOpen i)
    (g : HSpace n → ℂ) (hc : Continuous (fun t => g (s t)))
    (he : ∀ t, expZ (g (s t)) = ratio i j (s t)) :
    cob (potential₀ g) s = potential j s - potential i s := by
  have hp : OMA.Chern.Supported (OMA.ProjectorCells.points n) s := fun t => subset_projective hy (h t).1
  let F := OMA.Chern.ambientFrameSystem n s hp
  let v : Simplex 1 ℂ := ⟨fun t => g (s t) * OMA.Chern.period,hc.mul continuous_const⟩
  let w : Simplex 1 ℂ := ⟨fun t => Complex.exp (v t),v.continuous.cexp⟩
  let p (k : Fin (n+1)) : Simplex 1 ℂ :=
    ⟨fun t => F.vec t k,(continuous_apply k).comp F.vec.continuous⟩
  have hpot (k) : potential k s = -(periodCoefficient (logIncrement (p k)) : ℂ) := by
    rw [potential,chartPotential,dif_pos hp,Rat.cast_neg]
    rfl
  have hn (t) : F.vec t i ≠ 0 :=
    (projPt_mem_chartOpen _ _).mp ((F.projects t).symm ▸ (h t).2)
  have hm : p j = w * p i := by
    apply ContinuousMap.ext
    intro t
    change F.vec t j = expZ (g (s t)) * F.vec t i
    rw [he,← F.projects t,ratio_projPt,div_mul_cancel₀ _ (hn t)]
  rw [hpot j,hpot i,hm,OMA.Chern.logIncrement_mul w (p i)
    (fun t => Complex.exp_ne_zero _) hn,OMA.Chern.logIncrement_of_log w v (fun _ => rfl),
    map_add,map_sub,Rat.cast_add,Rat.cast_sub,cob_faces,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_mul,neg_mul,
    potential₀,pointOf,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_vertex,v]
  rw [show (0 : Fin 2).succAbove 0 = 1 by decide,show (1 : Fin 2).succAbove 0 = 0 by decide]
  ring

end StandardLog
end OMA.HodgeKodaira
