import Mathlib.Tactic

/-! Replacing every distinguished-prime label by one in a finite forest
of shifted odd primes. The classification is supplied as a congruence
condition on its vertices. -/
namespace Erdos1052SeedForest

inductive Forest where
  | unit
  | join (l r : Forest)
  | node (excess multiplicity : ℕ) (children : Forest)

namespace Forest
def value (x : ℕ) : Forest → ℕ
  | unit => 1
  | join l r => value x l * value x r
  | node c k l => (c+2) * x^k * value x l - 1

def degree : Forest → ℕ
  | unit => 0
  | join l r => l.degree + r.degree
  | node _ k l => k + l.degree

theorem value_pos (x : ℕ) (hx : 1≤x) (s : Forest) : 1≤value x s := by
  induction s with
  | unit => rfl
  | join l r hl hr => exact one_le_mul_of_one_le_of_one_le hl hr
  | node c k l hl =>
    have h := Nat.one_le_pow k x hx
    have hm := Nat.mul_le_mul (show 2 ≤ c+2 by omega) h
    have hn := Nat.mul_le_mul hm hl
    simp only [value]; omega

theorem contract (s : Forest) (z : ℕ) (hz : 1≤z) :
    value 1 s * z^s.degree ≤ value z s := by
  induction s with
  | unit => simp [value,degree]
  | join l r hl hr =>
    simpa only [value,degree,pow_add,mul_mul_mul_comm] using
      (Nat.mul_le_mul hl hr)
  | node c k l hl =>
    have hp := value_pos 1 (by decide) l
    have hv : 1 ≤ (c+2)*value 1 l := by nlinarith
    have h1 := Nat.sub_add_cancel hv
    have hpower : 1≤z^k*z^l.degree := one_le_mul_of_one_le_of_one_le
       (Nat.one_le_pow _ _ hz) (Nat.one_le_pow _ _ hz)
    have hm := Nat.mul_le_mul_left ((c+2)*z^k) hl
    simp only [value,degree,one_pow,mul_one,pow_add]
    have h2 := congrArg (fun v : ℕ => v*(z^k*z^l.degree)) h1
    have bridge : (((c+2)*value 1 l-1)*(z^k*z^l.degree))+1 ≤ (c+2)*z^k*value z l := by
      nlinarith only [h2,hm,hpower]
    omega

theorem mod_contract (s : Forest) (z : ℕ) (hz : 2≤z) :
    value z s ≡ value 1 s [MOD z-1] := by
  have hbase : z ≡ 1 [MOD z-1] := by
    change z % (z-1) = 1 % (z-1)
    exact (congrArg (fun n : ℕ => n%(z-1)) (show z=(z-1)+1 by omega)).trans (Nat.add_mod_left _ _)
  induction s with
  | unit => rfl
  | join l r hl hr => exact hl.mul hr
  | node c k l hl =>
    have hcon := ((Nat.ModEq.refl (c+2)).mul (hbase.pow k)).mul hl
    have hp := value_pos z (by omega) l
    have hp1 := value_pos 1 (by decide) l
    have hk := Nat.one_le_pow k z (by omega)
    simp only [value]
    apply Nat.ModEq.sub _ _ hcon (Nat.ModEq.refl 1)
    · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by omega) hk) hp
    · simpa using (one_le_mul_of_one_le_of_one_le (show 1≤c+2 by omega) hp1)

def compatible (z : ℕ) : Forest → Prop
  | unit => True
  | join l r => compatible z l ∧ compatible z r
  | node c k l => compatible z l ∧
      (value 1 (.node c k l)=1 → value z (.node c k l)%3=1)

theorem one_degree_even (s : Forest) (z : ℕ) (hz : z%3=2)
    (h : compatible z s) (one : value 1 s=1) :
    value z s % 3=1 ∧ Even s.degree := by
  induction s with
  | unit => exact ⟨rfl,Even.zero⟩
  | join l r hl hr =>
    change value 1 l * value 1 r=1 at one
    have pl := value_pos 1 (by decide) l
    have pr := value_pos 1 (by decide) r
    have ol : value 1 l=1 := by nlinarith
    have orr : value 1 r=1 := by nlinarith
    obtain ⟨ml,el⟩ := hl h.1 ol
    obtain ⟨mr,er⟩ := hr h.2 orr
    exact ⟨by change (value z l*value z r)%3=1; rw [Nat.mul_mod,ml,mr],el.add er⟩
  | node c k l hl =>
    have pos := value_pos 1 (by decide) l
    have hnode := h.2 one
    simp only [value,one_pow,mul_one] at one
    have hprod : (c+2)*value 1 l=2 := by omega
    have hc : c=0 := by nlinarith
    have ol : value 1 l=1 := by rw [hc] at hprod; omega
    obtain ⟨ml,el⟩ := hl h.1 ol
    refine ⟨hnode, ?_⟩
    have ek : Even k := by
      by_contra hnot
      obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp hnot
      have hval : z^k%3=2 := by
        have mz : z ≡ 2 [MOD 3] := hz
        have zpower := mz.pow k
        change z^k%3=2^k%3 at zpower
        rw [zpower,hj,pow_succ,pow_mul]
        have four : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
        have hh := (four.pow j).mul_right 2
        simpa [Nat.ModEq] using hh
      have hz' : 1≤z := by omega
      have hp := value_pos z hz' l
      have hk := Nat.one_le_pow k z hz'
      have hu : 1 ≤ (c+2)*z^k*value z l := by
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by omega) hk) hp
      have hadd := Nat.sub_add_cancel hu
      have m := congrArg (fun n : ℕ => n%3) hadd
      change ((c+2)*z^k*value z l-1)%3=1 at hnode
      rw [Nat.add_mod,hnode] at m
      have m2 : (c+2)*z^k*value z l ≡ 2*2*1 [MOD 3] :=
        (((show c+2 ≡ 2 [MOD 3] by rw [hc]).mul (show z^k ≡ 2 [MOD 3] from hval)).mul
          (show value z l ≡ 1 [MOD 3] from ml))
      change ((c+2)*z^k*value z l)%3=1 at m2
      omega
    exact ek.add el

theorem outside_two (s : Forest) (z d g : ℕ)
    (hz : 5≤z) (zg : z%3=2) (hg : 2≤g) (eg : Even g)
    (hd : 2≤d) (bound : s.degree≤g) (h : compatible z s)
    (eqn : d*value z s=z^g+1) : s.degree+2≤g := by
  have hp := value_pos 1 (by decide) s
  have factor := Nat.mul_le_mul_left d (contract s z (by omega))
  rw [eqn] at factor
  have unit : 2 ≤ d*value 1 s := by nlinarith
  by_contra! near
  by_cases equal : s.degree=g
  · rw [equal] at factor
    have hlarge : 1<z^g := one_lt_pow₀ (by omega) (by omega)
    nlinarith
  · have hdeg : g=s.degree+1 := by omega
    have hlarge : 1<z^s.degree := one_lt_pow₀ (by omega) (by omega)
    rw [hdeg,pow_succ] at factor
    have top : d*value 1 s≤z := by
      by_contra! v
      have hbad := Nat.mul_le_mul_right (z^s.degree) v
      nlinarith
    have mz := mod_contract s z (by omega)
    have zmod : z ≡ 1 [MOD z-1] := by
      change z%(z-1)=1%(z-1)
      exact (congrArg (fun n : ℕ => n%(z-1)) (show z=(z-1)+1 by omega)).trans (Nat.add_mod_left _ _)
    have m := (Nat.ModEq.refl d).mul mz
    rw [eqn] at m
    have mp : z^g+1 ≡ 2 [MOD z-1] := by simpa using (zmod.pow g).add_right 1
    have md := m.symm.trans mp
    have gap := Nat.ModEq.sub unit (show 2≤2 by decide) md (Nat.ModEq.refl 2)
    have closed := Nat.ModEq.eq_of_lt_of_lt gap (by omega) (by omega)
    have ev2 : d*value 1 s=2 := by omega
    have o : value 1 s=1 := by nlinarith
    obtain ⟨_,ev⟩ := one_degree_even s z zg h o
    obtain ⟨j,hj⟩ := ev
    obtain ⟨i,hi⟩ := eg
    omega

/-- The size equation itself bounds the formal degree. In applications no
separate theorem counting global occurrences is needed for this estimate. -/
theorem degree_lt (s : Forest) (z d g : ℕ) (hz : 2≤z) (hg : 1≤g)
    (hd : 2≤d) (eqn : d*value z s=z^g+1) : s.degree<g := by
  have hp := value_pos 1 (by decide) s
  have unit : 2≤d*value 1 s := by nlinarith
  have factor := Nat.mul_le_mul_left d (contract s z (by omega))
  rw [eqn] at factor
  have strong := Nat.mul_le_mul_right (z^s.degree) unit
  by_contra! large
  have powers := Nat.pow_le_pow_right (by omega : 0<z) large
  have one : 1<z^g := one_lt_pow₀ (by omega) (by omega)
  nlinarith

theorem outside_two_of_value (s : Forest) (z d g : ℕ)
    (hz : 5≤z) (zg : z%3=2) (hg : 2≤g) (eg : Even g) (hd : 2≤d)
    (h : compatible z s) (eqn : d*value z s=z^g+1) : s.degree+2≤g :=
  outside_two s z d g hz zg hg eg hd
    (degree_lt s z d g (by omega) (by omega) hd eqn).le h eqn

/-- Separately useful when all internal exponents share a divisor.
Replacing the variable by a power of z then divides the degree. -/
theorem outside_two_of_nonflat (s : Forest) (y d g : ℕ) (hy : 3≤y)
    (hg : 2≤g) (hd : 2≤d) (nonflat : 2<d*value 1 s)
    (eqn : d*value y s=y^g+1) : s.degree+2≤g := by
  have lt := degree_lt s y d g (by omega) (by omega) hd eqn
  by_contra! one
  have step : g=s.degree+1 := by omega
  have hlarge : 1<y^s.degree := one_lt_pow₀ (by omega) (by omega)
  have factor := Nat.mul_le_mul_left d (contract s y (by omega))
  rw [eqn,step,pow_succ] at factor
  have top : d*value 1 s≤y := by
    by_contra! bad
    have hbad := Nat.mul_le_mul_right (y^s.degree) bad
    nlinarith
  have base : y ≡ 1 [MOD y-1] := by
    change y%(y-1)=1%(y-1)
    exact (congrArg (fun n : ℕ => n%(y-1)) (show y=(y-1)+1 by omega)).trans (Nat.add_mod_left _ _)
  have eqmod := (Nat.ModEq.refl d).mul (mod_contract s y (by omega))
  rw [eqn] at eqmod
  have two : y^g+1 ≡ 2 [MOD y-1] := by simpa using (base.pow g).add_right 1
  have gap := Nat.ModEq.sub (by omega : 2≤d*value 1 s) (by decide : 2≤2)
    (eqmod.symm.trans two) (Nat.ModEq.refl 2)
  have zero := Nat.ModEq.eq_of_lt_of_lt gap (by omega) (by omega)
  omega

end Forest
end Erdos1052SeedForest
#print axioms Erdos1052SeedForest.Forest.contract
#print axioms Erdos1052SeedForest.Forest.mod_contract
#print axioms Erdos1052SeedForest.Forest.one_degree_even
#print axioms Erdos1052SeedForest.Forest.outside_two

#print axioms Erdos1052SeedForest.Forest.degree_lt
#print axioms Erdos1052SeedForest.Forest.outside_two_of_value
#print axioms Erdos1052SeedForest.Forest.outside_two_of_nonflat
