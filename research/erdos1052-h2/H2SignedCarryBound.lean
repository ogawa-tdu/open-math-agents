import H2SignedDivisorCarry

/-! Size estimates for the normalized signed carries of a divisor of a dyadic row. -/
namespace Erdos1052SignedCarryBound

private theorem coefficients {X Y s C f T : ℤ}
    (hx : 19 ≤ X) (hs : s=1 ∨ s= -1) (hc : 1 ≤ C) (hf : 1 ≤ f)
    (half : 2*f ≤ C*X) (carry : X*T = f^2-s*C) (row : Y = C*f-T) (nt : T≠0) :
    C*f ≤ 3*Y ∧ f ≤ 3*Y ∧ C ≤ 3*Y ∧ X ≤ f^2+C := by
  have sc : -C ≤ s*C ∧ s*C ≤ C := by
    rcases hs with rfl | rfl <;> constructor <;> nlinarith
  have fX : 6 ≤ f*X := by
    nlinarith only [hx,mul_nonneg (show 0 ≤ f-1 by omega) (show 0 ≤ X by omega)]
  have big := mul_le_mul_of_nonneg_right fX (show 0 ≤ C by omega)
  have sq := mul_le_mul_of_nonneg_right half (show 0 ≤ f by omega)
  have rel : Y*X = C*f*X - f^2 + s*C := by
    rw [row]
    linear_combination -carry
  have cfX : C*f*X ≤ (3*Y)*X := by nlinarith only [sq,big,sc.1,rel]
  have cf : C*f ≤ 3*Y := by
    by_contra! bad
    exact (not_lt_of_ge cfX) (mul_lt_mul_of_pos_right bad (by omega : 0 < X))
  have ff : f ≤ C*f := by
    nlinarith only [mul_nonneg (show 0 ≤ C-1 by omega) (show 0 ≤ f by omega)]
  have cc : C ≤ C*f := by
    nlinarith only [mul_nonneg (show 0 ≤ C by omega) (show 0 ≤ f-1 by omega)]
  refine ⟨cf,ff.trans cf,cc.trans cf,?_⟩
  by_cases pos : 0 < T
  · nlinarith only [mul_nonneg (show 0 ≤ X by omega) (show 0 ≤ T-1 by omega),carry,sc.1]
  · nlinarith only [mul_nonneg (show 0 ≤ X by omega) (show 0 ≤ -T-1 by omega),
      carry,sc.2,sq_nonneg f]

private theorem square_size {X Y C f : ℤ} (hy : 1 ≤ Y) (hf : 1 ≤ f)
    (ff : f ≤ 3*Y) (cc : C ≤ 3*Y) (xx : X ≤ f^2+C) : X ≤ 12*Y^2 := by
  nlinarith only [xx,cc,mul_nonneg (show 0 ≤ 3*Y-f by omega) (show 0 ≤ 3*Y+f by omega),
    mul_nonneg (show 0 ≤ Y by omega) (show 0 ≤ Y-1 by omega)]

private theorem no_equal {q c g k : ℕ} (qp : q.Prime) (qc : ¬q∣c) (q2 : ¬q∣2)
    (dyadic : ∃ h : ℕ, g = 2^h) : q*k ≠ c*g := by
  obtain ⟨h,rfl⟩ := dyadic
  intro eq
  have d : q ∣ c * 2^h := ⟨k,eq.symm⟩
  exact q2 (qp.dvd_of_dvd_pow ((qp.dvd_mul.mp d).resolve_left qc))

theorem seven_bound {z g k : ℕ} {s C f T : ℤ}
    (hz : 19 ≤ z) (hk : 0 < k) (dyadic : ∃ h : ℕ, g = 2^h) (hk3 : 3*k ≤ g)
    (hs : s=1 ∨ s= -1) (hc : 1 ≤ C) (hf : 1 ≤ f)
    (half : 2*f ≤ C*(z:ℤ)^k) (carry : (z:ℤ)^k*T = f^2-s*C)
    (row : (z:ℤ)^(g-3*k) = C*f-T) (nt : T≠0) : 7*k < 2*g := by
  have z1 : 1 ≤ (z:ℤ) := by omega
  have xz : (z:ℤ) ≤ (z:ℤ)^k := by
    simpa only [pow_one] using (pow_le_pow_right₀ z1 (by omega : 1 ≤ k))
  have hx : 19 ≤ (z:ℤ)^k := by omega
  let Y := (z:ℤ)^(g-3*k)
  have hy : 1 ≤ Y := one_le_pow₀ z1
  obtain ⟨_,ff,cc,xx⟩ := coefficients hx hs hc hf half carry row nt
  have lim : (z:ℤ)^k ≤ 12*Y^2 := square_size hy hf ff cc xx
  have ne : 7*k ≠ 2*g := no_equal (by decide) (by decide) (by decide) dyadic
  by_contra! bad
  have exp : (g-3*k)*2+1 ≤ k := by omega
  have sep : (z:ℤ)*Y^2 ≤ (z:ℤ)^k := by
    calc
      _ = (z:ℤ)^((g-3*k)*2+1) := by
        dsimp only [Y]
        rw [pow_succ (z:ℤ) ((g-3*k)*2),pow_mul (z:ℤ) (g-3*k) 2]
        ring
      _ ≤ _ := pow_le_pow_right₀ z1 exp
  nlinarith only [lim,sep,mul_nonneg (show 0 ≤ (z:ℤ)-19 by omega) (sq_nonneg Y),
    mul_pos (by omega : 0 < Y) (by omega : 0 < Y)]

private theorem high_nonzero {z g k : ℕ} {s C f T : ℤ}
    (hz : 19 ≤ z) (zp : z.Prime) (hs : s=1 ∨ s= -1) (hc : 1 ≤ C) (hf : 1 ≤ f)
    (carry : (z:ℤ)^k*T = f^2-s*C) (row : (z:ℤ)^(g-3*k) = C*f-T)
    (nz : ¬ (z:ℤ)∣C) : T^2-s*C^3 ≠ 0 := by
  let X := (z:ℤ)^k
  let j := g-3*k
  let Y := (z:ℤ)^j
  have z1 : 1 ≤ (z:ℤ) := by omega
  have hx : 1 ≤ X := one_le_pow₀ z1
  have hy : 1 ≤ Y := one_le_pow₀ z1
  have cpos : 0 < C := by omega
  change X*T = f^2-s*C at carry
  change Y = C*f-T at row
  intro eq
  rcases hs with rfl | rfl
  swap
  · nlinarith [show 0<C^3 by positivity, sq_nonneg T]
  have same : T^2=C^3 := by linarith
  have cone : C=1 := by
    by_contra neq
    have cn : (C.toNat:ℤ)=C := by omega
    let p := C.toNat.minFac
    have pp : p.Prime := Nat.minFac_prime (by omega : C.toNat≠1)
    have pd : (p:ℤ)∣C := by
      rw [← cn]
      exact_mod_cast (Nat.minFac_dvd C.toNat)
    have pi : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp pp
    have ps : (p:ℤ)∣T^2 := by
      rw [same]
      exact pd.trans (dvd_pow_self C (by decide : 3≠0))
    have py : (p:ℤ)∣Y := by
      rw [row]
      exact dvd_sub (pd.trans (dvd_mul_right C f)) (pi.dvd_of_dvd_pow ps)
    have pz : (p:ℤ)∣(z:ℤ) := pi.dvd_of_dvd_pow (show (p:ℤ)∣(z:ℤ)^j from py)
    have ez : p=z := (Nat.prime_dvd_prime_iff_eq pp zp).mp (by exact_mod_cast pz)
    exact nz (ez ▸ pd)
  subst C
  have product : (T-1)*(T+1)=0 := by nlinarith only [same]
  have tone : T=1 := by
    rcases mul_eq_zero.mp product with l | r
    · omega
    · have neg : T= -1 := by omega
      rw [neg] at carry
      nlinarith only [carry,hx,mul_nonneg (show 0≤f-1 by omega) (show 0≤f+1 by omega)]
  rw [tone] at carry row
  have fh : f=Y+1 := by linarith
  have xx : X=Y^2+2*Y := by rw [fh] at carry; nlinarith only [carry]
  have cur : Y^2 < X := by nlinarith only [xx,hy]
  have step : 2*j+1 ≤ k := by
    by_contra! neg
    have le := pow_le_pow_right₀ z1 (by omega : k ≤ j*2)
    rw [pow_mul] at le
    exact cur.not_ge le
  have zyx : (z:ℤ)*Y^2 ≤ X := by
    calc
      _ = (z:ℤ)^(j*2+1) := by
        dsimp only [Y]
        rw [pow_succ (z:ℤ) (j*2),pow_mul (z:ℤ) j 2]
        ring
      _ ≤ _ := pow_le_pow_right₀ z1 (by omega)
  nlinarith only [zyx,xx,mul_nonneg (show 0≤(z:ℤ)-4 by omega) (sq_nonneg Y),
    mul_nonneg (show 0≤Y by omega) (show 0≤Y-1 by omega),hy]

private theorem sq_mono {a b : ℤ} (ha : 0≤a) (h : a≤b) : a^2≤b^2 := by
  nlinarith only [mul_nonneg (show 0≤b-a by omega) (show 0≤b+a by omega)]

private theorem high_small {X Y s C f T : ℤ}
    (hx : 19 ≤ X) (hy : 1 ≤ Y) (hs : s=1 ∨ s= -1) (hc : 1 ≤ C) (hf : 1 ≤ f)
    (half : 2*f ≤ C*X) (carry : X*T = f^2-s*C) (row : Y = C*f-T) (nt : T≠0)
    (sep : 4096*Y^3 ≤ X^2) : T^2+C^3 < Y := by
  have xpos : 0 < X := by omega
  have ypos : 0 < Y := by omega
  have cpos : 0 < C := by omega
  have fpos : 0 < f := by omega
  obtain ⟨cf,ff,cc,xx⟩ := coefficients hx hs hc hf half carry row nt
  have thick : 6*Y ≤ X := by
    by_contra! lt
    have sh := sq_mono (by omega : 0≤X) lt.le
    nlinarith only [sh,sep,mul_nonneg (show 0≤Y-1 by omega) (sq_nonneg Y),
      mul_pos (by omega : 0<Y) (by omega : 0<Y)]
  have low : X ≤ 2*f^2 := by omega
  have c2 : C^2*X ≤ 18*Y^2 := by
    have sc := mul_le_mul_of_nonneg_left low (sq_nonneg C)
    have sf := sq_mono (show 0≤C*f by positivity) cf
    nlinarith only [sc,sf]
  have c4 : C^4*X^2 ≤ 324*Y^4 := by
    have up := sq_mono (show 0≤C^2*X by positivity) c2
    nlinarith only [up]
  have fup := square_size hy hf ff cc (le_refl (f^2+C))
  have t0 : (X*T)^2 ≤ (f^2+C)^2 := by
    rw [carry]
    rcases hs with rfl|rfl <;> nlinarith [mul_nonneg (sq_nonneg f) (show 0≤C by omega)]
  have tq : X^2*T^2 ≤ 144*Y^4 := by
    have up := sq_mono (show 0≤f^2+C by positivity) fup
    nlinarith only [up,t0]
  have cc34 : C^3 ≤ C^4 := by
    nlinarith only [mul_nonneg (show 0≤C^3 by positivity) (show 0≤C-1 by omega)]
  have t := mul_le_mul_of_nonneg_right cc34 (sq_nonneg X)
  have all : (T^2+C^3)*X^2 ≤ 468*Y^4 := by nlinarith only [t,tq,c4]
  have ss := mul_le_mul_of_nonneg_left sep (show 0≤T^2+C^3 by positivity)
  by_contra! big
  have b := mul_le_mul_of_nonneg_right big (show 0≤4096*Y^3 by positivity)
  nlinarith only [all,ss,b,show 0<Y^4 by positivity]

theorem eleven_bound {z g k : ℕ} {s C f T : ℤ}
    (hz : 4096 < z) (hk : 0 < k) (dyadic : ∃ h : ℕ, g = 2^h) (hk3 : 3*k < g)
    (hs : s=1 ∨ s= -1) (hc : 1 ≤ C) (hf : 1 ≤ f)
    (half : 2*f ≤ C*(z:ℤ)^k) (carry : (z:ℤ)^k*T = f^2-s*C)
    (row : (z:ℤ)^(g-3*k) = C*f-T) (nt : T≠0) (zp : z.Prime) (nz : ¬(z:ℤ)∣C) :
    11*k < 3*g := by
  let j := g-3*k
  let Y := (z:ℤ)^j
  let X := (z:ℤ)^k
  have z1 : 1 ≤ (z:ℤ) := by omega
  have xz : (z:ℤ) ≤ X := by
    simpa only [pow_one] using (pow_le_pow_right₀ z1 (by omega : 1 ≤ k))
  have hy : 1 ≤ Y := one_le_pow₀ z1
  have hx : 19 ≤ X := by omega
  have ypos : 0 < Y := by omega
  have cpos : 0 < C := by omega
  have ne : 11*k ≠ 3*g := no_equal (by decide) (by decide) (by decide) dyadic
  by_contra! bad
  have ex : j*3+1 ≤ k*2 := by dsimp [j]; omega
  have step : (z:ℤ)*Y^3 ≤ X^2 := by
    calc
      _ = (z:ℤ)^(j*3+1) := by
        dsimp only [Y]
        rw [pow_succ (z:ℤ) (j*3),pow_mul (z:ℤ) j 3]
        ring
      _ ≤ (z:ℤ)^(k*2) := pow_le_pow_right₀ z1 ex
      _ = _ := pow_mul _ _ _
  have sep : 4096*Y^3 ≤ X^2 := by
    nlinarith only [step,mul_nonneg (show 0≤(z:ℤ)-4096 by omega) (show 0≤Y^3 by positivity)]
  have small := high_small hx hy hs hc hf half carry row nt sep
  have hh : T^2-s*C^3 ≠ 0 := high_nonzero (by omega : 19≤z) zp hs hc hf carry row nz
  have jk : j ≤ k := by omega
  have yx : Y ∣ X := by
    refine ⟨(z:ℤ)^(k-j),?_⟩
    dsimp [X,Y]
    rw [← pow_add]
    congr 1
    omega
  have high : T^2-s*C^3 = C^2*X*T-Y^2-2*Y*T := by
    change Y = C*f-T at row
    rw [row]
    linear_combination -(C^2)*carry
  have div : Y ∣ T^2-s*C^3 := by
    obtain ⟨m,hm⟩ := yx
    refine ⟨C^2*m*T-Y-2*T,?_⟩
    rw [high, hm]
    ring
  obtain ⟨m,hm⟩ := div
  have mn : m ≠ 0 := by rintro rfl; simp at hm; exact hh hm
  have bound : -(T^2+C^3) ≤ T^2-s*C^3 ∧ T^2-s*C^3 ≤ T^2+C^3 := by
    rcases hs with rfl|rfl <;> constructor <;> nlinarith [sq_nonneg T,show 0≤C^3 by positivity]
  by_cases pos : 0<m
  · nlinarith only [hm,bound.2,small,mul_nonneg (show 0≤Y by omega) (show 0≤m-1 by omega)]
  · nlinarith only [hm,bound.1,small,mul_nonneg (show 0≤Y by omega) (show 0≤-m-1 by omega)]

open Erdos1052SignedDivisorCarry

/-- The bound is uniform for actual divisors and both signs. The exponent k
is specified by the exact divisibility of U-s by the prime power. -/
theorem signed_divisor_seven {z g k h U V : ℕ} {s : ℤ}
    (zp : z.Prime) (hz : 19 ≤ z) (hg : g = 2^h) (hk : 0 < k)
    (hs : s=1 ∨ s= -1) (hu : 3 ≤ U) (oddU : U%2=1) (hv : 0 < V)
    (row : 2*U*V=z^g+1) (d0 : (z:ℤ)^k ∣ (U:ℤ)-s)
    (d1 : ¬(z:ℤ)^(k+1) ∣ (U:ℤ)-s) : 7*k < 2*g := by
  obtain ⟨d,_,_⟩ := divisor_carries zp hz hg hk hs hu oddU hv row d0 d1
  exact seven_bound hz hk ⟨h,hg⟩ d.gap.le hs d.C_pos d.f_pos d.twice_f_le
    d.carry_eq d.remainder_eq d.T_ne

theorem signed_divisor_eleven {z g k h U V : ℕ} {s : ℤ}
    (zp : z.Prime) (hz : 4096 < z) (hg : g = 2^h) (hk : 0 < k)
    (hs : s=1 ∨ s= -1) (hu : 3 ≤ U) (oddU : U%2=1) (hv : 0 < V)
    (row : 2*U*V=z^g+1) (d0 : (z:ℤ)^k ∣ (U:ℤ)-s)
    (d1 : ¬(z:ℤ)^(k+1) ∣ (U:ℤ)-s) : 11*k < 3*g := by
  obtain ⟨d,_,_⟩ := divisor_carries zp (by omega) hg hk hs hu oddU hv row d0 d1
  exact eleven_bound hz hk ⟨h,hg⟩ d.gap hs d.C_pos d.f_pos d.twice_f_le
    d.carry_eq d.remainder_eq d.T_ne zp d.C_unit

/-- When an actual direct divisor returns at least one copy, its supply
multiplicity is less than three elevenths of the seed exponent. -/
theorem donor_eleven {z g h U V : ℕ} (zp : z.Prime) (hz : 4096 < z) (hg : g = 2^h)
    (hu : 3 ≤ U) (oddU : U%2=1) (hv : 0 < V)
    (row : 2*U*V=z^g+1) (donor : z∣U+1) : 11*((U+1).factorization z) < 3*g := by
  obtain ⟨d,_,_⟩ := donor_carries zp (by omega) hg hu oddU hv row donor
  have hk := zp.factorization_pos_of_dvd (by omega : U+1≠0) donor
  exact eleven_bound hz hk ⟨h,hg⟩ d.gap (Or.inr rfl) d.C_pos d.f_pos d.twice_f_le
    d.carry_eq d.remainder_eq d.T_ne zp d.C_unit

#print axioms signed_divisor_seven
#print axioms signed_divisor_eleven
#print axioms donor_eleven

end Erdos1052SignedCarryBound
