import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum.Prime


/-! Signed carries for divisors of a dyadic row. All valuation hypotheses are
expressed as exact divisibility, avoiding a choice of valuation at zero. -/
namespace Erdos1052SignedDivisorCarry

set_option maxHeartbeats 3000000

structure Carries (z g k : ℕ) (s : ℤ) where
  A : ℤ
  B : ℤ
  C : ℤ
  f : ℤ
  T : ℤ
  sum_eq : A + B = C * (z : ℤ)^k
  product_eq : A * B + s * C = (z : ℤ)^(g - 2*k)
  smaller : f = min A B
  f_pos : 1 ≤ f
  C_pos : 1 ≤ C
  twice_f_le : 2*f ≤ C*(z : ℤ)^k
  gap : 3*k < g
  carry_eq : (z : ℤ)^k*T = f^2-s*C
  remainder_eq : (z : ℤ)^(g-3*k) = C*f-T
  T_ne : T ≠ 0
  C_unit : ¬ (z : ℤ) ∣ C

private theorem power_split (z : ℤ) {g k : ℕ} (hk : k ≤ g) :
    z^g = z^k * z^(g-k) := by
  rw [← pow_add]
  congr 1
  omega

private theorem no_three {h g k : ℕ} (hg : g = 2^h) : g ≠ 3*k := by
  intro he
  have hd : 3 ∣ (2:ℕ)^h := ⟨k, hg.symm.trans he⟩
  exact (by decide : ¬ 3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow hd)

/-- Extract both signed quotients and successive carries from an actual
odd divisor U>1. Its cofactor is V, so 2UV=z^g+1. -/
theorem divisor_carries {z g k h U V : ℕ} {s : ℤ}
    (zp : z.Prime) (zlarge : 19 ≤ z) (hg : g = 2^h) (hk : 0 < k)
    (ss : s = 1 ∨ s = -1) (u3 : 3 ≤ U) (uo : U % 2 = 1) (v1 : 0 < V)
    (row : 2*U*V = z^g+1)
    (div : (z : ℤ)^k ∣ (U : ℤ)-s)
    (exactVal : ¬ (z : ℤ)^(k+1) ∣ (U : ℤ)-s) :
    ∃ d : Carries z g k s,
      (U : ℤ)=d.A*(z : ℤ)^k+s ∧ 2*(V : ℤ)=d.B*(z : ℤ)^k+s := by
  let x := (z : ℤ)^k
  have z19 : (19 : ℤ) ≤ z := by exact_mod_cast zlarge
  have x19 : 19 ≤ x := by
    have p := pow_le_pow_right₀ (a := (z : ℤ)) (by omega : 1 ≤ (z : ℤ)) (show 1 ≤ k by omega)
    calc
      19 ≤ (z:ℤ) := z19
      _ ≤ x := by simpa [x] using p
  have ui : (3:ℤ) ≤ U := by exact_mod_cast u3
  have vi : (1:ℤ) ≤ V := by exact_mod_cast v1
  have hi : 2*(U:ℤ)*(V:ℤ) = (z:ℤ)^g+1 := by exact_mod_cast row
  have sb : -1 ≤ s ∧ s ≤ 1 := by rcases ss with rfl|rfl <;> omega
  obtain ⟨A, ha⟩ := div
  change (U:ℤ)-s = x*A at ha
  have ap : 1 ≤ A := by
    by_contra! hh
    have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x by omega) (show A ≤ 0 by omega)
    omega
  have kg : k < g := by
    by_contra! le
    have p : (z:ℤ)^g ≤ x := pow_le_pow_right₀ (by omega) le
    nlinarith [mul_nonneg (show 0 ≤ (U:ℤ) by omega) (show 0 ≤ (V:ℤ)-1 by omega),
      mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ A-1 by omega)]
  let q := (z:ℤ)^(g-k)
  have split : (z:ℤ)^g = x*q := power_split _ kg.le
  let B := s * (q - 2*(V:ℤ)*A)
  have hb : 2*(V:ℤ) = B*x+s := by
    dsimp [B]
    rcases ss with rfl|rfl
    · linear_combination hi + split - 2*(V:ℤ)*ha
    · linear_combination -hi - split + 2*(V:ℤ)*ha
  have bp : 1 ≤ B := by
    by_contra! hh
    have hn := mul_nonpos_of_nonpos_of_nonneg (show B ≤ 0 by omega) (show 0 ≤ x by omega)
    omega
  have oneBig : 2 ≤ A ∨ 2 ≤ B := by
    by_contra! hsmall
    have a1 : A=1 := by omega
    have b1 : B=1 := by omega
    rw [a1, mul_one] at ha
    rw [b1, one_mul] at hb
    have eq : U=2*V := by exact_mod_cast (show (U:ℤ)=2*(V:ℤ) by omega)
    omega
  have ue : (U:ℤ) = A*x+s := by rw [mul_comm A]; omega
  have pr : (A*x+s)*(B*x+s) = (z:ℤ)^g+1 := by
    rw [← ue, ← hb]
    linear_combination hi
  have k2g : 2*k < g := by
    by_contra! le
    have p := pow_le_pow_right₀ (a:=(z:ℤ)) (by omega : 1 ≤ (z:ℤ)) le
    have p2 : (z:ℤ)^g ≤ x*x := by simpa [two_mul, pow_add, x] using p
    have ax : x-1 ≤ A*x+s := by
      nlinarith [mul_nonneg (show 0 ≤ A-1 by omega) (show 0 ≤ x by omega)]
    have bx : x-1 ≤ B*x+s := by
      nlinarith [mul_nonneg (show 0 ≤ B-1 by omega) (show 0 ≤ x by omega)]
    rcases oneBig with aa|bb
    · have ax2 : 2*x-1 ≤ A*x+s := by
        nlinarith [mul_nonneg (show 0 ≤ A-2 by omega) (show 0 ≤ x by omega)]
      have p3 := mul_le_mul ax2 bx (by omega : 0 ≤ x-1) (by omega : 0 ≤ A*x+s)
      nlinarith [mul_nonneg (show 0 ≤ x-4 by omega) (show 0 ≤ x by omega)]
    · have bx2 : 2*x-1 ≤ B*x+s := by
        nlinarith [mul_nonneg (show 0 ≤ B-2 by omega) (show 0 ≤ x by omega)]
      have p3 := mul_le_mul ax bx2 (by omega : 0 ≤ 2*x-1) (by omega : 0 ≤ A*x+s)
      nlinarith [mul_nonneg (show 0 ≤ x-4 by omega) (show 0 ≤ x by omega)]
  let r := (z:ℤ)^(g-2*k)
  have split2 : (z:ℤ)^g = x*x*r := by
    simpa only [r, x, two_mul, pow_add] using power_split (z:ℤ) k2g.le
  let C := s*(r-A*B)
  have sum : A+B = C*x := by
    apply mul_left_cancel₀ (show x ≠ 0 by omega)
    dsimp [C]
    rcases ss with rfl|rfl
    · linear_combination pr + split2
    · linear_combination -pr - split2
  have prod : A*B+s*C = r := by
    dsimp [C]
    rcases ss with rfl|rfl <;> ring
  have cp : 1 ≤ C := by
    by_contra! hh
    have hn := mul_nonpos_of_nonpos_of_nonneg (show C ≤ 0 by omega) (show 0 ≤ x by omega)
    omega
  have k3g : 3*k < g := by
    have h3 : 3*k ≤ g := by
      by_contra! small
      have p := pow_le_pow_right₀ (a:=(z:ℤ)) (by omega : 1 ≤ (z:ℤ))
        (show g-2*k+1 ≤ k by omega)
      have rz : r*(z:ℤ) ≤ x := by simpa only [r, x, pow_succ] using p
      have rp : 0 ≤ r := by dsimp [r]; positivity
      have sc : -C ≤ s*C := by rcases ss with rfl|rfl <;> nlinarith
      have big := mul_nonneg (show 0 ≤ A-1 by omega) (show 0 ≤ B-1 by omega)
      have rr : x-2 ≤ 2*r := by
        nlinarith [mul_nonneg (show 0 ≤ C-1 by omega) (show 0 ≤ x-2 by omega)]
      nlinarith [mul_nonneg rp (show 0 ≤ (z:ℤ)-19 by omega)]
    have ne := no_three (k:=k) hg
    omega
  let y := (z:ℤ)^(g-3*k)
  have rx : r=x*y := by
    dsimp [r, x, y]
    rw [← pow_add]
    congr 1
    omega
  let f := min A B
  let T := C*f-y
  have complement : A*B = f*(C*x-f) := by
    rw [← sum]
    rcases le_total A B with ab|ba
    · simp [f, min_eq_left ab]
    · simp [f, min_eq_right ba, mul_comm]
  have carry : x*T=f^2-s*C := by
    dsimp [T]
    linear_combination -complement + prod + rx
  have yun : (z:ℤ) ∣ y := dvd_pow_self _ (show g-3*k≠0 by omega)
  have xun : (z:ℤ) ∣ x := dvd_pow_self _ (by omega : k≠0)
  have aun : ¬ (z:ℤ) ∣ A := by
    rintro ⟨a, aa⟩
    apply exactVal
    refine ⟨a, ?_⟩
    rw [ha, aa, pow_succ]
    dsimp [x]
    ring
  have bunit : ¬ (z:ℤ) ∣ B := by
    intro bdiv
    have all : (z:ℤ) ∣ A+B := by
      rw [sum]
      exact xun.trans (dvd_mul_left x C)
    exact aun (by simpa using dvd_sub all bdiv)
  have funit : ¬ (z:ℤ) ∣ f := by
    rcases le_total A B with ab|ba
    · simpa [f,min_eq_left ab] using aun
    · simpa [f,min_eq_right ba] using bunit
  have zpr : Prime (z:ℤ) := Nat.prime_iff_prime_int.mp zp
  have cunit : ¬ (z:ℤ) ∣ C := by
    intro cc
    have eq : f^2 = x*T+s*C := by omega
    have df : (z:ℤ) ∣ f^2 := by
      rw [eq]
      exact dvd_add (xun.trans (dvd_mul_right x T)) (cc.trans (dvd_mul_left C s))
    exact funit (zpr.dvd_of_dvd_pow df)
  have tn : T ≠ 0 := by
    intro tz
    have fpos : 1 ≤ f := le_min ap bp
    have f2 : f^2=s*C := by rw [tz, mul_zero] at carry; omega
    rcases ss with plus|minus
    · have cf : C=f^2 := by rw [plus,one_mul] at f2; omega
      have yf : y=f^3 := by
        change C*f-y=0 at tz
        rw [cf] at tz
        linear_combination -tz
      have yfdiv : (z:ℤ) ∣ f^3 := by rwa [← yf]
      exact funit (zpr.dvd_of_dvd_pow yfdiv)
    · rw [minus] at f2
      nlinarith [sq_nonneg f]
  refine ⟨⟨A,B,C,f,T,sum,prod,rfl,le_min ap bp,cp,?_,k3g,carry,?_,tn,cunit⟩,ue,hb⟩
  · have fa : f ≤ A := min_le_left _ _
    have fb : f ≤ B := min_le_right _ _
    change 2*f ≤ C*x
    rw [← sum]
    omega
  · dsimp [T,y]
    ring

/-- At the donor sign the natural-number factorization supplies the exact
k, including maximality. -/
theorem donor_carries {z g h U V : ℕ}
    (zp : z.Prime) (zlarge : 19 ≤ z) (hg : g = 2^h)
    (u3 : 3 ≤ U) (uo : U % 2 = 1) (v1 : 0 < V)
    (row : 2*U*V = z^g+1) (donor : z ∣ U+1) :
    ∃ d : Carries z g ((U+1).factorization z) (-1),
      (U:ℤ) = d.A*(z:ℤ)^((U+1).factorization z)-1 ∧
      2*(V:ℤ) = d.B*(z:ℤ)^((U+1).factorization z)-1 := by
  let k := (U+1).factorization z
  have hn : U+1 ≠ 0 := by omega
  have hk : 0 < k := zp.factorization_pos_of_dvd hn donor
  have d0 : z^k ∣ U+1 := (zp.pow_dvd_iff_le_factorization hn).mpr le_rfl
  have d1 : ¬ z^(k+1) ∣ U+1 := by
    intro hd
    have bad : k+1 ≤ k := (zp.pow_dvd_iff_le_factorization hn).mp hd
    omega
  have di : (z:ℤ)^k ∣ (U:ℤ)-(-1) := by
    rw [sub_neg_eq_add]
    exact_mod_cast d0
  have nd : ¬ (z:ℤ)^(k+1) ∣ (U:ℤ)-(-1) := by
    rw [sub_neg_eq_add]
    exact_mod_cast d1
  obtain ⟨w,hw⟩ := divisor_carries zp zlarge hg hk (Or.inr rfl) u3 uo v1 row di nd
  exact ⟨w, by simpa [sub_eq_add_neg] using hw⟩

end Erdos1052SignedDivisorCarry
