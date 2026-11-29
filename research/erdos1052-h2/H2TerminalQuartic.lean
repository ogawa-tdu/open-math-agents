import H2TerminalNorm
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.NormNum.LegendreSymbol

namespace Erdos1052H2Path

private theorem fermat_mod_seven (t : ℕ) :
    2^(2^t)%7=2 ∨ 2^(2^t)%7=4 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ (2:ℕ) t,pow_mul, Nat.pow_mod]
    rcases ih with h|h <;> rw [h] <;> decide

private theorem odd_power_of_fourth_root {K : Type*} [Field K] {x : K} {e : ℕ}
    (he : Odd e) (h4 : x^4=1) (h : x^e = -1) : x = -1 := by
  obtain ⟨j,hj⟩ := he
  have hh : x^(2*e)=1 := by rw [Nat.mul_comm,pow_mul,h]; norm_num
  have h2 : x^2=1 := by
    rw [show 2*e=4*j+2 by omega,pow_add,pow_mul,h4,one_pow,one_mul] at hh
    exact hh
  rwa [hj,pow_succ,pow_mul,h2,one_pow,one_mul] at h

/-- The prime Fermat seed is 3 or 5 mod 7, hence 63 is a nonsquare. -/
theorem fermat_nonsquare_63 {a z : ℕ} (zp : z.Prime) (hz : z=2^a+1)
    (lo : 3967<z) : @legendreSym z ⟨zp⟩ 63 = -1 := by
  let : Fact z.Prime := ⟨zp⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have anz : a ≠ 0 := by rintro rfl; norm_num at hz; omega
  obtain ⟨t,atwo⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2) anz (hz ▸ zp)
  have hmod : z%7=3 ∨ z%7=5 := by
    have h := fermat_mod_seven t
    rw [hz,atwo,Nat.add_mod]
    rcases h with h|h <;> rw [h] <;> decide
  have al : 2≤a := by
    by_contra! hh
    interval_cases a <;> norm_num at hz <;> omega
  have four := Nat.pow_dvd_pow (a:=2) al
  change 4 ∣ 2^a at four
  have reci := legendreSym.quadratic_reciprocity_one_mod_four (p:=z) (q:=7)
    (by omega) (by decide)
  rw [legendreSym.mod 7 (z:ℤ)] at reci
  change legendreSym 7 ((z:ℤ)%7) = legendreSym z 7 at reci
  have ch7 : legendreSym z 7 = -1 := by
    rcases hmod with h|h
    · have h' : (z:ℤ)%7=3 := by exact_mod_cast h
      rw [h'] at reci
      exact reci.symm.trans (by norm_num)
    · have h' : (z:ℤ)%7=5 := by exact_mod_cast h
      rw [h'] at reci
      exact reci.symm.trans (by norm_num)
  have nz : ((3:ℤ):ZMod z) ≠ 0 := by
    intro bad
    have dv : z ∣ 3 := (ZMod.natCast_eq_zero_iff 3 z).mp (by exact_mod_cast bad)
    have := Nat.le_of_dvd (by decide : 0<3) dv
    omega
  rw [show (63:ℤ) = 3^2*7 by decide,legendreSym.mul,legendreSym.sq_one' z nz,ch7]
  norm_num

/-- The rational quartic character of 3967 must be -1 at the prime seed. -/
theorem direct_3968_quartic {z a e r : ℕ} (zp : z.Prime) (hz : z=2^a+1)
    (lo : 3967<z) (he : Odd e) (term : 3967^e+1=3968*r) (div : z ∣ r+1) :
    (3967:ZMod z)^((z-1)/4) = -1 := by
  let : Fact z.Prime := ⟨zp⟩
  have al : 3 ≤ a := by
    by_contra! hh
    interval_cases a <;> norm_num at hz <;> omega
  have eight := Nat.pow_dvd_pow (a:=2) al
  change 8 ∣ 2^a at eight
  let k := (z-1)/4
  have evenk : Even k := by exact ⟨(z-1)/8,by dsimp [k]; omega⟩
  have h4k : k*4 = z-1 := by dsimp [k]; omega
  have h2k : 2*k = z/2 := by dsimp [k]; omega
  have nonzero : (3967:ZMod z) ≠ 0 := by
    intro bad
    have dv : z ∣ 3967 := (ZMod.natCast_eq_zero_iff 3967 z).mp (by exact_mod_cast bad)
    exact (Nat.not_le_of_lt lo) (Nat.le_of_dvd (by decide) dv)
  have teq : (3967:ZMod z)^e + 1 = 3968*(r:ZMod z) := by
    have te := congrArg (fun x : ℕ => (x : ZMod z)) term
    push_cast at te
    exact te
  have rzero := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at rzero
  have relation : (3967:ZMod z)^e = -(63:ZMod z)^2 := by linear_combination teq + 3968*rzero
  have eu := legendreSym.eq_pow z 63
  rw [fermat_nonsquare_63 zp hz lo] at eu
  push_cast at eu
  apply odd_power_of_fourth_root he (x := (3967:ZMod z)^k)
  · rw [←pow_mul,h4k,ZMod.pow_card_sub_one_eq_one nonzero]
  · rw [←pow_mul, Nat.mul_comm,pow_mul,relation,evenk.neg_pow,←pow_mul,h2k]
    exact eu.symm

set_option maxHeartbeats 800000 in
theorem ActualCoefficients.direct_3968_quartic {n z q r L c₀ d A J : ℕ}
    (cert : ActualCoefficients n z q r 3967 L [] c₀ d A J)
    (hc : n ∈ Erdos1052H2Audit.candidates) (zp : z.Prime) (z2 : z ≠ 2)
    (zsq : z^2∣n) (zm : z%3=2) (hz : z=2^n.factorization 2+1) (hd : d=3968) :
    (3967:ZMod z)^((z-1)/4) = -1 := by
  obtain ⟨_,_,S,sup,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,oddR,_,_,_,_,_,_,_,gap,_⟩ := hc
  have zl := (gap z ((sup z).mpr ⟨zp,z2,zsq⟩) (by rintro rfl; norm_num at zm)).1
  have qr : q=r := by
    have path := cert.path
    cases path
    rfl
  have term := cert.terminal_eq
  rw [hd] at term
  have dv : z ∣ q+1 := ⟨c₀,cert.initial_eq.trans (Nat.mul_comm _ _)⟩
  rw [qr] at dv
  exact Erdos1052H2Path.direct_3968_quartic zp hz
    (lt_of_lt_of_le (by decide : 3967 < 7756) zl) oddR term dv

end Erdos1052H2Path

#print axioms Erdos1052H2Path.ActualCoefficients.direct_3968_quartic
