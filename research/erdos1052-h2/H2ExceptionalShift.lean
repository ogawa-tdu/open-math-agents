import H2RTerminalGap
import H2CofactorSieve

/-! Exponent constraints when the terminal quotient at 3967 takes its least value. -/
namespace Erdos1052H2Path
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2SeedForest

/-- With no extra factor in the terminal quotient, the endpoint prime retains
all of the exponent residue modulo 3968. -/
theorem exceptional_residue {e r : ℕ} (he : Odd e) (eq : 3967^e+1=3968*r) :
    r ≡ e [MOD 3968] := by
  obtain ⟨N,hN,res⟩ := R_geometric_cofactor he
  exact (Nat.eq_of_mul_eq_mul_left (by decide : 0<3968) (eq.symm.trans hN)) ▸ res

/-- Triples consist of the forbidden row divisor, an exponent period, and an excluded residue. -/
def exceptionalSmallSieve : Finset (ℕ × ℕ × ℕ) :=
  {(11,10,3),(19,18,5),(23,22,15),(47,46,17),(59,58,17),
   (71,70,33),(83,82,23),(103,102,59),(107,106,69),(139,46,21)}

private theorem sieve_certificates : ∀ t ∈ exceptionalSmallSieve,
    t.1.Prime ∧ t.1 ≠ 2 ∧ t.1 < 152 ∧ ¬ t.1 ∣ 3968 ∧
    3967 ^ t.2.1 ≡ 1 [MOD t.1] ∧ t.1 ∣ 3967^t.2.2+3969 := by
  decide +kernel

private theorem lift_sieve {p e m s r : ℕ} (pp : p.Prime) (base : ¬p ∣ 3968)
    (period : 3967^m ≡ 1 [MOD p]) (root : p ∣ 3967^s+3969)
    (eq : 3967^e+1=3968*r) (res : e%m=s) : p ∣ r+1 := by
  have exp : 3967^e ≡ 3967^s [MOD p] := by
    conv_lhs => rw [←Nat.mod_add_div e m,res,pow_add,pow_mul]
    simpa using (period.pow (e/m)).mul_left (3967^s)
  have dv := ((exp.add_right 3969).dvd_iff (dvd_refl p)).mpr root
  have full : 3967^e + 3969 = 3968*(r+1) := by omega
  rw [full] at dv
  exact (pp.dvd_mul.mp dv).resolve_left base

private theorem above_seven {r : ℕ} (hr : 607 < r) : r ∉ seven := by
  intro h; simp [seven] at h; omega

private theorem no_small_odd {n r : ℕ} (hc : n ∈ Erdos1052H2Audit.candidates)
    (rs : r ∈ simple n) (rl : 607 < r) : ∀ p, p.Prime → p ≠ 2 → p < 152 → ¬ p ∣ r+1 := by
  obtain ⟨perf,hSeven,_⟩ := candidate_data hc
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,small,_,_,_,_,_,_,_,_,_,_,only31,rlo,_⟩ := hc
  have out := above_seven rl
  obtain ⟨n3,n5,n7,n19,n31⟩ := saturated perf hSeven (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1<3) rlo)) only31 rs out
  intro p pp p2 pl d
  have pn := (Erdos1052H2Sieve.child_support perf rs pp p2 d).1
  rcases small p pp pn pl with h|h|h|h|h|h
  · exact p2 h
  · exact n3 (h ▸ d)
  · exact n5 (h ▸ d)
  · exact n7 (h ▸ d)
  · exact n19 (h ▸ d)
  · exact n31 (h ▸ d)

/-- Ten nontrivial exponent residues are excluded by small-prime support. The
31-supply exclusion gives one more residue independently of this table. -/
theorem exceptional_sieve {n e r : ℕ} (hc : n ∈ Erdos1052H2Audit.candidates)
    (rs : r ∈ simple n) (rl : 607 < r) (he : Odd e) (eq : 3967^e+1=3968*r) :
    (∀ t ∈ exceptionalSmallSieve, e % t.2.1 ≠ t.2.2) ∧ e%31 ≠ 30 := by
  have no := no_small_odd hc rs rl
  refine ⟨?_,?_⟩
  · intro t member bad
    obtain ⟨pp,p2,pl,base,period,root⟩ := sieve_certificates t member
    exact no _ pp p2 pl (lift_sieve pp base period root eq bad)
  · have m := (exceptional_residue he eq).of_dvd (by decide : 31 ∣ 3968)
    change r%31=e%31 at m
    have forbid := no 31 (by decide) (by decide) (by decide)
    omega

/-- Binary valuation of the increment of the exceptional endpoint is exactly
that of the exponent increment. The second exponent is written as e+h. -/
theorem exceptional_two_adic_increment {e h r s : ℕ} (hn : h ≠ 0) (ev : Even h)
    (start : 3967^e+1=3968*r) (finish : 3967^(e+h)+1=3968*s) :
    padicValNat 2 (s-r) = padicValNat 2 h := by
  have hpow : 1 < (3967:ℕ)^h := Nat.one_lt_pow hn (by decide)
  have diff : 3968*(s-r) = 3967^e*(3967^h-1) := by
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,←pow_add]
    omega
  have sn : s-r ≠ 0 := by
    intro bad
    rw [bad,Nat.mul_zero] at diff
    exact (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)) diff.symm
  have val := congrArg (padicValNat 2) diff
  rw [padicValNat.mul (by decide) sn,padicValNat.mul (pow_ne_zero _ (by decide)) (by omega),
    padicValNat.pow] at val
  have lte := padicValNat.pow_two_sub_one (by decide : 1 < 3967) (by decide) hn ev
  have a : padicValNat 2 3968=7 := by
    rw [show (3968:ℕ)=2^7*31 by decide,padicValNat.mul (by decide) (by decide),
      padicValNat.pow,padicValNat.self (by decide : 1<2),padicValNat.eq_zero_of_not_dvd (by decide : ¬2∣31)]
  have b : padicValNat 2 3966=1 := by
    rw [show (3966:ℕ)=2*1983 by decide,padicValNat.mul (by decide) (by decide),
      padicValNat.self (by decide : 1<2),padicValNat.eq_zero_of_not_dvd (by decide : ¬2∣1983)]
  have c : padicValNat 2 3967=0 := padicValNat.eq_zero_of_not_dvd (by decide)
  change padicValNat 2 (3967^h-1) + 1 = padicValNat 2 3968 + padicValNat 2 3966 + padicValNat 2 h at lte
  rw [a,c,Nat.mul_zero,Nat.zero_add] at val
  omega

private theorem exceptional_congruence_lt {e f r s k : ℕ} (lt : e < f) (he : Odd e) (hf : Odd f)
    (er : 3967^e+1=3968*r) (fs : 3967^f+1=3968*s) :
    r ≡ s [MOD 2^k] ↔ e ≡ f [MOD 2^k] := by
  have pl := Nat.pow_lt_pow_right (by decide : 1<3967) lt
  have rs : r < s := by omega
  have hfacts : f-e ≠ 0 ∧ Even (f-e) := by
    obtain ⟨u,hu⟩ := he
    obtain ⟨v,hv⟩ := hf
    exact ⟨by omega,v-u,by omega⟩
  have val := exceptional_two_adic_increment hfacts.1 hfacts.2 er
    (show 3967^(e+(f-e))+1=3968*s by rwa [Nat.add_sub_of_le lt.le])
  rw [Nat.modEq_iff_dvd' rs.le,Nat.modEq_iff_dvd' lt.le,
    padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt rs),padicValNat_dvd_iff_le hfacts.1,val]

/-- The odd-exponent index and the exceptional terminal determine each other's
residues modulo every power of 2. -/
theorem exceptional_congruence_iff {e f r s k : ℕ} (he : Odd e) (hf : Odd f)
    (er : 3967^e+1=3968*r) (fs : 3967^f+1=3968*s) :
    r ≡ s [MOD 2^k] ↔ e ≡ f [MOD 2^k] := by
  rcases lt_trichotomy e f with lt|eq|lt
  · exact exceptional_congruence_lt lt he hf er fs
  · subst f
    have sr := Nat.eq_of_mul_eq_mul_left (by decide : 0<3968) (fs.symm.trans er)
    rw [sr]
    exact ⟨fun _ => Nat.ModEq.rfl,fun _ => Nat.ModEq.rfl⟩
  · exact ⟨fun h => ((exceptional_congruence_lt lt hf he fs er).mp h.symm).symm,
      fun h => ((exceptional_congruence_lt lt hf he fs er).mpr h.symm).symm⟩

/-- The row's 2-adic valuation through level 13 is read directly from the
residue of e. The odd reference exponent 3967 works for all thirteen levels. -/
theorem exceptional_binary_cost {e r k : ℕ} (he : Odd e) (eq : 3967^e+1=3968*r)
    (bound : k ≤ 13) : 2^k ∣ r+1 ↔ e ≡ 3967 [MOD 2^k] := by
  let s : ℕ := (3967^3967+1)/3968
  have fs : 3967^3967+1=3968*s := by decide +kernel
  have sd : 2^13 ∣ s+1 := by decide +kernel
  have sk : 2^k ∣ s+1 := (pow_dvd_pow 2 bound).trans sd
  rw [← exceptional_congruence_iff (s := s) he (by decide : Odd (3967:ℕ)) eq fs]
  have zero := Nat.modEq_zero_iff_dvd.mpr sk
  constructor
  · intro d
    exact Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr d).trans zero.symm)
  · intro m
    exact Nat.modEq_zero_iff_dvd.mp ((m.add_right 1).trans zero)

private theorem exceptional_large {e r : ℕ} (el : 3 ≤ e) (eq : 3967^e+1=3968*r) :
    607 < r := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 3967) el
  norm_num1 at h
  omega

/-- The exceptional exponent tests use the terminal of the same actual path,
without any independent size assumption on the terminal or exponent. -/
theorem ActualCoefficients.exceptional_endpoint {n z q r L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 L cs c₀ d A J)
    (hc : n ∈ Erdos1052H2Audit.candidates) (qs : q ∈ simple n) (dmin : d=3968) :
    r ≡ n.factorization 3967 [MOD 3968] ∧
    (∀ t ∈ exceptionalSmallSieve, n.factorization 3967 % t.2.1 ≠ t.2.2) ∧
    n.factorization 3967 % 31 ≠ 30 ∧
    ∀ k ≤ 13, 2^k ∣ r+1 ↔ n.factorization 3967 ≡ 3967 [MOD 2^k] := by
  have data : Odd (n.factorization 3967) ∧ 3 ≤ n.factorization 3967 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,oddR,_,_,_,el,_⟩ := hc
    exact ⟨oddR,el⟩
  have eq := dmin ▸ cert.terminal_eq
  have s := exceptional_sieve hc (trace_cofactors qs cert.path).1 (exceptional_large data.2 eq) data.1 eq
  exact ⟨exceptional_residue data.1 eq,s.1,s.2,fun _ k => exceptional_binary_cost data.1 eq k⟩

end Erdos1052H2Path

#print axioms Erdos1052H2Path.exceptional_residue
#print axioms Erdos1052H2Path.exceptional_sieve
#print axioms Erdos1052H2Path.exceptional_two_adic_increment

#print axioms Erdos1052H2Path.exceptional_congruence_iff
#print axioms Erdos1052H2Path.exceptional_binary_cost

#print axioms Erdos1052H2Path.ActualCoefficients.exceptional_endpoint
