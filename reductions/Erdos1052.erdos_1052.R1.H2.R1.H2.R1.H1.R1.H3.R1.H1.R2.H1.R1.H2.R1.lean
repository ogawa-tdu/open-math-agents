import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1

/-!
Reduce the repeated-3967 branch of Erdős 1052 to a finite classification and two
families of individual bounds. H1 classifies the three repeated odd primes,
excludes 19867, and restricts the prime w congruent to 1 modulo 3 to 125 explicit
values. The second and third hypotheses allow one bound per w for each of the
two cases for the other prime z. A maximum over the explicit finite list gives
the uniform bound required by the parent. No bound on all exponents is claimed.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2^(padicValNat 2 n)+1 ∧ z%3=2) ∧ ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) →
    (¬ 991 ∣ n) → 3967 ∈ S → 2 ≤ S.card → S.card ≤ 4 →
    (∀ z ∈ S, z≠3967 → 7756 ≤ z ∧ (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z)) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    S.card=3 ∧ (¬ 19867 ∣ n) ∧ ∃ z w : ℕ, w ∈ ([15319,15349,15391,15619,15661,15991,16249,16519,16651,16729,17029,17449,17491,17659,17761,17839,18121,18439,18451,18661,18679,18859,18979,19141,19489,19609,20089,20611,20641,20809,21031,21169,21589,21601,21661,21859,22051,22111,22129,22531,22741,23011,23071,23509,23581,23761,23899,23929,24061,24169,24391,24631,24799,24841,24979,25189,25411,25579,25609,25621,25741,25819,26029,26041,26119,26161,26431,26479,26539,26701,27211,27259,27361,27529,27751,27961,28051,28099,28219,28351,28549,28621,28729,29209,29221,29611,29641,29671,30109,30319,30529,30649,30781,30829,30859,31069,31699,31771,31891,32119,32191,32359,32719,32749,32779,32839,33181,33301,33871,34261,34501,34939,35149,35311,35911,36241,36571,37591,37861,38281,39679,40351,40591,41491,44089] : List ℕ) ∧
    S={3967,w,z} ∧ z.Prime ∧ w.Prime ∧ 15292≤z ∧ 15292≤w ∧ z≠w ∧ z%3=2 ∧ w%3=1 ∧
    z ∣ 2^(padicValNat 2 n)+1 ∧ Even (n.factorization z) ∧ (2*w-1).Prime ∧ n.factorization (2*w-1)=1

def H2 : Prop := ∀ w ∈ ([15319,15349,15391,15619,15661,15991,16249,16519,16651,16729,17029,17449,17491,17659,17761,17839,18121,18439,18451,18661,18679,18859,18979,19141,19489,19609,20089,20611,20641,20809,21031,21169,21589,21601,21661,21859,22051,22111,22129,22531,22741,23011,23071,23509,23581,23761,23899,23929,24061,24169,24391,24631,24799,24841,24979,25189,25411,25579,25609,25621,25741,25819,26029,26041,26119,26161,26431,26479,26539,26701,27211,27259,27361,27529,27751,27961,28051,28099,28219,28351,28549,28621,28729,29209,29221,29611,29641,29671,30109,30319,30529,30649,30781,30829,30859,31069,31699,31771,31891,32119,32191,32359,32719,32749,32779,32839,33181,33301,33871,34261,34501,34939,35149,35311,35911,36241,36571,37591,37861,38281,39679,40351,40591,41491,44089] : List ℕ), ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 3967
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n/2^a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2∣n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
    4∣a → 3∣n → 5∣n → 7∣n → 19∣n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16∣a → a % 64 ≠ 32 →
    31∣n →
    (∀ q : ℕ, q.Prime → q ∣ n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) →
    607∣n → 223∣n → ¬ 433∣n → ¬ 991∣n → ¬ 1213∣n → ¬ 1783∣n →
    3967∣n →
    Odd e →
    ¬ 31∣e →
    (∀ d ∈ ({5,11,13,23,29,41,53} : Finset ℕ), ¬ d ∣ e) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1+q^n.factorization q) →
    3 ≤ e → 3967 ∈ S →
    2 ≤ S.card → S.card ≤ 4 →
    (∀ z ∈ S, z ≠ 3967 → 7756 ≤ z ∧
      (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z)) →
    (∀ d ∈ ({17,47,137,173,193,233,281,443,491} : Finset ℕ), ¬ d ∣ e) →
    (¬ 19867∣n) → ∀ z : ℕ, S={3967,w,z} → z%3=2 → z ∣ 2^a+1 → z = 65537 → a ≤ A

def H3 : Prop := ∀ w ∈ ([15319,15349,15391,15619,15661,15991,16249,16519,16651,16729,17029,17449,17491,17659,17761,17839,18121,18439,18451,18661,18679,18859,18979,19141,19489,19609,20089,20611,20641,20809,21031,21169,21589,21601,21661,21859,22051,22111,22129,22531,22741,23011,23071,23509,23581,23761,23899,23929,24061,24169,24391,24631,24799,24841,24979,25189,25411,25579,25609,25621,25741,25819,26029,26041,26119,26161,26431,26479,26539,26701,27211,27259,27361,27529,27751,27961,28051,28099,28219,28351,28549,28621,28729,29209,29221,29611,29641,29671,30109,30319,30529,30649,30781,30829,30859,31069,31699,31771,31891,32119,32191,32359,32719,32749,32779,32839,33181,33301,33871,34261,34501,34939,35149,35311,35911,36241,36571,37591,37861,38281,39679,40351,40591,41491,44089] : List ℕ), ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 3967
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n/2^a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2∣n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
    4∣a → 3∣n → 5∣n → 7∣n → 19∣n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16∣a → a % 64 ≠ 32 →
    31∣n →
    (∀ q : ℕ, q.Prime → q ∣ n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) →
    607∣n → 223∣n → ¬ 433∣n → ¬ 991∣n → ¬ 1213∣n → ¬ 1783∣n →
    3967∣n →
    Odd e →
    ¬ 31∣e →
    (∀ d ∈ ({5,11,13,23,29,41,53} : Finset ℕ), ¬ d ∣ e) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1+q^n.factorization q) →
    3 ≤ e → 3967 ∈ S →
    2 ≤ S.card → S.card ≤ 4 →
    (∀ z ∈ S, z ≠ 3967 → 7756 ≤ z ∧
      (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z)) →
    (∀ d ∈ ({17,47,137,173,193,233,281,443,491} : Finset ℕ), ¬ d ∣ e) →
    (¬ 19867∣n) → ∀ z : ℕ, S={3967,w,z} → z%3=2 → z ∣ 2^a+1 → z ≠ 65537 → a ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1.H2 := by
  classical
  intro hclass hF hOther
  let W : List ℕ := [15319,15349,15391,15619,15661,15991,16249,16519,16651,16729,17029,17449,17491,17659,17761,17839,18121,18439,18451,18661,18679,18859,18979,19141,19489,19609,20089,20611,20641,20809,21031,21169,21589,21601,21661,21859,22051,22111,22129,22531,22741,23011,23071,23509,23581,23761,23899,23929,24061,24169,24391,24631,24799,24841,24979,25189,25411,25579,25609,25621,25741,25819,26029,26041,26119,26161,26431,26479,26539,26701,27211,27259,27361,27529,27751,27961,28051,28099,28219,28351,28549,28621,28729,29209,29221,29611,29641,29671,30109,30319,30529,30649,30781,30829,30859,31069,31699,31771,31891,32119,32191,32359,32719,32749,32779,32839,33181,33301,33871,34261,34501,34939,35149,35311,35911,36241,36571,37591,37861,38281,39679,40351,40591,41491,44089]
  let bounds : ℕ → ℕ := fun w => if hw : w ∈ W then max (hF w hw).choose (hOther w hw).choose else 0
  refine ⟨W.toFinset.sup bounds, ?_⟩
  intro n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h607 h223
    h433 h991 h1213 h1783 h3967 ho h31e hexc h31source h3e hx hl hu hgap hnew
  obtain ⟨_,hno,z,w,hw,hset,hzp,hwp,hzlo,hwlo,hne,hzm,hwm,hseed,hze,hlp,hle⟩ :=
    hclass n hn S hS hadm hcap h3 h5 h7 h19 h31 h223 h607 hN h16 h64 hsmall
      h991 hx hl hu hgap h31source
  have hfin : w ∈ W.toFinset := List.mem_toFinset.mpr hw
  refine Nat.le_trans (m := bounds w) ?_ (Finset.le_sup (f := bounds) hfin)
  change padicValNat 2 n ≤ (if h : w ∈ W then max (hF w h).choose (hOther w h).choose else 0)
  rw [dif_pos (show w ∈ W from hw)]
  by_cases hz : z = 65537
  · exact ((hF w hw).choose_spec n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h607 h223 h433 h991 h1213 h1783 h3967 ho h31e hexc h31source h3e hx hl hu hgap hnew
      hno z hset hzm hseed hz).trans (le_max_left _ _)
  · exact ((hOther w hw).choose_spec n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h607 h223 h433 h991 h1213 h1783 h3967 ho h31e hexc h31source h3e hx hl hu hgap hnew
      hno z hset hzm hseed hz).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1
