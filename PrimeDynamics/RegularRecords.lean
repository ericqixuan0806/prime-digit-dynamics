import PrimeDynamics.RecordBoundaries

open Nat

namespace PrimeDynamics

def regularSeven (p : ℕ) : Prop :=
  (lastDigit p=3 ∨ lastDigit p=9) ∧ 7 ∣ 9*p+lastDigit p

/-- All prime states of a maximal run with at least five pure edges obey
    the same modulo-seven condition, including its first and last prime. -/
theorem regular_in_long_run {p n : ℕ} (hp : p.Prime) (large : 11 ≤ p) (long : 5 ≤ n)
    (units : ∀ i < n, cofactor p i=1) (j : ℕ) (hj : j ≤ n) : regularSeven (state p j) := by
  have path (i : ℕ) (hi : i ≤ n) : state p i = pureRun p i :=
    (actual_pure_prefix hp i (fun a ha => units a (by omega))).1
  have high : 3<state p 2 := by
    rw [path 2 (by omega)]
    exact (show 3<p by omega).trans_le (seed_le_pureRun p 2)
  have no17 : ¬ (lastDigit p=1 ∨ lastDigit p=7) := by
    intro bad
    have impossible := pure_ascent_forces_three hp large bad (units 0 (by omega)) high
    rw [units 1 (by omega)] at impossible
    exact (by decide : ¬3 ∣ 1) impossible
  have notdiv (a : ℕ) (ha : 1<a) (before : a<p) : p%a ≠ 0 := by
    intro hz
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr hz) with h | h <;> omega
  have odd := notdiv 2 (by decide) (by omega)
  have five := notdiv 5 (by decide) (by omega)
  have allowed : lastDigit p=3 ∨ lastDigit p=9 := by unfold lastDigit at *; omega
  have digit : lastDigit p%7 ≠ 0 := by rcases allowed with a | a <;> rw [a] <;> decide
  have fixed := six_pure_primes_fixed (show 7<p by omega) digit (fun i hi =>
    path i (by omega) ▸ iterate_prime hp i)
  unfold regularSeven
  rw [path j hj,pureRun_digit]
  have shift := pureRun_scaled_shift p 0 j
  simp only [Nat.zero_add] at shift
  exact ⟨allowed,shift ▸ dvd_mul_of_dvd_right fixed (10^j)⟩

theorem fixed_digit_transport {x y u : ℕ} (edge : u*y=digitExtend x)
    (start : 7 ∣ 9*x+lastDigit x) (finish : 7 ∣ 9*y+lastDigit y) :
    u*lastDigit y ≡ lastDigit x [MOD 7] := by
  have hs := (dvd_mul_of_dvd_right start 10).modEq_zero_nat
  have hf := (dvd_mul_of_dvd_right finish u).modEq_zero_nat
  unfold digitExtend at edge
  calc
    _ ≡ 10*(9*x+lastDigit x)+u*lastDigit y [MOD 7] := by
      simpa only [zero_add] using (hs.add_right (u*lastDigit y)).symm
    _ = u*(9*y+lastDigit y)+lastDigit x := by nlinarith only [edge]
    _ ≡ _ [MOD 7] := by simpa only [zero_add] using hf.add_right (lastDigit x)

theorem regular_word_digit {p : ℕ} (hp : p.Prime) (n : ℕ)
    (regular : ∀ i ≤ n, regularSeven (state p i)) :
    M p n * lastDigit (state p n) ≡ lastDigit p [MOD 7] := by
  induction n with
  | zero => change 1*lastDigit p ≡ lastDigit p [MOD 7]; rw [one_mul]
  | succ n ih =>
    have edge := fixed_digit_transport (step_factor hp n) (regular n (by omega)).2 (regular (n+1) le_rfl).2
    rw [M,Nat.mul_assoc]
    exact (edge.mul_left (M p n)).trans (ih (fun i hi => regular i (by omega)))

theorem ten_mod_seven_period (t : ℕ) : 10^t ≡ 10^(t%6) [MOD 7] := by
  calc
    _ = 10^(t%6) * (10^6)^(t/6) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ ≡ _ [MOD 7] := by
      simpa using (((by decide : 10^6 ≡ 1 [MOD 7]).pow (t/6)).mul_left (10^(t%6)))

/-- First forced multiple of seven along hypothetical pure extensions after
    a 9-to-3 record of excess three; the residue 4 admits no endpoint. -/
def sevenExitTime (r : Fin 6) : ℕ := ([4,2,3,5,0,1] : List ℕ)[r.val]?.getD 0

theorem three_exit_table : ∀ (r : Fin 6) (y : Fin 7),
    ((10^r.val+3)*(9*y.val+3))%7 = (10^r.val*3)%7 →
    r.val ≠ 4 ∧ (10^(sevenExitTime r)*(9*y.val+3))%7=3 ∧
      (∀ j : Fin 6, j.val < sevenExitTime r → (10^j.val*(9*y.val+3))%7 ≠ 3) := by decide

private theorem low_residue_table : ∀ (r : Fin 6) (e x y : Fin 10),
    (e.val=1 ∨ e.val=3 ∨ e.val=7 ∨ e.val=9) → (x.val=3 ∨ x.val=9) → (y.val=3 ∨ y.val=9) →
    (e.val*y.val)%10=x.val → ((10^r.val+e.val)*y.val)%7=x.val%7 →
    e.val=7 ∧ x.val=3 ∧ y.val=9 ∧ r.val=5 := by decide

/-- On an actual word with only regular states, the two digit transports
    leave just one low positive excess and one duration class. -/
theorem small_regular_record {p t e : ℕ} (hp : p.Prime) (positive : 0<t)
    (excess : M p t=10^t+e) (low : e=1 ∨ e=3 ∨ e=7 ∨ e=9)
    (regular : ∀ i ≤ t, regularSeven (state p i)) :
    e=7 ∧ lastDigit p=3 ∧ lastDigit (state p t)=9 ∧ t%6=5 := by
  have x := (regular 0 (by omega)).1
  change lastDigit p=3 ∨ lastDigit p=9 at x
  have y := (regular t le_rfl).1
  have dig := product_last_digit hp t
  rw [excess,Nat.add_mul] at dig
  have powdiv : 10 ∣ 10^t := dvd_pow_self _ (by omega)
  have ten := (dvd_mul_of_dvd_left powdiv (state p t)).modEq_zero_nat.add_right (e * state p t)
  have ten' : (e*state p t)%10 = lastDigit p := by
    change (10^t*state p t+e*state p t)%10 = (0+e*state p t)%10 at ten
    simpa using ten.symm.trans dig
  have seven := regular_word_digit hp t regular
  rw [excess] at seven
  have mod7 := (((ten_mod_seven_period t).add_right e).mul_right (lastDigit (state p t))).symm.trans seven
  apply low_residue_table ⟨t%6,Nat.mod_lt _ (by decide)⟩ ⟨e,by omega⟩
    ⟨lastDigit p,Nat.mod_lt _ (by decide)⟩ ⟨lastDigit (state p t),Nat.mod_lt _ (by decide)⟩ low x y
  · simpa [lastDigit,Nat.mul_mod] using ten'
  · exact mod7

/-- At least one of two low-excess actual words joined without a digit change
    contains a prime outside the long-run residue classes. -/
theorem two_small_records_not_regular {x y t s e f : ℕ} (hx : x.Prime) (hy : y.Prime)
    (ht : 0<t) (hs : 0<s) (first : M x t=10^t+e) (second : M y s=10^s+f)
    (low : e=1 ∨ e=3 ∨ e=7 ∨ e=9) (low' : f=1 ∨ f=3 ∨ f=7 ∨ f=9)
    (bridge : lastDigit (state x t)=lastDigit y) :
    ¬ ((∀ i ≤ t, regularSeven (state x i)) ∧ (∀ i ≤ s, regularSeven (state y i))) := by
  rintro ⟨r₁,r₂⟩
  have a := (small_regular_record hx ht first low r₁).2.2.1
  have b := (small_regular_record hy hs second low' r₂).2.1
  omega

/-- Two neighboring genuine descents of excess three and seven with just
    one division each. Their short duration matters in the long-run theorem. -/
theorem short_mixed_record_example : Nat.Prime 64556519 ∧ T 64556519=645565199 ∧
    T 645565199=62676233 ∧ T 62676233=626762333 ∧ T 626762333=58575919 := by
  exact ⟨Certificate.primeOK_sound (by rfl),Certificate.edgeOK_sound (fs := [645565199]) (by rfl),
    Certificate.edgeOK_sound (fs := [103,62676233]) (by rfl),
    Certificate.edgeOK_sound (fs := [626762333]) (by rfl),
    Certificate.edgeOK_sound (fs := [107,58575919]) (by rfl)⟩

/-- First cofactor candidates for a two-division descent from a seven-ending
    prime. The hypotheses are the inequalities and residues supplied by the two runs. -/
theorem seven_head_cofactor_candidates {u d : ℕ} (cap : u ≤ 100) (three : 3 ∣ u)
    (seven : ¬7 ∣ u) (eleven : ¬11 ∣ u) (longDigit : d=3 ∨ d=9)
    (transport : (u*d)%10=7) : u=3 ∨ u=9 ∨ u=39 ∨ u=69 ∨ u=93 := by
  rcases longDigit with rfl | rfl <;> omega


/-- Eliminate the shared endpoint between a pure-final 9-to-3 record of
    excess 3 and a subsequent division at the second extension of this endpoint. -/
theorem mixed_two_step_residue {A z y q : ℕ}
    (first : (A+3)*(9*y+3) = A*(9*z+12)) (hit : q ∣ 100*y+33) :
    100*A*(9*z+12) ≡ 3*(A+3) [MOD q] := by
  have zero := ((dvd_mul_of_dvd_right hit (9*(A+3))).modEq_zero_nat).add_right (3*(A+3))
  calc
    _ = 100*((A+3)*(9*y+3)) := by rw [first]; ring
    _ = 9*(A+3)*(100*y+33)+3*(A+3) := by ring
    _ ≡ _ [MOD q] := by simpa using zero

theorem six_orders_exclude_780 {s : ℕ}
    (possible : s%16=1 ∨ s%28=6 ∨ s%21=14 ∨ s%13=3 ∨ s%33=20 ∨ s%35=34) :
    ¬780 ∣ s := by
  rintro ⟨m,rfl⟩
  omega


/-- The six pairs of second-step prime and duration class surviving both records. -/
def mixedSecondLength (q s : ℕ) : Bool :=
  (q == 17 && s%16 == 1) || (q == 29 && s%28 == 6) ||
  (q == 43 && s%21 == 14) || (q == 53 && s%13 == 3) ||
  (q == 67 && s%33 == 20) || (q == 71 && s%35 == 34)

/-- Enumerate t and s modulo q-1. Fermat identifies the two inverse powers
    in B = 3*(1+3/10^t)/100-3. The first record has at least q-1 prime states. -/
def checkMixedSecondPrime (q : ℕ) : Bool :=
  if q < 11 ∨ ¬ q.Prime then true else
    let residues := List.range (q-1)
    let powers := residues.map fun j => 10^j%q
    let inv100 := 10^(q-3)%q
    let compatible := residues.any fun i =>
      let invA := 10^(q-1-i)%q
      let B := (3*(1+3*invA)*inv100+q-3)%q
      i%(Nat.gcd 6 (q-1)) == 2%(Nat.gcd 6 (q-1)) &&
        powers.all (fun h => h*B%q != 9%q)
    residues.all fun j =>
      (compatible && ((10^j+7)%q == 0)) == mixedSecondLength q j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_second_prime_table : ∀ q : Fin 100, checkMixedSecondPrime q.val = true := by decide

end PrimeDynamics
