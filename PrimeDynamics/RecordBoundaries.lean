import PrimeDynamics.RecordDigitWindows

open Nat

namespace PrimeDynamics

theorem seed_le_pureRun (x i : ℕ) : x ≤ pureRun x i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => change x ≤ 10*pureRun x i + lastDigit (pureRun x i); omega

private def pureResidue7 (r d : ℕ) : ℕ → ℕ
  | 0 => r
  | i+1 => (10*pureResidue7 r d i + d)%7

private theorem pure_residue_seven (x i : ℕ) :
    pureRun x i % 7 = pureResidue7 (x%7) (lastDigit x%7) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (10*pureRun x i + lastDigit (pureRun x i))%7 = _
    rw [pureRun_digit,pureResidue7,← ih]
    simp [Nat.add_mod,Nat.mul_mod]

private theorem six_residue_table : ∀ r d : Fin 7, d.val ≠ 0 →
    (∀ i : Fin 6, pureResidue7 r.val d.val i.val ≠ 0) → (9*r.val+d.val)%7=0 := by decide

/-- Six consecutive pure prime states above seven force a fixed residue. -/
theorem six_pure_primes_fixed {x : ℕ} (big : 7 < x) (digit : lastDigit x % 7 ≠ 0)
    (pr : ∀ i < 6, (pureRun x i).Prime) : 7 ∣ 9*x + lastDigit x := by
  have avoid (i : Fin 6) : pureResidue7 (x%7) (lastDigit x%7) i.val ≠ 0 := by
    rw [← pure_residue_seven]
    intro h
    have lt := big.trans_le (seed_le_pureRun x i.val)
    rcases (Nat.dvd_prime (pr i.val i.isLt)).mp (Nat.dvd_iff_mod_eq_zero.mpr h) with a | a <;> omega
  have found := six_residue_table ⟨x%7,Nat.mod_lt _ (by decide)⟩
    ⟨lastDigit x%7,Nat.mod_lt _ (by decide)⟩ digit avoid
  rw [Nat.dvd_iff_mod_eq_zero]
  simpa [Nat.add_mod,Nat.mul_mod] using found

/-- When the integer digit product has no carry, the scaled endpoint identity
    retains the full decimal power even if the cofactor is composite. -/
theorem scaled_single_endpoint {z y t e : ℕ} (edge : (10^t+e)*y = pureRun z t)
    (digits : e*lastDigit y = lastDigit z) :
    (10^t+e)*(9*y+lastDigit y) = 10^t*(9*z+lastDigit z+lastDigit y) := by
  have shift := pureRun_scaled_shift z 0 t
  change 9*pureRun z (0+t)+lastDigit z = 10^t*(9*z+lastDigit z) at shift
  rw [Nat.zero_add] at shift
  calc
    _ = (9*((10^t+e)*y)+e*lastDigit y)+10^t*lastDigit y := by ring
    _ = _ := by rw [edge,digits,shift]; ring

theorem fixed_residue_exit {z y t e : ℕ} (edge : (10^t+e)*y = pureRun z t)
    (digits : e*lastDigit y = lastDigit z) (start : 7 ∣ 9*z+lastDigit z)
    (unit : ¬7 ∣ lastDigit y) : ¬ 7 ∣ 9*y+lastDigit y := by
  intro ends
  have eq := scaled_single_endpoint edge digits
  have hit := dvd_mul_of_dvd_right ends (10^t+e)
  rw [eq] at hit
  have prime : Nat.Prime 7 := by decide
  have no : ¬7 ∣ 10^t := fun h => (by decide : ¬7 ∣ 10) (prime.dvd_of_dvd_pow h)
  exact unit ((Nat.dvd_add_right start).mp ((prime.dvd_mul.mp hit).resolve_left no))

private theorem first_six_actual {p : ℕ} (hp : p.Prime) (units : ∀ i < 5, cofactor p i = 1) :
    ∀ i < 6, (pureRun p i).Prime := by
  intro i hi
  rw [← (actual_pure_prefix hp i (fun k hk => units k (by omega))).1]
  exact iterate_prime hp i

/-- A long record with its only division at the end and e*d(y)=d(z)
    forces another division among the very next five actual edges. -/
theorem actual_single_exit {p n e : ℕ} (hp : p.Prime) (big : 7 < p) (long : 5 ≤ n)
    (units : ∀ i < n, cofactor p i = 1) (excess : M p (n+1) = 10^(n+1)+e)
    (high : 7 < state p (n+1)) (d0 : ¬7 ∣ lastDigit p) (d1 : ¬7 ∣ lastDigit (state p (n+1)))
    (digits : e*lastDigit (state p (n+1)) = lastDigit p) :
    ∃ i < 5, cofactor (state p (n+1)) i ≠ 1 := by
  have edge := actual_run_edge hp n units
  rw [excess,← pureRun_affine] at edge
  have start := six_pure_primes_fixed big (fun h => d0 (Nat.dvd_iff_mod_eq_zero.mpr h))
    (first_six_actual hp (fun i hi => units i (by omega)))
  have exit := fixed_residue_exit edge digits start d1
  by_contra! next
  exact exit (six_pure_primes_fixed high (fun h => d1 (Nat.dvd_iff_mod_eq_zero.mpr h))
    (first_six_actual (iterate_prime hp (n+1)) next))

/-- At the last division of a descent, any cofactor prime is below every
    preceding state of its run. This uses the greatest-prime-factor edge. -/
theorem closing_run_excludes_return {p a k q s : ℕ} (hp : p.Prime)
    (above : ∀ i < a+(k+1), p ≤ state p i) (down : state p (a+(k+1)) < p)
    (units : ∀ i < k, cofactor (state p a) i=1) (prime : q.Prime)
    (nine : ¬q ∣ 9) (hit : q ∣ cofactor p (a+k)) (pos : 0 < s) (short : s ≤ k+1) :
    ¬ (10^s ≡ 1 [MOD q]) := by
  let x := state p a
  have hx : x.Prime := iterate_prime hp a
  rw [cofactor_shift] at hit
  have div := dvd_mul_of_dvd_left hit (state x (k+1))
  rw [step_factor hx k] at div
  have bound := le_largestPrimeFactor (extend_gt_one (iterate_prime hx k).pos) prime div
  have lower : q < p := (show q ≤ state p (a+(k+1)) by
    rw [state_add]; simpa [x,state,Function.iterate_succ_apply',T] using bound).trans_lt down
  rw [(actual_pure_prefix hx k units).1] at div
  apply no_short_return_in_run prime nine (x := x) (h := k+1) _ div pos short
  intro j hj
  rw [← (actual_pure_prefix hx j (fun i hi => units i (by omega))).1]
  change (state (state p a) j).Prime ∧ q < state (state p a) j
  rw [← state_add]
  exact ⟨iterate_prime hp _,lower.trans_le (above _ (by omega))⟩

private theorem seven_pure_nonzero {p : ℕ} (hp : p.Prime) (big : 7 < p)
    (digit : lastDigit p = 7) (i : ℕ) : ¬7 ∣ pureRun p i := by
  induction i with
  | zero =>
    intro h
    rcases (Nat.dvd_prime hp).mp h with eq | eq <;> omega
  | succ i ih =>
    change ¬7 ∣ 10*pureRun p i + lastDigit (pureRun p i)
    rw [pureRun_digit,digit,Nat.dvd_add_left (dvd_refl 7)]
    intro h
    exact ih (((by decide : Nat.Prime 7).dvd_mul.mp h).resolve_left (by decide))

/-- A first run of length at most two from digit seven followed by one
    last division cannot realize a longer than seven-step drop if 7 divides M. -/
theorem two_reduction_seven_bound {p i k : ℕ} (hp : p.Prime) (big : 7 < p)
    (digit : lastDigit p=7) (early : i+1 ≤ 2)
    (first : ∀ j < i, cofactor p j=1) (last : ∀ j < k, cofactor (state p (i+1)) j=1)
    (above : ∀ j < (i+1)+(k+1), p ≤ state p j) (down : state p ((i+1)+(k+1)) < p)
    (hit : 7 ∣ M p ((i+1)+(k+1))) : (i+1)+(k+1) ≤ 7 := by
  have no : ¬7 ∣ M p (i+1) := by
    intro h
    have hd := dvd_mul_of_dvd_left h (state p (i+1))
    rw [actual_run_edge hp i first,← pureRun_affine] at hd
    exact seven_pure_nonzero hp big digit (i+1) hd
  rw [cofactor_product_append] at hit
  have prime : Nat.Prime 7 := by decide
  have final := (prime.dvd_mul.mp hit).resolve_left no
  have pure : M (state p (i+1)) k=1 := (actual_pure_prefix (p := state p (i+1)) (iterate_prime hp (i+1)) k last).2
  rw [M,pure,one_mul,← cofactor_shift] at final
  by_contra! tooLong
  exact closing_run_excludes_return (a := i+1) (k := k) hp above down last prime
    (by decide) final (s := 6) (by decide) (by omega) (by decide)

end PrimeDynamics
