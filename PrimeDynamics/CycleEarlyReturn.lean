import PrimeDynamics.RecordSpacing

namespace PrimeDynamics

theorem intercept_first_term (x n : ℕ) :
    lastDigit x*10^n ≤ C x (n+1) := by
  induction n with
  | zero => simp [C,M,state]
  | succ n ih =>
    rw [C,pow_succ]
    nlinarith only [ih,Nat.zero_le (lastDigit (state x (n+1))*M x (n+1))]

/-- Start a closed path at the block in question.  Its first digit alone
    gives the lower bound for the intercept of the entire cyclic word. -/
theorem cycle_first_digit {x n E : ℕ} (prime : x.Prime) (closed : state x (n+1)=x)
    (excess : M x (n+1)=10^(n+1)+E) :
    lastDigit x*10^n≤E*x := by
  have eq := affine_identity prime (n+1)
  rw [closed,excess,add_mul] at eq
  exact (intercept_first_term x n).trans (by omega)

/-- The earlier prime must also fit beneath a repunit.  Here n+1 is the
    entire period, k+1 is the block length, and o is any early return. -/
theorem cycle_early_return_gap {x n E k q o : ℕ} (prime : x.Prime)
    (closed : state x (n+1)=x) (excess : M x (n+1)=10^(n+1)+E)
    (units : ∀ j < k, cofactor x j=1)
    (hq : q.Prime) (nine : ¬q ∣ 9) (hit : q ∣ cofactor x k)
    (pos : 0<o) (early : o≤k+1) (ret : 10^o ≡ 1 [MOD q]) (ep : 0<E) :
    9*lastDigit x*10^(n+(k+1-o)) < E*10^o := by
  obtain ⟨_,lo,hi⟩ := (actual_run_return_height prime units hq nine hit pos ret).2 early
  have height := cycle_first_digit prime closed excess
  have rep := repunit_identity o
  have small : 9*q<10^o := by omega
  rw [pow_add]
  nlinarith only [Nat.mul_le_mul_left (9*10^(k+1-o)) height,
    Nat.mul_le_mul_left (9*E) lo,Nat.mul_lt_mul_of_pos_left small ep]

theorem cycle_unit_gap_no_short_return {x n k q o : ℕ} (prime : x.Prime)
    (digit : 0<lastDigit x) (closed : state x (n+1)=x) (excess : M x (n+1)=10^(n+1)+1)
    (proper : k+1<n+1) (units : ∀ j < k, cofactor x j=1)
    (hq : q.Prime) (nine : ¬q ∣ 9) (hit : q ∣ cofactor x k)
    (pos : 0<o) (early : o≤k+1) : ¬(10^o ≡ 1 [MOD q]) := by
  intro ret
  have gap := cycle_early_return_gap prime closed excess units hq nine hit pos early ret (by decide)
  have powers := Nat.pow_le_pow_right (by decide : 0<10)
    (show o≤n+(k+1-o) by omega)
  have lower := Nat.le_mul_of_pos_left (10^(n+(k+1-o))) (show 0<9*lastDigit x by omega)
  omega

end PrimeDynamics
