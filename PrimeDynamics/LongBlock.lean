import PrimeDynamics.ThreeCuts

namespace PrimeDynamics

/-- For the first block long and the other two fixed, the zero-cut equation
    would require the strict reverse of this bound. -/
theorem long_first_digit_bound {h e d w : ℕ}
    (hh : 2 ≤ h) (he : e=9 ∨ e=11 ∨ e=13)
    (hd : d=3 ∨ d=9) (hw : w≤9) (digit : e*w%10=d) :
    e*(10*w+81*h) ≤ 10*d*10^h := by
  induction h, hh using Nat.le_induction with
  | base =>
    rcases he with rfl | rfl | rfl <;> omega
  | succ n hn ih =>
    have extra : e*81 ≤ 9*(10*d*10^n) := by
      have b : 10^2 ≤ (10:ℕ)^n := Nat.pow_le_pow_right (by decide) hn
      rcases hd with rfl | rfl <;> omega
    rw [pow_succ]
    nlinarith only [extra,ih]

/-- If the middle block is long, af V cannot be less than e(w+w').
    f is then 3 or 9, and the carry digit d is determined by the whole word. -/
theorem long_middle_digit_bound {e a f w v V : ℕ}
    (he : e=9 ∨ e=11 ∨ e=13) (hf : f=3 ∨ f=9)
    (ha : a=3 ∨ 7≤a) (cop : a=3 → (a*f%10)%3 ≠ 0)
    (hw : w≤9) (hv : v≤9) (digit : e*w%10=a*f%10) (base : 10≤V) :
    e*(w+v) ≤ a*f*V := by
  have bound := Nat.mul_le_mul_left (a*f) base
  apply le_trans _ bound
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl <;> omega

/-- For e=11 the last-block inequality implies ab≤33. The only possible
    factors excluding 2,5,11 are 3,7,9. -/
theorem long_last_small_factor {a b : ℕ} (ha : 1<a) (hb : 1<b)
    (small : a*b≤33) (odd : a%2≠0) (odd' : b%2≠0)
    (five : a%5≠0) (eleven : a%11≠0) :
    a=3 ∨ a=7 ∨ a=9 := by
  have aux : 3≤b := by omega
  have h := Nat.mul_le_mul_left a aux
  omega

theorem long_last_eleven_impossible {a b v w f d : ℕ}
    (ha : a=3 ∨ a=7 ∨ a=9) (hb : b=3 ∨ b=7 ∨ b=9) (hv : v=3 ∨ v=9)
    (hw : w≤9) (endDigit : 11*w%10=d)
    (midDigit : b*v%10=f) (frontDigit : a*f%10=d)
    (first : a=3 → d%3≠0) (middle : b=3 → f%3≠0)
    (small : a*b*v≤11*w) : False := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hv with rfl | rfl <;> omega

end PrimeDynamics
