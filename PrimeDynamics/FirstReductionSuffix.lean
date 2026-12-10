import PrimeDynamics.TwoBlockDescent

namespace PrimeDynamics

/-- Keep the entirety of the suffix after the first nonunit edge as its exact
    affine pair (M,C); later edges can have any cofactors. -/
theorem actual_first_reduction_suffix {z i h e : ℕ} (prime : z.Prime)
    (units : ∀ k < i, cofactor z k=1) (product : M z ((i+1)+h)=10^((i+1)+h)+e)
    (down : state z ((i+1)+h)≤z) :
    let x := state z (i+1)
    let y := state z ((i+1)+h)
    9*e*y+10^h*lastDigit z=10^((i+1)+h)*(9*(z-y)+lastDigit z)+9*M z (i+1)*C x h := by
  let x := state z (i+1)
  let y := state z ((i+1)+h)
  let a := M z (i+1)
  let b := M x h
  have fst := actual_run_edge prime i units
  rw [← pureRun_affine] at fst
  have shift := pureRun_scaled_shift z 0 (i+1)
  simp only [Nat.zero_add] at shift
  change 9*pureRun z (i+1)+lastDigit z=10^(i+1)*(9*z+lastDigit z) at shift
  rw [← fst] at shift
  change 9*(a*x)+lastDigit z=_ at shift
  have tail : b*y=10^h*x+C x h := by
    dsimp [b,y,x]
    rw [state_add z (i+1) h]
    exact affine_identity (iterate_prime prime (i+1)) h
  have word : a*b=10^(i+1)*10^h+e := by
    simpa only [a,b,x,cofactor_product_append,pow_add] using product
  have split := Nat.sub_add_cancel down
  change 9*e*y+10^h*lastDigit z=10^((i+1)+h)*(9*(z-y)+lastDigit z)+9*a*C x h
  rw [pow_add]
  change z-y+y=z at split
  nlinarith only [congrArg (fun w : ℕ => 10^h*w) shift,
    congrArg (fun w : ℕ => 9*a*w) tail,congrArg (fun w : ℕ => 9*y*w) word,
    congrArg (fun w : ℕ => 9*10^(i+1)*10^h*w) split]

/-- A full suffix ending strictly below each earlier state pays less than nine
    tenths per step in its intercept divided by its product. -/
theorem first_drop_suffix_intercept {x h : ℕ} (prime : x.Prime)
    (strict : ∀ i < h, state x h < state x i) :
    10*C x h ≤ 9*h*M x h := by
  have tails (i : ℕ) (hi : i<h) : 10^(h-i)*M x i ≤ M x h := by
    let w := state x i
    have later : state w (h-i)=state x h := by
      rw [show state w (h-i)=state x (i+(h-i)) from (state_add x i (h-i)).symm,
        Nat.add_sub_of_le hi.le]
    have crossing : 10^(h-i)<M w (h-i) := by
      by_contra! small
      have no := no_descent_before_crossing (iterate_prime prime i) small
      change w≤state w (h-i) at no
      rw [later] at no
      exact (not_le_of_gt (strict i hi)) no
    have fac := cofactor_product_append x i (h-i)
    rw [Nat.add_sub_of_le hi.le] at fac
    rw [fac,mul_comm]
    exact Nat.mul_le_mul_left _ crossing.le
  have part (i : ℕ) (hi : i≤h) : 10^(h-i)*10*C x i ≤ 9*i*M x h := by
    induction i with
    | zero => simp [C]
    | succ i ih =>
      have lt : i<h := by omega
      have prev := ih lt.le
      have charge := tails i lt
      have step : 10^(h-i)=10^(h-(i+1))*10 := by
        rw [← pow_succ]; congr 1; omega
      have digit : lastDigit (state x i)≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      have paid := Nat.mul_le_mul charge digit
      rw [step] at prev paid
      rw [C]
      nlinarith only [prev,paid]
  simpa using part h le_rfl

/-- Eliminate the unbounded first cofactor before estimating the rounding error. -/
theorem suffix_centered_complement {P Q a b e d C α β : ℚ}
    (word : a*b=P*Q+e) (endpoint : α*P*Q+β=9*a*C-Q*d) :
    a*(α*b-9*C)=e*α-Q*d-β := by
  nlinarith only [congrArg (fun w : ℚ => α*w) word,endpoint]

/-- A zero centered error cannot have two remaining steps once the first digit is
    at least three, and cannot have three remaining steps for any positive digit. -/
theorem suffix_zero_length_obstruction {h d : ℕ} (digit : 0<d)
    (size : 10*d*10^h≤7*(90+81*h)) : h≤2 ∧ (2≤h → d≤2) := by
  have growth (k : ℕ) : 7*(90+81*(k+3)) < 10*10^(k+3) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+3=(k+3)+1 by omega,pow_succ]
      omega
  have lower := Nat.mul_le_mul_right (10^h) (show 10≤10*d by omega)
  have cap : h≤2 := by
    by_contra! large
    have imp := growth (h-3)
    rw [Nat.sub_add_cancel large] at imp
    omega
  refine ⟨cap,?_⟩
  intro two
  have eq : h=2 := by omega
  subst h
  omega

end PrimeDynamics
