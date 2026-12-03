import PrimeDynamics.SurvivalWindows

namespace PrimeDynamics

/-- A surviving prefix has a linear, rather than exponential, decimal-intercept allowance
    while its length is at most half its seed. All actual cofactors are retained. -/
theorem surviving_affine_upper {z : ℕ} (prime : z.Prime) (t : ℕ) (short : 2*t≤z)
    (survive : ∀ i<t, z≤state z i) : M z t*state z t ≤ 10^t*(z+2*t) := by
  induction t with
  | zero => simp [M,state]
  | succ t ih =>
    have prev := ih (by omega) (fun i hi => survive i (by omega))
    have left := Nat.mul_le_mul_left (M z t) (survive t (by omega))
    have bound : M z t ≤ 2*10^t := by
      refine Nat.le_of_mul_le_mul_right (c := z) ?_ prime.pos
      calc
        _ ≤ 10^t*(z+2*t) := left.trans prev
        _ ≤ 10^t*(2*z) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have d : lastDigit (state z t) ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have err := Nat.mul_le_mul bound d
    change M z t*cofactor z t*state z (t+1) ≤ _
    rw [Nat.mul_assoc, step_factor prime,digitExtend,Nat.mul_add,pow_succ]
    nlinarith only [prev,err]

theorem first_descent_duration_bound {z t : ℕ} (prime : z.Prime) (short : 2*t≤z)
    (survive : ∀ i<t, z≤state z i) (drop : state z t<z) :
    state z t ≤ 10^t*((z-state z t)+2*t) := by
  have more : 10^t<M z t := lt_of_not_ge fun h => (not_lt_of_ge (no_descent_before_crossing prime h)) drop
  have upper := surviving_affine_upper prime t short survive
  have lower := Nat.mul_le_mul_right (state z t) (Nat.succ_le_of_lt more)
  have eq := Nat.sub_add_cancel drop.le
  nlinarith only [upper,lower,congrArg (fun a : ℕ => 10^t*a) eq]

end PrimeDynamics
