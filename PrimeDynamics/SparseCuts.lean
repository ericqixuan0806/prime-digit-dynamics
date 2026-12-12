import Mathlib.LinearAlgebra.Matrix.Adjugate
import PrimeDynamics.LongBlock

namespace PrimeDynamics
open Matrix

/-- Evaluate coefficient rows at the same integer argument, using the
    column (1,X,...). Applies to the Sylvester matrix without assumptions
    about a prime or a squarefree common divisor. -/
theorem cut_dvd_determinant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (v : ι → ℤ) (i : ι) (one : v i=1)
    {q : ℤ} (rows : ∀ j, q ∣ (A *ᵥ v) j) : q ∣ A.det := by
  have h : q ∣ (A.adjugate *ᵥ (A *ᵥ v)) i := by
    change q ∣ ∑ j, A.adjugate i j * (A *ᵥ v) j
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (rows j) _
  simpa only [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul,one,mul_one] using h

/-- The carry at the preceding block pays for the only negative coefficient
    that could lie in its exponent group. x,y denote consecutive suffix powers. -/
theorem carry_dominates_last {a b x y z : ℤ}
    (dig : a≤9*z) (carry : a+10*z≤b) (bx : 0≤b) (py : 0≤y) (step : 10*y≤x) :
    2*b*x ≤ 5*((b-a)*x-b*y) := by
  have size : 2*a≤b := by omega
  have px : 0≤x := by omega
  nlinarith only [mul_le_mul_of_nonneg_right size px,mul_le_mul_of_nonneg_left step bx]

/-- Remove the common slope when a homogeneous cut is proportional to
    the whole word. All denominators are cleared by scaling the inputs. -/
theorem sparse_cut_balance {W e M R K Z P L γ : ℤ}
    (word : M=W+e) (cut : R=P*W+K-Z) (exactCut : R=P*M) (center : K=e*L-γ) :
    Z=e*(L-P)-γ := by
  nlinarith only [cut,exactCut,center,congrArg (fun v : ℤ => P*v) word]

theorem sparse_tail_growth (h : ℕ) :
    3^h*(10+9*h) ≤ 10*10^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [ih,Nat.zero_le (3^h*h),Nat.zero_le (3^h)]

/-- For i blocks through the long one and h remaining steps,
    i+h is an upper bound for the number of blocks. -/
theorem sparse_block_count {i h e r Q : ℕ} (count : r ≤ i + h)
    (big : 3^i≤Q) (budget : Q*(10*10^h)≤9*e*(10+9*h)) : 3^r≤9*e := by
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<10+9*h)
  calc
    _ ≤ 3^(i+h)*(10+9*h) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) count)
    _ = 3^i*(3^h*(10+9*h)) := by rw [pow_add,Nat.mul_assoc]
    _ ≤ Q*(10*10^h) := Nat.mul_le_mul big (sparse_tail_growth h)
    _ ≤ _ := budget

/-- Algebra behind the varying precision in T33. U plays the role of T^i.
    The two bounds control the determinant's degree and inherited coefficient cost. -/
theorem simultaneous_scale_budget {j U T S t : ℕ} (hs : 1 ≤ S)
    (den : j ≤ U) (budget : U^2*T*S ≤ t) :
    j^2*T ≤ t ∧ j*S*T ≤ t := by
  have sqle := Nat.pow_le_pow_left den 2
  have first := Nat.mul_le_mul_right T sqle
  have second : j ≤ U^2 := by nlinarith
  constructor
  · exact first.trans ((Nat.le_mul_of_pos_right _ hs).trans budget)
  · calc
      _ = j*T*S := by ring
      _ ≤ U^2*T*S := Nat.mul_le_mul_right S (Nat.mul_le_mul_right T second)
      _ ≤ t := budget

end PrimeDynamics
