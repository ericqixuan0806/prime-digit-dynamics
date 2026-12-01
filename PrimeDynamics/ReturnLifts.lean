import PrimeDynamics.AscentReturns
import PrimeDynamics.RecordAnalysis

namespace PrimeDynamics

private def reverseUnits21 (r : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (r.Coprime 21)
  | (u,d)::rest => decide (r.Coprime 21) && reverseUnits21 ((19*(u*r+21-d))%21) rest

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- Every possible return word preserves intermediate 3- and 7-adic units
    when solved backwards from any unit endpoint. -/
theorem return_lifts_units : ∀ (r : Fin 21) (i : Fin 2) (j : Fin 5) (k : Fin 6),
    r.val.Coprime 21 → reverseUnits21 r.val (reverseReturnWord i j k) = true := by decide

/-- A finite word has at most one start class modulo its full 21-power. -/
theorem return_seed_congruence {x y A B m u v : ℕ} (cop : m.Coprime A)
    (first : m*u=A*x+B) (second : m*v=A*y+B) : x ≡ y [MOD m] := by
  have same : A*x+B ≡ A*y+B [MOD m] := by
    rw [← first,← second]
    exact (dvd_mul_right m u).modEq_zero_nat.trans (dvd_mul_right m v).modEq_zero_nat.symm
  exact Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one (same.add_right_cancel' B)

/-- Number of formal prefixes first reaching a threshold in total 21-exponent. -/
def returnPrefixCount : ℕ → ℕ
  | 0 => 1
  | 1 => 60
  | k+2 => 10*returnPrefixCount (k+1)+50*returnPrefixCount k

theorem return_prefix_growth (r : ℝ) (one : 1 ≤ r) (root : r^2=10*r+50) :
    ∀ k, (returnPrefixCount k : ℝ) ≤ 60*r^k := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => norm_num [returnPrefixCount]
  | one => norm_num [returnPrefixCount]; linarith
  | more k h0 h1 =>
    simp only [returnPrefixCount,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ 10*(60*r^(k+1))+50*(60*r^k) := by linarith only [h0,h1]
      _ = 60*r^k*(10*r+50) := by ring
      _ = _ := by rw [← root]; ring


/-- Integer weights for the growth of return words avoiding zero modulo 13.
    The entry at zero is unused by any surviving return. -/
def returnCountUpper13 (x : ℕ) : ℕ :=
  ([0,77,77,23,51,1,70,78,82,45,80,131,98] : List ℕ)[x]?.getD 0

def returnCountLower13 (x : ℕ) : ℕ :=
  ([0,204,203,60,135,0,185,207,216,119,211,347,260] : List ℕ)[x]?.getD 0

/-- Sum the weights of all valid incoming words, including multiplicities.
    The coefficients distinguish words of 21-exponent one and two. -/
def returnIncomingWeight13 (w : ℕ → ℕ) (one two : ℕ) (y : Fin 13) : ℕ :=
  ((List.finRange 2).map fun i =>
    ((List.finRange 5).map fun j =>
      ((List.finRange 6).map fun k =>
        (if k.val = 0 then one else two) *
          ((returnSource13 y i j k).map w).getD 0).sum).sum).sum

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- Exact integer upper and lower certificates for the same return graph,
    with growth rates 181/20 and 9 per unit of total 21-exponent. -/
theorem return_count_weights_mod13 : ∀ y : Fin 13,
    returnIncomingWeight13 returnCountUpper13 3620 400 y ≤ 32761 * returnCountUpper13 y.val ∧
    81 * returnCountLower13 y.val ≤ returnIncomingWeight13 returnCountLower13 9 1 y := by decide

end PrimeDynamics
