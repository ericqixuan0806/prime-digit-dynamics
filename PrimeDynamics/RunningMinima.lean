import PrimeDynamics.RecordAnalysis
import PrimeDynamics.RecordProducts

namespace PrimeDynamics

/-- The positive numerator of a new running-minimum loss on the actual edge. -/
theorem running_minimum_edge (p i r : ℕ) (hp : p.Prime) :
    digitExtend (state p i) * r =
      (digitExtend (state p i) + (cofactor p i * r - digitExtend (state p i))) *
        min r (state p (i+1)) := by
  rw [← step_factor hp i]
  rcases le_total r (state p (i+1)) with h | h
  · rw [min_eq_left h, Nat.sub_eq_zero_of_le (Nat.mul_le_mul_left _ h)]
    simp
  · rw [min_eq_right h, Nat.add_sub_cancel' (Nat.mul_le_mul_left _ h)]
    ring

open Finset

/-- The first edge of each valley transfer and its terminal running minimum
    suffice for the finite product, irrespective of the intermediate heights. -/
theorem valley_endpoint_product (v s a d : ℕ → ℝ) (positive : ∀ j, 0 < v j)
    (head : ∀ j, a j * s j = 10*v j + d j) (n : ℕ) :
    (∏ j ∈ range n, a j * (s j / v (j+1))) * v n =
      10^n * v 0 * ∏ j ∈ range n, (1 + d j / (10*v j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,prod_range_succ,pow_succ]
    let P := ∏ j ∈ range n, a j * (s j / v (j+1))
    let Q := ∏ j ∈ range n, (1 + d j / (10*v j))
    change P * (a n * (s n / v (n+1))) * v (n+1) =
      (10^n * 10) * v 0 * (Q * (1+d n/(10*v n)))
    change P * v n = 10^n * v 0 * Q at ih
    have vnext := (positive (n+1)).ne'
    have vnow := (positive n).ne'
    calc
      _ = P * (a n * s n) := by field_simp
      _ = P * (10*v n + d n) := by rw [head]
      _ = (P*v n) * (10 * (1+d n/(10*v n))) := by field_simp; ring
      _ = _ := by rw [ih]; ring

/-- A geometric lower bound on the valley heights bounds the decimal errors
    by an elementary telescoping majorant, uniformly in the prefix length. -/
theorem valley_digit_product_bound (v d : ℕ → ℝ) {c : ℝ} (hc : 1 < c)
    (floor : ∀ j, c * 10^j ≤ v j) (digits : ∀ j, 0 ≤ d j ∧ d j ≤ 9) (n : ℕ) :
    (c-1) * (∏ j ∈ range n, (1 + d j / (10*v j))) + 1/(10:ℝ)^n ≤ c := by
  have cpos : 0 < c := by linarith
  have vpos (j : ℕ) : 0 < v j := lt_of_lt_of_le (by positivity) (floor j)
  induction n with
  | zero => simp
  | succ n ih =>
    let t : ℝ := 1/10^n
    have tpos : 0 ≤ t := by dsimp [t]; positivity
    have tone : t ≤ 1 := by
      dsimp [t]
      apply (div_le_iff₀ (by positivity : 0 < (10:ℝ)^n)).2
      simpa using (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10) : 1 ≤ (10:ℝ)^n)
    have upper : d n / (10*v n) ≤ 9*t/(10*c) := by
      calc
        _ ≤ 9/(10*v n) := div_le_div_of_nonneg_right (digits n).2 (by have := vpos n; positivity)
        _ ≤ 9/(10*(c*10^n)) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left (floor n) (by norm_num))
        _ = _ := by dsimp [t]; field_simp; ring
    have factor : 0 ≤ 1+d n/(10*v n) := by
      have := (digits n).1
      have := vpos n
      positivity
    have left : (c-1)*(∏ j ∈ range n, (1+d j/(10*v j))) ≤ c-t := by
      dsimp [t]; linarith only [ih]
    rw [prod_range_succ]
    have next : 1/(10:ℝ)^(n+1) = t/10 := by dsimp [t]; rw [pow_succ]; ring
    rw [next,← mul_assoc]
    calc
      _ ≤ (c-t)*(1+9*t/(10*c))+t/10 := by
        apply add_le_add_right
        exact mul_le_mul left (by linarith only [upper]) factor (by linarith)
      _ = c - 9*t^2/(10*c) := by field_simp; ring
      _ ≤ c := sub_le_self _ (by positivity)

/-- On a tail with v(j) at least c*10^j for c>1, the entire transfer cost
    is bounded by v(0)/(c-1). No sieve or orbit counting enters this estimate. -/
theorem valley_cost_height_bound (v s a d : ℕ → ℝ) {c : ℝ} (hc : 1 < c)
    (floor : ∀ j, c*10^j ≤ v j) (digits : ∀ j, 0 ≤ d j ∧ d j ≤ 9)
    (head : ∀ j, a j*s j=10*v j+d j) (n : ℕ) :
    (c-1) * (∏ j ∈ range n, a j * (s j/v (j+1))) ≤ v 0 := by
  have cpos : 0 < c := by linarith
  have positive (j : ℕ) : 0 < v j := lt_of_lt_of_le (by positivity) (floor j)
  have digitprod := valley_digit_product_bound v d hc floor digits n
  have bound : (c-1) * (∏ j ∈ range n, (1+d j/(10*v j))) ≤ c :=
    by linarith [show (0:ℝ) ≤ 1/10^n by positivity]
  apply le_of_mul_le_mul_right (a := v n) _ (positive n)
  rw [mul_assoc,valley_endpoint_product v s a d positive head n]
  calc
    _ = (10^n * v 0) * ((c-1)*(∏ j ∈ range n, (1+d j/(10*v j)))) := by ring
    _ ≤ (10^n * v 0)*c := mul_le_mul_of_nonneg_left bound (by have := positive 0; positivity)
    _ ≤ v 0 * v n := by
      calc
        _ = v 0 * (c*10^n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (floor n) (positive 0).le

/-- Conversely a finite transfer budget gives a geometric lower bound. -/
theorem valley_height_of_cost_bound (v s a d : ℕ → ℝ) (positive : ∀ j, 0 < v j)
    (digits : ∀ j, 0 ≤ d j) (head : ∀ j, a j*s j=10*v j+d j) (n : ℕ) {B : ℝ}
    (budget : (∏ j ∈ range n, a j*(s j/v (j+1))) ≤ B) :
    10^n * v 0 ≤ B * v n := by
  have lower : 1 ≤ ∏ j ∈ range n, (1+d j/(10*v j)) := by
    have all_prefixes (k : ℕ) : 1 ≤ ∏ j ∈ range k, (1+d j/(10*v j)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [prod_range_succ]
        have := digits k
        have := positive k
        exact one_le_mul_of_one_le_of_one_le ih (by linarith [show 0 ≤ d k/(10*v k) by positivity])
    exact all_prefixes n
  calc
    _ ≤ 10^n*v 0 * (∏ j ∈ range n, (1+d j/(10*v j))) :=
      le_mul_of_one_le_right (by have := positive 0; positivity) lower
    _ = _ := (valley_endpoint_product v s a d positive head n).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right budget (positive n).le

/-- Each of the six certified transitions is an edge of the original map. -/
theorem interior_drops_example : Nat.Prime 120049 ∧
    T 120049 = 1200499 ∧ T 1200499 = 12004999 ∧ T 12004999 = 6318421 ∧
    T 6318421 = 63184211 ∧ T 63184211 = 142403 ∧ T 142403 = 109541 := by
  exact ⟨Certificate.primeOK_sound (by rfl), Certificate.edgeOK_sound (fs := [1200499]) (by rfl),
    Certificate.edgeOK_sound (fs := [12004999]) (by rfl),
    Certificate.edgeOK_sound (fs := [19,6318421]) (by rfl),
    Certificate.edgeOK_sound (fs := [63184211]) (by rfl),
    Certificate.edgeOK_sound (fs := [3,3,17,29,142403]) (by rfl),
    Certificate.edgeOK_sound (fs := [13,109541]) (by rfl)⟩

end PrimeDynamics
