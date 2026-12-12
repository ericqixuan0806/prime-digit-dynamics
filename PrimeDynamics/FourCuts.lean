import PrimeDynamics.CenteredCuts

namespace PrimeDynamics

/-- The signed terminal multiple holds for every prefix length. -/
theorem terminal_signed_multiple {D V P e A c f L γ y : ℤ}
    (word : A*c=P*V+e) (last : V ∣ 9*e*y+A*f)
    (center : 9*D*e*y=L*P*V+γ) : V ∣ γ*c+e*(D*f) := by
  obtain ⟨r,hr⟩ := last
  refine ⟨D*c*r-L*P*c-D*f*P,?_⟩
  nlinarith only [congrArg (fun z : ℤ => c*z) center,
    congrArg (fun z : ℤ => D*c*z) hr,congrArg (fun z : ℤ => D*f*z) word]

/-- In the exceptional four-block word, the second cut already gives
    a linear divisor of the cube plus one, with a positive constant. -/
theorem exceptional_second_cut {X T U a b Y f d F G : ℤ}
    (first : F= -d*T*(X+1)) (part : a*Y=X+1)
    (second : U*G=U*F+f*T*(U-1)*X*a)
    (cut : a*b ∣ G) (pos : 0<a) :
    b ∣ T*f*(U-1)*X-T*d*U*Y := by
  obtain ⟨r,hr⟩ := cut
  refine ⟨U*r,?_⟩
  apply mul_left_cancel₀ (ne_of_gt pos)
  nlinarith only [second,congrArg (fun z : ℤ => U*z) first,
    congrArg (fun z : ℤ => U*z) hr,congrArg (fun z : ℤ => U*T*d*z) part]

theorem exceptional_cube_bound {X T U b Y f d : ℤ}
    (hit : b ∣ T*f*(U-1)*X-T*d*U*Y) (word : b ∣ X^3+1)
    (hp : 0<T*f*(U-1)) (hc : 0<T*d*U*Y) :
    b ≤ (T*d*U*Y)^3 + (T*f*(U-1))^3 := by
  simpa using cut_cube_bound hit word (r:=1) (u:=1) (by ring)
    (by decide) (by decide) (by decide) hp hc

/-- Combine one cubic estimate and two copies of the linear estimate. -/
theorem exceptional_interpolation {b K X J : ℤ} (bp : 0≤b)
    (lin : b≤K*X) (cube : b≤K*J^3) :
    b^3≤K^3*X^2*J^3 := by
  have two := pow_le_pow_left₀ bp lin 2
  convert mul_le_mul two cube bp (sq_nonneg _) using 1
  ring

/-- The real powers at the nearest exponent leave a strictly positive multiple.
    Avoid taking square roots in the kernel. -/
theorem positive_nearest_power {u m H V W e r s C : ℤ} (k : ℕ)
    (word : u ∣ W+e) (cut : u ∣ m*V-H) (align : r*V^k=s*W)
    (rp : 0<r) (sp : 0<s) (ep : 0<e) (mp : 0<m) (hp : 0<H)
    (vr : r^2≤V) (vs : s^2≤V) (lower : V<u)
    (hm : H≤C) (mm : m≤C) :
    V < ((1+e)*C^k)^2 := by
  have div := cut_power_divisor k cut word align
  have pos : 0<r*H^k+s*e*m^k := by positivity
  have cap := Int.le_of_dvd pos div
  let B := max r s
  have b2 : B^2≤V := by
    rcases le_total r s with h|h
    · simpa [B,max_eq_right h] using vs
    · simpa [B,max_eq_left h] using vr
  have bp : 0<B := rp.trans_le (le_max_left _ _)
  have left := mul_le_mul (show r≤B from le_max_left _ _)
    (pow_le_pow_left₀ hp.le hm k) (by positivity) bp.le
  have right := mul_le_mul (show s≤B from le_max_right _ _)
    (pow_le_pow_left₀ mp.le mm k) (by positivity) bp.le
  have bound : V<B*((1+e)*C^k) := by
    nlinarith only [lower,cap,left,mul_le_mul_of_nonneg_left right ep.le]
  have blt : B<(1+e)*C^k := by
    apply lt_of_mul_lt_mul_left _ bp.le
    nlinarith only [b2,bound]
  exact bound.trans (by nlinarith only [mul_lt_mul_of_pos_right blt (bp.trans blt)])

theorem decimal_nearest_index (t n : ℕ) (hn : 0<n) :
    let k := (2*t+n)/(2*n)
    2*(t-k*n)≤n ∧ 2*(k*n-t)≤n := by
  let k := (2*t+n)/(2*n)
  have low : k*(2*n)≤2*t+n := Nat.div_mul_le_self _ _
  have high : 2*t+n<(k+1)*(2*n) := by
    rw [mul_comm (k+1) (2*n)]
    exact Nat.lt_mul_div_succ (2*t+n) (show 0<2*n by omega)
  change 2*(t-k*n)≤n ∧ 2*(k*n-t)≤n
  rw [show (k+1)*(2*n)=2*(k*n)+2*n by ring] at high
  rw [show k*(2*n)=2*(k*n) by ring] at low
  omega


theorem decimal_nearest_bound {u m H e C : ℤ} {t n : ℕ} (hn : 0<n)
    (word : u ∣ 10^t+e) (cut : u ∣ m*10^n-H)
    (ep : 0<e) (mp : 0<m) (hp : 0<H)
    (lower : 10^n<u) (hm : H≤C) (mm : m≤C) :
    (10:ℤ)^n < ((1+e)*C^((2*t+n)/(2*n)))^2 := by
  let k := (2*t+n)/(2*n)
  have index : 2*(t-k*n)≤n ∧ 2*(k*n-t)≤n := decimal_nearest_index t n hn
  apply positive_nearest_power k word cut (r:=10^(t-k*n)) (s:=10^(k*n-t))
    _ (by positivity) (by positivity) ep mp hp _ _ lower hm mm
  · rw [← pow_mul,← pow_add,← pow_add]
    congr 1
    rw [mul_comm n k]; omega
  · rw [← pow_mul,mul_comm _ 2]
    exact pow_le_pow_right₀ (by decide) index.1
  · rw [← pow_mul,mul_comm _ 2]
    exact pow_le_pow_right₀ (by decide) index.2

/-- Work directly at a terminal block. The shift is by one decimal height
    unit, and neither a rational limiting value nor a small excess is used. -/
theorem actual_shifted_decimal_multiple {x i : ℕ} (prime : x.Prime)
    (units : ∀ j < i, cofactor x j=1) {D : ℤ}
    (center : let y := state x (i+1)
              (10:ℤ)^(i+1) ∣ D*(9*y+lastDigit y-10)) :
    let y := state x (i+1)
    let u := M x (i+1)
    (10:ℤ)^(i+1) ∣ D*((10-(lastDigit y:ℤ))*u+lastDigit x) := by
  let y := state x (i+1)
  let u := M x (i+1)
  have edge := actual_run_edge prime i units
  rw [← pureRun_affine] at edge
  have scaled := pureRun_scaled_shift x 0 (i+1)
  simp only [Nat.zero_add] at scaled
  rw [← edge] at scaled
  change 9*(u*y)+lastDigit x=10^(i+1)*(9*x+lastDigit x) at scaled
  have s : 9*((u:ℤ)*y)+lastDigit x=10^(i+1)*(9*x+lastDigit x) := by exact_mod_cast scaled
  change (10:ℤ)^(i+1) ∣ D*(9*y+lastDigit y-10) at center
  obtain ⟨c,hc⟩ := center
  refine ⟨D*(9*x+lastDigit x)-c*u,?_⟩
  change D*((10-(lastDigit y:ℤ))*u+lastDigit x)=_
  nlinarith only [congrArg (fun v : ℤ => D*v) s,
    congrArg (fun v : ℤ => u*v) hc]

end PrimeDynamics
