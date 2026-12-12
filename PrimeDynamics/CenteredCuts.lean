import PrimeDynamics.FirstReductionSuffix
import PrimeDynamics.AdjacentGap

namespace PrimeDynamics

/-- Scale by a common positive denominator D.  At every cut i the first term
    is the actual height times its prefix product and its remaining decimal power. -/
def cutValue (z t : ℕ) (D L0 : ℤ) (i : ℕ) : ℤ :=
  9*D*10^(t-i)*M z i*state z i - (9*D*state z t-L0)*M z t

theorem cut_prefix_dvd {z t i : ℕ} (D L0 : ℤ) (before : i≤t) :
    (M z i : ℤ) ∣ cutValue z t D L0 i := by
  have fac := cofactor_product_append z i (t-i)
  rw [Nat.add_sub_of_le before] at fac
  have div : M z i ∣ M z t := ⟨_,fac⟩
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (dvd_mul_of_dvd_right (by exact_mod_cast div) _)

theorem cut_at_end (z t : ℕ) (D L0 : ℤ) :
    cutValue z t D L0 t = L0*M z t := by
  simp only [cutValue,Nat.sub_self,pow_zero]
  ring

theorem cut_step {z t i : ℕ} (prime : z.Prime) (D L0 : ℤ) (before : i<t) :
    cutValue z t D L0 (i+1) = cutValue z t D L0 i +
      9*D*10^(t-(i+1))*lastDigit (state z i)*M z i := by
  have edge : (cofactor z i : ℤ)*state z (i+1)=10*state z i+(lastDigit (state z i):ℤ) := by
    exact_mod_cast (show cofactor z i*state z (i+1)=10*state z i+lastDigit (state z i)
      from step_factor prime i)
  have expo : t-i=t-(i+1)+1 := by omega
  unfold cutValue
  rw [expo,pow_succ,M,Nat.cast_mul]
  nlinarith only [congrArg (fun w : ℤ => 9*D*10^(t-(i+1))*M z i*w) edge]

/-- At the end of a block this is a single digit increment, regardless of
    the size of its last cofactor. -/
theorem cut_at_block {z t i l : ℕ} (D L0 : ℤ) (bound : i+l≤t)
    (block : M z (i+l)*state z (i+l)=M z i*pureRun (state z i) l) :
    cutValue z t D L0 (i+l) = cutValue z t D L0 i +
      D*lastDigit (state z i)*(10^(t-i)-10^(t-(i+l)))*M z i := by
  have eq := pureRun_scaled_shift (state z i) 0 l
  simp only [Nat.zero_add] at eq
  have step : 9*((M z (i+l):ℤ)*state z (i+l))+(M z i:ℤ)*lastDigit (state z i)=
      10^l*(M z i:ℤ)*(9*state z i+lastDigit (state z i)) := by
    exact_mod_cast (show 9*(M z (i+l)*state z (i+l))+M z i*lastDigit (state z i)=
        10^l*M z i*(9*state z i+lastDigit (state z i)) by
      rw [block]
      change 9*pureRun (state z i) l+lastDigit (state z i)=
        10^l*(9*state z i+lastDigit (state z i)) at eq
      nlinarith only [congrArg (fun v : ℕ => M z i*v) eq])
  unfold cutValue
  rw [show t-i=t-(i+l)+l by omega,pow_add]
  nlinarith only [congrArg (fun w : ℤ => D*10^(t-(i+l))*w) step]

theorem cut_actual_block {z t i j : ℕ} (prime : z.Prime) (D L0 : ℤ)
    (before : i+(j+1)≤t) (units : ∀ v < j, cofactor (state z i) v=1) :
    cutValue z t D L0 (i+(j+1)) = cutValue z t D L0 i +
      D*lastDigit (state z i)*(10^(t-i)-10^(t-(i+(j+1))))*M z i := by
  have step := actual_run_edge (iterate_prime prime i) j units
  rw [← pureRun_affine] at step
  apply cut_at_block D L0 before
  rw [cofactor_product_append,state_add,mul_assoc]
  exact congrArg (fun v => M z i*v) step

/-- The centering data are signed integers.  In applications γ is D times β. -/
theorem cut_at_first {z i h e : ℕ} (prime : z.Prime) (D L0 γ : ℤ)
    (units : ∀ k < i, cofactor z k=1)
    (prod : M z ((i+1)+h)=10^((i+1)+h)+e)
    (center : L0*10^((i+1)+h)+γ =
      9*D*e*state z ((i+1)+h)-D*10^((i+1)+h)*(9*((z:ℤ)-state z ((i+1)+h))+lastDigit z)) :
    cutValue z ((i+1)+h) D L0 (i+1) = e*L0-γ-D*lastDigit z*10^h := by
  have step := cut_actual_block (i:=0) prime D L0
    (show 0+(i+1)≤(i+1)+h by omega) units
  simp only [Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel_left] at step
  rw [step]
  have cast : (M z ((i+1)+h):ℤ)=10^((i+1)+h)+e := by exact_mod_cast prod
  unfold cutValue
  rw [cast,Nat.sub_zero]
  change 9*D*10^((i+1)+h)*1*(z:ℤ)-(9*D*state z ((i+1)+h)-L0)*(10^((i+1)+h)+e)+
    D*lastDigit z*(10^((i+1)+h)-10^h)*1=_
  nlinarith only [center]

/-- Once a cut is positive, its value pays for its entire prefix.
    Summing the remaining exponents gives the triangular number. -/
theorem positive_cut_tail {z t i : ℕ} {D L0 : ℤ}
    (prime : z.Prime) (den : 0<D) (before : i≤t) (pos : 0<cutValue z t D L0 i) :
    (M z t:ℤ) ≤ cutValue z t D L0 i * (1+81*D)^(t-i) *
      10^((t-i)*(t-i-1)/2) := by
  generalize hl : t-i=l
  induction l generalizing i with
  | zero =>
    have same : i=t := by omega
    subst i
    simpa using Int.le_of_dvd pos (cut_prefix_dvd D L0 before)
  | succ l ih =>
    have lt : i<t := by omega
    have rest : t-(i+1)=l := by omega
    have first := cut_step prime D L0 lt
    rw [rest] at first
    have more : 0<cutValue z t D L0 (i+1) := by rw [first]; positivity
    have close := ih lt more rest
    have pre := Int.le_of_dvd pos (cut_prefix_dvd D L0 before)
    have dig : (lastDigit (state z i) : ℤ)≤9 := by unfold lastDigit; omega
    have cap := mul_le_mul dig pre (by positivity) (by decide)
    have turn : cutValue z t D L0 (i+1) ≤
        cutValue z t D L0 i*(1+81*D)*10^l := by
      rw [first]
      have ten : (1:ℤ)≤10^l := one_le_pow₀ (by decide)
      nlinarith only [mul_le_mul_of_nonneg_left cap
        (show 0≤9*D*(10:ℤ)^l by positivity),mul_le_mul_of_nonneg_left ten pos.le]
    have triangle : (l+1)*(l+1-1)/2=l+l*(l-1)/2 := by
      cases l with
      | zero => decide
      | succ k =>
        rw [Nat.add_sub_cancel,Nat.add_sub_cancel]
        have pol : (k+1+1)*(k+1)=2*(k+1)+(k+1)*k := by ring
        omega
    refine close.trans ?_
    rw [triangle,pow_add,pow_succ]
    convert mul_le_mul_of_nonneg_right turn
      (show (0:ℤ)≤(1+81*D)^l*10^(l*(l-1)/2) by positivity) using 1 <;> ring

/-- From a negative cut at the first reduction to a positive cut a step
    later.  The remaining factors are the actual unrestricted orbit factors. -/
theorem actual_cut_triangular_bound {z s l : ℕ} {D L0 : ℤ} (prime : z.Prime)
    (den : 0<D) (big : 12≤M z s) (digit : 0<lastDigit (state z s))
    (neg : cutValue z (s+(l+1)) D L0 s<0)
    (low : -10*D*10^(l+1)≤cutValue z (s+(l+1)) D L0 s) :
    (M z (s+(l+1)):ℤ) ≤ 90*D^2*10^(l+1)*10^(l+1)*
      (1+81*D)^l*10^(l*(l-1)/2) := by
  let t := s+(l+1)
  have small : (M z s:ℤ)≤10*D*10^(l+1) := by
    have b := Int.le_of_dvd (neg_pos.mpr neg)
      (dvd_neg.mpr (cut_prefix_dvd (z:=z) D L0 (show s≤t by dsimp [t]; omega)))
    linarith
  have step := cut_step prime D L0 (show s<t by dsimp [t]; omega)
  have rem : t-(s+1)=l := by dsimp [t]; omega
  rw [rem] at step
  change cutValue z t D L0 s<0 at neg
  change -10*D*10^(l+1)≤cutValue z t D L0 s at low
  have minD : (1:ℤ)≤lastDigit (state z s) := by omega
  have maxD : (lastDigit (state z s):ℤ)≤9 := by unfold lastDigit; omega
  have b12 : (12:ℤ)≤M z s := by omega
  have lo := mul_le_mul minD b12 (by decide) (by positivity)
  have hi := mul_le_mul maxD small (by positivity) (by decide)
  have scale : (0:ℤ)<D*10^l := by positivity
  have first : 0<cutValue z t D L0 (s+1) := by
    rw [step]
    rw [pow_succ] at low
    nlinarith only [low,scale,mul_le_mul_of_nonneg_left lo scale.le]
  have upper : cutValue z t D L0 (s+1) ≤ 90*D^2*10^(l+1)*10^(l+1) := by
    rw [step]
    rw [pow_succ (10:ℤ) l] at hi ⊢
    nlinarith only [neg,mul_le_mul_of_nonneg_left hi scale.le,
      show (0:ℤ)≤D^2*(10^l)^2 by positivity]
  have follow := positive_cut_tail prime den (show s+1≤t by dsimp [t]; omega) first
  rw [rem] at follow
  exact follow.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right upper (by positivity)) (by positivity))

/-- Reduction modulo an actual cofactor of W+e.  The exponent can be any
    positive integer.  No cancellation of a nonunit is needed. -/
theorem cut_power_divisor {a p c x r u W e : ℤ} (k : ℕ)
    (linear : a ∣ p*x-c) (whole : a ∣ W+e) (powers : r*x^k=u*W) :
    a ∣ r*c^k+u*e*p^k := by
  have h : a ∣ (p*x)^k-c^k := by
    clear powers
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := dvd_mul_of_dvd_left ih (p*x)
      have h2 := dvd_mul_of_dvd_right linear (c^k)
      convert dvd_add h1 h2 using 1
      ring
  rw [mul_pow] at h
  convert dvd_sub (dvd_mul_of_dvd_right whole (u*p^k)) (dvd_mul_of_dvd_right h r) using 1
  nlinarith only [congrArg (fun v : ℤ => p^k*v) powers]

theorem cut_square_bound {a p c x r u W e : ℤ}
    (linear : a ∣ p*x-c) (whole : a ∣ W+e) (powers : r*x^2=u*W)
    (hr : 0<r) (hu : 0<u) (he : 0<e) (hp : 0<p) :
    a ≤ r*c^2+u*e*p^2 := by
  exact Int.le_of_dvd (by positivity) (cut_power_divisor 2 linear whole powers)

theorem cut_cube_bound {a p c x r u W e : ℤ}
    (linear : a ∣ p*x-c) (whole : a ∣ W+e) (powers : r*x^3=u*W)
    (hr : 0<r) (hu : 0<u) (he : 0<e) (hp : 0<p) (hc : 0<c) :
    a ≤ r*c^3+u*e*p^3 := by
  exact Int.le_of_dvd (by positivity) (cut_power_divisor 3 linear whole powers)


/-- Three reductions in the range 10^t = Q^2/X, X ≥ 1.  The two alternatives
    retain the larger common decimal power canceled from the square divisor.
    B is the positive integer at the penultimate cut divided by its prefix. -/
theorem three_cut_power_five {K U V B X c : ℤ}
    (hk : 1≤K) (hu : 1≤U) (hb : 1≤B) (hx : 1≤X)
    (budget : U*B≤K*X^2) (height : V≤K*c)
    (square : X*c≤K*(U*B)^2 ∨ U^2*c≤K*((U*B)^2+X)) :
    U*V≤2*K^5*X^5 := by
  have kp : 0<K := by omega
  have xp : 0<X := by omega
  have up : 0<U := by omega
  have bp : 0<B := by omega
  have sq := pow_le_pow_left₀ (by positivity : 0≤U*B) budget 2
  have small : U≤K*X^2 := (le_mul_of_one_le_right up.le hb).trans budget
  rcases square with left | right
  · have grow : X*V≤K^4*X^4 := by
      nlinarith only [mul_le_mul_of_nonneg_left height xp.le,
        mul_le_mul_of_nonneg_left left kp.le,
        mul_le_mul_of_nonneg_left sq (sq_nonneg K)]
    apply le_of_mul_le_mul_left _ xp
    calc
      X*(U*V) = U*(X*V) := by ring
      _ ≤ U*(K^4*X^4) := mul_le_mul_of_nonneg_left grow up.le
      _ ≤ K*X^2*(K^4*X^4) := mul_le_mul_of_nonneg_right small (by positivity)
      _ ≤ X*(2*K^5*X^5) := by nlinarith only [show 0≤K^5*X^6 by positivity]
  · have more : X≤K^2*X^4 := by
      exact le_trans (show X≤X^4 by simpa using pow_le_pow_right₀ hx (by decide : 1≤4))
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hk))
    have grow : U^2*V≤2*K^4*X^4 := by
      nlinarith only [mul_le_mul_of_nonneg_left height (sq_nonneg U),
        mul_le_mul_of_nonneg_left right kp.le,
        mul_le_mul_of_nonneg_left sq (sq_nonneg K),
        mul_le_mul_of_nonneg_left more (sq_nonneg K)]
    apply le_of_mul_le_mul_left _ up
    have extra : 1≤U*K*X := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hu hk) hx
    nlinarith only [grow,mul_le_mul_of_nonneg_left extra
      (show 0≤2*K^4*X^4 by positivity)]

theorem three_cut_length {h t C : ℕ} (short : t≤2*h)
    (bound : (10:ℕ)^h ≤ 10^C * (10^(2*h-t))^5) : 5*t≤9*h+C := by
  rw [← pow_mul,← pow_add] at bound
  have le : h≤C+(2*h-t)*5 := by
    by_contra! bad
    exact (not_lt_of_ge bound) (pow_lt_pow_right₀ (by decide) bad)
  omega


/-- Signed centering at 10H(y).  Q is 10^h.  The size premise is exactly
    the reverse of the obstruction considered in suffix_zero_length_obstruction. -/
theorem cut_sign_decimal {F D W a b e d Q C h w : ℤ}
    (den : 0<D) (width : 0<W) (ea : 0≤e) (large : 9*e≤W)
    (digit : d≤9) (last : 0≤w) (last9 : w≤9)
    (power : 0<Q) (pa : 0<a) (pb : 0<b) (cost : 0≤C)
    (word : a*b=W+e) (tail : 10*C≤9*h*b)
    (size : e*(81*h+90)<10*d*Q)
    (eq : W*F=9*D*e*a*C-(W+e)*D*(d*Q-e*w)) :
    -10*D*Q ≤ F ∧ F<0 := by
  have cost0 : 0≤9*D*e*a*C := by positivity
  have more : 9*e*a*C*10 < (W+e)*(10*d*Q-10*e*w) := by
    rw [← word]
    nlinarith only [mul_le_mul_of_nonneg_left tail (show 0≤9*e*a by positivity),
      mul_lt_mul_of_pos_left size (show 0<a*b by positivity),
      mul_le_mul_of_nonneg_left last9 (show 0≤10*e*a*b by positivity)]
  constructor
  · apply le_of_mul_le_mul_left _ width
    have allowance : (W+e)*(d*Q-e*w)≤10*W*Q := by
      nlinarith only [mul_le_mul_of_nonneg_right digit (show 0≤(W+e)*Q by positivity),
        mul_le_mul_of_nonneg_right large power.le, show 0≤(W+e)*e*w by positivity]
    nlinarith only [eq,cost0,mul_le_mul_of_nonneg_left allowance den.le]
  · apply lt_of_mul_lt_mul_left _ width.le
    nlinarith only [eq,mul_lt_mul_of_pos_left more den]

/-- The decimal denominator 10^u contributes u once at each of h+1 factors. -/
theorem cut_decimal_exponent {t l u : ℕ}
    (est : (10:ℤ)^t ≤ 90*(10^u)^2*10^(l+1)*10^(l+1)*
      (1+81*10^u)^l*10^(l*(l-1)/2)) :
    t ≤ 2+2*u+(l+1)+(l+1)+(2+u)*l+l*(l-1)/2 := by
  have cap : 1+81*(10:ℤ)^u ≤ 10^(2+u) := by
    rw [pow_add]
    have one : 1≤(10:ℤ)^u := one_le_pow₀ (by decide)
    linarith
  have part : (90:ℤ)*(10^u)^2 ≤ 10^(2+2*u) := by
    rw [pow_add, mul_comm 2 u, pow_mul]
    exact mul_le_mul_of_nonneg_right (by decide) (sq_nonneg _)
  have total : (10:ℤ)^t ≤ 10^(2+2*u+(l+1)+(l+1)+(2+u)*l+l*(l-1)/2) := by
    refine est.trans ?_
    rw [pow_add (10:ℤ) _ (l*(l-1)/2),pow_add (10:ℤ) _ ((2+u)*l),
      pow_add (10:ℤ) (2+2*u+(l+1)) (l+1),pow_add (10:ℤ) (2+2*u) (l+1),pow_mul (10:ℤ) (2+u) l]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) cap l) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right part (by positivity)) (by positivity)
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<10)).mp total


/-- If the first and second cuts are multiples of a and a*b, combine them
    before testing the same decimal power modulo a*b. -/
theorem two_cut_prefix_divisor {a b D d f J V K F G : ℤ}
    (first : F = K-D*d*(J*V)) (second : G = F+D*f*(J*V-V)*a)
    (div : a*b ∣ G) : a*b ∣ D*(a*f*(J-1)-d*J)*V+K := by
  convert div using 1
  rw [second, first]
  ring

/-- If an initial pure block ends with a prime factor of 10^n+1,
    its length is strictly less than 2n. At length at least n the order
    is exactly 2n. -/
theorem first_block_plus_one_order {z i n q : ℕ} (prime : z.Prime)
    (units : ∀ j < i, cofactor z j=1)
    (hq : q.Prime) (large : 3<q) (small : q<z)
    (factor : q ∣ M z (i+1)) (hit : q ∣ 10^n+1) (pos : 0<n) :
    i+1<2*n ∧ (n ≤ i+1 → 10^(2*n) ≡ 1 [MOD q] ∧
        ∀ v, 0<v → v < 2*n → ¬ (10^v ≡ 1 [MOD q])) := by
  have nine : ¬q ∣ 9 := by
    intro bad
    have sq : q ∣ 3*3 := bad
    rcases hq.dvd_mul.mp sq with d | d <;>
      have := Nat.le_of_dvd (by decide : 0<3) d <;> omega
  have run := actual_run_edge prime i units
  rw [← pureRun_affine] at run
  have divides := dvd_mul_of_dvd_left factor (state z (i+1))
  rw [run] at divides
  have states (j : ℕ) (le : j < i+1) : (pureRun z j).Prime ∧ q<pureRun z j := by
    refine ⟨?_,small.trans_le (seed_le_pureRun z j)⟩
    rw [← (actual_pure_prefix prime j (fun v hv => units v (by omega))).1]
    exact iterate_prime prime j
  constructor
  · by_contra! early
    exact no_short_return_in_run hq nine states divides (by omega) early
      (plus_one_return (by omega) hit).1
  · intro long
    exact double_first_return (by omega) hit fun v hv h =>
      no_short_return_in_run hq nine states divides hv (by omega)

end PrimeDynamics
