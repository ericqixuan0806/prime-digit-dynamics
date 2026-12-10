import PrimeDynamics.GridLimit
import PrimeDynamics.FirstDescentDuration

namespace PrimeDynamics

/-- The modulus comes from the final pure block; the excess and the prefix product
    come from the complete word, including every earlier nonunit edge. -/
theorem actual_terminal_product_dvd {z s j e : ℕ} (prime : z.Prime)
    (units : ∀ i < j, cofactor (state z s) i = 1)
    (excess : M z (s+(j+1)) = 10^(s+(j+1))+e) :
    (10:ℤ)^(j+1) ∣ 9*(e:ℤ)*state z (s+(j+1)) +
      (M z s : ℤ)*lastDigit (state z s) := by
  let x := state z s
  let y := state z (s+(j+1))
  let u := M x (j+1)
  let a := M z s
  let f := lastDigit x
  have last : u*y = pureRun x (j+1) := by
    dsimp only [u,y,x]
    rw [state_add,pureRun_affine]
    exact actual_run_edge (iterate_prime prime s) j units
  have shift := pureRun_scaled_shift x 0 (j+1)
  simp only [Nat.zero_add] at shift
  change 9*pureRun x (j+1)+f=10^(j+1)*(9*x+f) at shift
  rw [← last] at shift
  have prod : a*u=10^s*10^(j+1)+e := by
    simpa only [a,u,x,cofactor_product_append,pow_add] using excess
  have scaled : 9*((u:ℤ)*y)+f=(10:ℤ)^(j+1)*(9*x+f) := by exact_mod_cast shift
  have entire : (a:ℤ)*u=(10:ℤ)^s*10^(j+1)+e := by exact_mod_cast prod
  refine ⟨(a:ℤ)*(9*x+f)-9*(10:ℤ)^s*y,?_⟩
  change 9*(e:ℤ)*y+a*f=_
  nlinarith only [congrArg (fun v : ℤ => a*v) scaled, congrArg (fun v : ℤ => 9*(y:ℤ)*v) entire]

/-- Subtracting the rational height leaves a signed integer on the same grid. -/
theorem centered_terminal_dvd {h K : ℕ} {e y a f B N : ℤ}
    (last : (10:ℤ)^h ∣ 9*e*y+a*f) :
    (10:ℤ)^(min h K) ∣ e*(9*B*y-N*10^K)+B*a*f := by
  have left := (pow_dvd_pow (10:ℤ) (min_le_left h K)).trans last
  have right := pow_dvd_pow (10:ℤ) (min_le_right h K)
  convert dvd_sub (dvd_mul_of_dvd_right left B) (dvd_mul_of_dvd_right right (e*N)) using 1
  ring

/-- An integer multiple strictly between two adjacent nonzero grid points vanishes. -/
theorem centered_terminal_rigidity {q w : ℤ} (multiple : q ∣ w) (small : |w|<q) : w=0 := by
  obtain ⟨n,rfl⟩ := multiple
  have pos : 0<q := lt_of_le_of_lt (abs_nonneg _) small
  rw [abs_mul,abs_of_pos pos] at small
  by_contra nonzero
  have nz : n≠0 := fun h => nonzero (by simp [h])
  have mag : 1≤|n| := by have := abs_pos.mpr nz; omega
  nlinarith only [small,mul_le_mul_of_nonneg_left mag pos.le]

/-- Exact two-block equation, with the first block's cofactor retained. -/
theorem two_block_gap_identity {z x y s h a b e : ℕ} (down : y≤z)
    (first : a*x=pureRun z s) (last : b*y=pureRun x h) (total : a*b=10^(s+h)+e) :
    9*e*y+10^h*lastDigit z+a*lastDigit x =
      10^s*10^h*(9*(z-y)+lastDigit z)+10^h*a*lastDigit x := by
  have hs := pureRun_scaled_shift z 0 s
  have ht := pureRun_scaled_shift x 0 h
  simp only [Nat.zero_add] at hs ht
  change 9*pureRun z s+lastDigit z=10^s*(9*z+lastDigit z) at hs
  change 9*pureRun x h+lastDigit x=10^h*(9*x+lastDigit x) at ht
  rw [← first] at hs
  rw [← last] at ht
  rw [pow_add] at total
  have sum := Nat.sub_add_cancel down
  nlinarith only [congrArg (fun n : ℕ => 10^h*n) hs, congrArg (fun n : ℕ => a*n) ht,
    congrArg (fun n : ℕ => 9*n*y) total, congrArg (fun n : ℕ => 9*10^s*10^h*n) sum]

/-- Cross-multiplication exposes a second discrete error when the first block is longer. -/
theorem two_block_complement {P Q a b e f d α β : ℚ}
    (word : a*b=P*Q+e) (gap : f*a*(Q-1)=α*P*Q+d*Q+β) :
    (α*b-f*(Q-1))*P*Q=e*f*(Q-1)-b*(d*Q+β) := by
  nlinarith only [congrArg (fun v : ℚ => f*(Q-1)*v) word, congrArg (fun v : ℚ => b*v) gap]

/-- Evaluation at the root of an integral linear divisor of a positive quadratic,
    after clearing denominators. The resulting upper bound is independent of Q. -/
theorem balanced_linear_divisor_bound {a A B u E Q : ℤ}
    (linear : a ∣ A*Q+B) (quadratic : a ∣ u*Q^2+E) (positive : 0<u*B^2+E*A^2) :
    a≤u*B^2+E*A^2 := by
  obtain ⟨l,hl⟩ := linear
  obtain ⟨v,hv⟩ := quadratic
  apply Int.le_of_dvd positive
  refine ⟨A^2*v-u*(A*Q-B)*l,?_⟩
  nlinarith only [congrArg (fun w : ℤ => A^2*w) hv, congrArg (fun w : ℤ => u*(A*Q-B)*w) hl]

/-- A uniform estimate for a whole first descent, also usable when the valley limit is zero. -/
theorem complete_excess_gap {z t e : ℕ} (prime : z.Prime) (down : state z t≤z)
    (product : M z t=10^t+e) : 10^t*(z-state z t) ≤ e*state z t := by
  have affine := affine_identity prime t
  rw [product] at affine
  have split := congrArg (fun w : ℕ => 10^t*w) (Nat.sub_add_cancel down)
  nlinarith only [affine,split,Nat.zero_le (C z t)]

/-- Both terminal edges are derived from actual orbit segments. -/
theorem actual_two_block_gap_identity {z i j e : ℕ} (prime : z.Prime)
    (first : ∀ k < i, cofactor z k=1)
    (last : ∀ k < j, cofactor (state z (i+1)) k=1)
    (total : M z ((i+1)+(j+1))=10^((i+1)+(j+1))+e)
    (down : state z ((i+1)+(j+1))≤z) :
    let x := state z (i+1)
    let y := state z ((i+1)+(j+1))
    let a := M z (i+1)
    9*e*y+10^(j+1)*lastDigit z+a*lastDigit x =
      10^(i+1)*10^(j+1)*(9*(z-y)+lastDigit z)+10^(j+1)*a*lastDigit x := by
  have fst := actual_run_edge prime i first
  have lst := actual_run_edge (iterate_prime prime (i+1)) j last
  rw [← pureRun_affine] at fst lst
  change M (state z (i+1)) (j+1)*state (state z (i+1)) (j+1) = pureRun (state z (i+1)) (j+1) at lst
  rw [← state_add] at lst
  rw [cofactor_product_append] at total
  exact two_block_gap_identity down fst lst total

/-- From exponent one onwards the powers have period six modulo 2·3·5·7·11·13. -/
theorem seven_excess_coprime_small (n : ℕ) : Nat.Coprime (10^(n+1)+7) 30030 := by
  have period (k : ℕ) : 10^(k+7)+7 ≡ 10^(k+1)+7 [MOD 30030] := by
    rw [pow_add,pow_add]
    exact ((show 10^7 ≡ 10^1 [MOD 30030] by decide).mul_left (10^k)).add_right 7
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<6
    · interval_cases n <;> decide
    · have previous := ih (n-6) (by omega)
      have eq : n+1=(n-6)+7 := by omega
      rw [Nat.coprime_iff_gcd_eq_one,eq,(period (n-6)).gcd_eq]
      exact previous

private theorem seven_grid_table : ∀ (a : Fin 22) (f w : Fin 10),
    Nat.Coprime a.val 30030 → (f.val=3 ∨ f.val=9) →
    (w.val=1 ∨ w.val=3 ∨ w.val=7 ∨ w.val=9) →
    a.val*f.val≤7*w.val → (a.val*f.val)%10=(7*w.val)%10 → a.val=1 := by decide

theorem seven_grid_prefix_unit {a f w n : ℕ} (factor : a ∣ 10^(n+1)+7)
    (digit : f=3 ∨ f=9) (endDigit : w=1 ∨ w=3 ∨ w=7 ∨ w=9)
    (small : a*f≤7*w) (same : (a*f)%10=(7*w)%10) : a=1 := by
  have cap : w≤9 := by omega
  have bound : a<22 := by rcases digit with h|h <;> rw [h] at small <;> omega
  exact seven_grid_table ⟨a,bound⟩ ⟨f,by omega⟩ ⟨w,by omega⟩
    ((seven_excess_coprime_small n).coprime_dvd_left factor) digit endDigit small same

/-- A bounded last block cannot close a long first block with no digit carry at its endpoints
    if the excess times its starting digit is too small. -/
theorem short_tail_no_carry {Q b e f d w : ℕ} (nontrivial : 1<Q)
    (last : Q<b) (noCarry : e*w=d) (small : e*f≤Q*d) (digit : 0<d)
    (bound : d*Q*b≤e*w*b+e*f*(Q-1)) : False := by
  rw [noCarry] at bound
  have positive : 0<Q-1 := by omega
  have expand := congrArg (fun v : ℕ => d*b*v) (Nat.sub_add_cancel (show 1≤Q by omega))
  have mid : b*d*(Q-1)≤e*f*(Q-1) := by nlinarith only [bound,expand]
  have lim := Nat.le_of_mul_le_mul_right mid positive
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right last digit)) (lim.trans small)

private theorem small_coprime_table : ∀ b : Fin 17, Nat.Coprime b.val 30030 → b.val≤1 := by decide

theorem seven_short_tail {h b f d w n : ℕ} (pos : 0<h) (large : 10^h<b)
    (factor : b ∣ 10^(n+1)+7) (head : d=3 ∨ d=9) (digit : f≤9)
    (endDigit : w=1 ∨ w=3 ∨ w=7 ∨ w=9) (carry : (7*w)%10=d)
    (bound : d*10^h*b≤7*w*b+7*f*(10^h-1)) :
    h=1 ∧ d=3 ∧ w=9 ∧ 17≤b := by
  have ten : 10≤10^h := by simpa using (Nat.pow_le_pow_right (by decide : 0<10) (show 1≤h by omega))
  have bmin : 17≤b := by
    by_contra! small
    have contradiction := small_coprime_table ⟨b,small⟩ ((seven_excess_coprime_small n).coprime_dvd_left factor)
    change b≤1 at contradiction
    omega
  have cmp : 10^h-1≤b := by omega
  have allowance := Nat.mul_le_mul_left (7*f) cmp
  have scaled : d*10^h*b≤(7*w+7*f)*b := by nlinarith only [bound,allowance]
  have lim := Nat.le_of_mul_le_mul_right scaled (show 0<b by omega)
  have length : h=1 := by
    by_contra! no
    have hundred := Nat.pow_le_pow_right (by decide : 0<10) (show 2≤h by omega)
    change 100≤10^h at hundred
    rcases head with hd|hd <;> rw [hd] at lim <;> omega
  subst h
  norm_num at bound
  rcases head with hd|hd
  · exact ⟨rfl,hd,by omega,bmin⟩
  · have final : w=7 := by omega
    rw [hd,final] at bound
    omega

/-- A zero valley limit eventually rules out every complete word of bounded excess
    whose duration is within a fixed amount of its transfer index. -/
theorem zero_valley_complete_duration {p : ℕ} (prime : p.Prime) (zero : valleyLimit p=0)
    (E B : ℕ) : ∀ᶠ k in Filter.atTop, ∀ z t e : ℕ, z.Prime →
    state z t<z → state z t≤valleyHead p k → M z t=10^t+e → e≤E → ¬ k+1≤t+B := by
  let W := E*10^B
  have limit := (normalizedValley_tendsto prime).const_mul (W:ℝ)
  rw [zero,mul_zero] at limit
  have tiny := (tendsto_order.mp limit).2 1 (by norm_num)
  filter_upwards [tiny] with k small
  intro z t e hz lower endpoint product bounded long
  have gap := complete_excess_gap hz lower.le product
  have one := Nat.mul_le_mul_left (10^t) (show 1≤z-state z t by omega)
  have amount : 10^t≤e*state z t := by simpa only [Nat.mul_one] using one.trans gap
  have digit : lastDigit (valleyValue p k)≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have head := valleyHead_le prime k
  unfold digitExtend at head
  have height : state z t≤10*(valleyValue p k+1) := by omega
  have powers := Nat.pow_le_pow_right (by decide : 0<10) long
  have pay := Nat.mul_le_mul_right (10^B) (amount.trans (Nat.mul_le_mul bounded height))
  rw [pow_succ,pow_add] at powers
  have plain : 10^k≤W*(valleyValue p k+1) := by
    apply Nat.le_of_mul_le_mul_right (c := 10) _ (by decide)
    dsimp [W]
    nlinarith only [powers,pay]
  change (W:ℝ)*(((valleyValue p k:ℝ)+1)/10^k)<1 at small
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : (0:ℝ)<10^k),one_mul] at small
  exact (not_lt_of_ge (show (10:ℝ)^k≤W*((valleyValue p k:ℝ)+1) by exact_mod_cast plain)) small

end PrimeDynamics
