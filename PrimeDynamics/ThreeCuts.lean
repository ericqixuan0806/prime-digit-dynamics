import PrimeDynamics.CenteredCuts

namespace PrimeDynamics

/-- Two simultaneous binomial congruences, with both signs and both
    power indices left free.  Nothing is divided out of the modulus. -/
theorem binomial_pair_dvd {m p q X W e r u : ℤ} (j i : ℕ)
    (one : m ∣ p*X+q) (two : m ∣ W+e) (powers : r*X^j=u*W^i) :
    m ∣ r*(-q)^j-u*p^j*(-e)^i := by
  have power (a b : ℤ) (k : ℕ) (d : m ∣ a-b) : m ∣ a^k-b^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      convert dvd_add (dvd_mul_of_dvd_left ih a) (dvd_mul_of_dvd_right d (b^k)) using 1
      ring
  have h1 := power (p*X) (-q) j (by simpa using one)
  have h2 := power W (-e) i (by simpa using two)
  rw [mul_pow] at h1
  convert dvd_sub (dvd_mul_of_dvd_right h2 (u*p^j)) (dvd_mul_of_dvd_right h1 r) using 1
  nlinarith only [congrArg (fun w : ℤ => p^j*w) powers]

/-- First order at -1, without a primality or squarefree restriction. -/
theorem plus_one_first_order (Y : ℤ) (j : ℕ) :
    (Y+1)^2 ∣ Y^j-(-1)^j-(j:ℤ)*(-1)^(j-1)*(Y+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    cases j with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      push_cast at ih ⊢
      convert dvd_add (dvd_mul_of_dvd_left ih Y)
        (dvd_mul_right ((Y+1)^2) (((n:ℤ)+1)*(-1)^n)) using 1
      ring

/-- Accounting for the multiplicity of a common factor in the entire word. -/
theorem odd_plus_one_square_forces {Y C : ℤ} {j : ℕ} (odd : Odd j) (nil : Y+1≠0)
    (twice : (Y+1)^2 ∣ C*(Y^j+1)) : Y+1 ∣ C*(j:ℤ) := by
  obtain ⟨k,hk⟩ := odd
  have sign : (-1:ℤ)^j = -1 := by rw [hk,pow_succ,pow_mul]; norm_num
  have evenSign : (-1:ℤ)^(j-1) = 1 := by rw [hk,Nat.add_sub_cancel,pow_mul]; norm_num
  have first := plus_one_first_order Y j
  rw [sign,evenSign] at first
  have common : (Y+1)*(Y+1) ∣ (Y+1)*(C*(j:ℤ)) := by
    rw [← sq]
    convert dvd_sub twice (dvd_mul_of_dvd_right first C) using 1
    ring
  exact (mul_dvd_mul_iff_left nil).mp common

theorem common_plus_one_bound {a c Y G H : ℤ} {j : ℕ} (odd : Odd j)
    (large : 0<Y) (positive : 0<G*H*(j:ℤ))
    (first : Y+1 ∣ G*a) (last : Y+1 ∣ H*c) (whole : a*c ∣ Y^j+1) :
    Y+1 ≤ G*H*(j:ℤ) := by
  apply Int.le_of_dvd positive
  apply odd_plus_one_square_forces (Y:=Y) odd (by omega)
  rw [sq]
  refine dvd_trans (b:=G*H*(a*c)) ?_ (mul_dvd_mul (dvd_refl (G*H)) whole)
  convert mul_dvd_mul first last using 1
  ring

/-- Signed cut at the first division, multiplied by the initial decimal power. -/
theorem front_cut_divisor {a P Q e K d : ℤ}
    (cut : a ∣ K-d*Q) (word : a ∣ P*Q+e) : a ∣ K*P+d*e := by
  convert dvd_add (dvd_mul_of_dvd_left cut P) (dvd_mul_of_dvd_right word d) using 1
  ring

/-- The complete word yields an integer at the last block and a second,
    signed integer that is a multiple of the middle decimal power. -/
theorem three_cut_gap {a b c e P U V R H L γ : ℤ}
    (word : a*b*c=P*U*V+e)
    (endpoint : H*a*b*(V-1)=R*U*V+L*a*V+γ) :
    ∃ m : ℤ, γ*c+e*H=m*V ∧
      U*(H*P*(V-1)-R*c)=L*a*c-e*H+m := by
  refine ⟨U*(H*P*(V-1)-R*c)-L*a*c+e*H,?_,by ring⟩
  nlinarith only [congrArg (fun w : ℤ => c*w) endpoint,
    congrArg (fun w : ℤ => H*(V-1)*w) word]

theorem three_cut_zero_case {a c e V L H γ m : ℤ}
    (modulus : γ*c+e*H=m*V) (zero : L*a*c-e*H+m=0) :
    (L*a*V+γ)*c=e*H*(V-1) := by
  nlinarith only [modulus,congrArg (fun w : ℤ => V*w) zero]

theorem three_cut_zero_impossible {a c e V L H γ m w : ℤ}
    (modulus : γ*c+e*H=m*V) (zero : L*a*c-e*H+m=0)
    (pos : 0<e*H) (bigger : V<c) (cv : 0<c)
    (low : -w≤γ) (high : e*H+w≤L*a*V) : False := by
  have eq := three_cut_zero_case modulus zero
  have atLeast : e*H≤L*a*V+γ := by omega
  nlinarith only [eq,mul_le_mul_of_nonneg_right atLeast cv.le,
    mul_lt_mul_of_pos_left bigger pos,pos]


theorem three_cut_main_cancel {a b c e P U V f d H L K Z B : ℤ}
    (word : a*b*c=P*U*V+e)
    (second : a*b*B=((a*f-d)*U-a*f)*V+K)
    (last : c*L=H*V+Z)
    (constant : K*Z=e*L*B) :
    B*L*P*U*V = (((a*f-d)*U-a*f)*(H*V+Z)+K*H)*V := by
  nlinarith only [constant,congrArg (fun w : ℤ => B*L*w) word,
    congrArg (fun w : ℤ => (H*V+Z)*w) second,
    congrArg (fun w : ℤ => a*b*B*w) last]

theorem three_cut_rounding_obstruction {a f d P U V H L K Z B : ℤ}
    (combined : B*L*P*U*V=(((a*f-d)*U-a*f)*(H*V+Z)+K*H)*V)
    (rounded : H*V*(a*f-d)=B*L*P)
    (pos : 0<V) (hp : 0<H) (zp : 0<Z) (up : 0<U)
    (dp : 0<d) (ap : 0<a*f) (tiny : 2*U*Z≤H*V) (bound : 2*K<a*f*V) : False := by
  have need : B*L*P*U=((a*f-d)*U-a*f)*(H*V+Z)+K*H := by
    apply mul_right_cancel₀ (ne_of_gt pos)
    nlinarith only [combined]
  nlinarith only [need,congrArg (fun v : ℤ => U*v) rounded,
    mul_le_mul_of_nonneg_left tiny ap.le,mul_lt_mul_of_pos_left bound hp,
    show 0<d*U*Z by positivity,show 0<a*f*Z by positivity]

theorem three_cut_middle_divisor {H b F J X V Z c b0 : ℤ}
    (first : H*b*(V-1)=J*Z+F*V) (word : b*c=b0*(X*Z+1)) :
    b ∣ b0*(F*X*V-J) := by
  refine ⟨b0*X*H*(V-1)-J*c,?_⟩
  nlinarith only [congrArg (fun v : ℤ => b0*X*v) first,
    congrArg (fun v : ℤ => J*v) word]

theorem three_cut_middle_end {G b F J X V : ℤ}
    (first : G*b*(V-1)=J*(X-1)+F*V) (powers : V ∣ X) : V ∣ G*b-J := by
  obtain ⟨r,hr⟩ := powers
  refine ⟨G*b-F-J*r,?_⟩
  nlinarith only [first,congrArg (fun v : ℤ => J*v) hr]


/-- Complete three-block identity, supplied directly by the three pure
    prefixes, the cut center, and the terminal product on the original orbit. -/
theorem actual_three_cut_equation {z i j k e : ℕ} (prime : z.Prime)
    (D L γ : ℤ) (first : ∀ v < i, cofactor z v=1)
    (middle : ∀ v < j, cofactor (state z (i+1)) v=1)
    (last : ∀ v < k, cofactor (state z ((i+1)+(j+1))) v=1)
    (product : M z ((i+1)+((j+1)+(k+1)))=10^((i+1)+((j+1)+(k+1)))+e)
    (center : let t := (i+1)+((j+1)+(k+1))
              L*10^t+γ=9*D*e*state z t-D*10^t*(9*((z:ℤ)-state z t)+lastDigit z)) :
    let s := i+1
    let r := s+(j+1)
    D*lastDigit (state z r)*M z r*((10:ℤ)^(k+1)-1) =
      (L*10^s-D*M z s*lastDigit (state z s)+D*lastDigit z)*
        10^(j+1)*10^(k+1)+D*M z s*lastDigit (state z s)*10^(k+1)+γ := by
  let t := (i+1)+((j+1)+(k+1))
  have one := cut_at_first prime D L γ first product center
  have two := cut_actual_block prime D L
    (show i+1+(j+1)≤t by dsimp [t]; omega) middle
  have three := cut_actual_block prime D L
    (show i+1+(j+1)+(k+1)≤t by dsimp [t]; omega) last
  rw [show i+1+(j+1)+(k+1)=t by dsimp [t]; omega,cut_at_end,
    Nat.sub_self,pow_zero,show t-(i+1+(j+1))=k+1 by dsimp [t]; omega] at three
  rw [show t-(i+1+(j+1))=k+1 by dsimp [t]; omega,
    show t-(i+1)=(j+1)+(k+1) by dsimp [t]; omega,
    pow_add (10:ℤ) (j+1) (k+1)] at two
  rw [pow_add (10:ℤ) (j+1) (k+1)] at one
  have word : (M z t:ℤ)=10^(i+1)*10^(j+1)*10^(k+1)+e := by
    dsimp [t]
    rw [product]
    push_cast
    rw [pow_add (10:ℤ) (i+1) ((j+1)+(k+1)),pow_add (10:ℤ) (j+1) (k+1)]
    ring
  dsimp only
  nlinarith only [one,two,three,congrArg (fun v : ℤ => L*v) word]

end PrimeDynamics
