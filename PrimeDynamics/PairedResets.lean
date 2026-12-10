import PrimeDynamics.TwoBlockDescent

namespace PrimeDynamics

theorem excess_seven_avoids_17671 (t : ℕ) : ¬ 17671 ∣ 10^t+7 := by
  intro hit
  have rem := Nat.mod_eq_zero_of_dvd hit
  have same : 10^t ≡ 17664 [MOD 17671] := by change 10^t%17671=17664%17671; omega
  have contradicts := same.pow 215
  rw [← pow_mul,mul_comm t 215,pow_mul] at contradicts
  have one := (show 10^215 ≡ 1 [MOD 17671] by decide).pow t
  have mismatch := one.symm.trans contradicts
  rw [one_pow] at mismatch
  exact (by decide : ¬ (1 ≡ 17664^215 [MOD 17671])) mismatch

private def ResetPair (n f b q : ℕ) : Prop :=
  b*q=n ∧ (9*b)%10=f ∧ q%21=10 ∧ 17≤b ∧ Nat.Coprime b 30030 ∧ b≠17671

private def checkPairIndex (j f i : ℕ) : Prop :=
  let n := 10^(j+1)+21*f
  let b := 210*i+(21*9*f+190*10^j)%210
  let q := 210*i+199
  ¬ ResetPair n f b (n/b) ∧ ¬ ResetPair n f (n/q) q

private def searchRows (j : ℕ) : ℕ :=
  if j<8 then 1 else if j=8 then 4 else if j=9 then 10 else 31

private theorem search_cap : ∀ j : Fin 11, 10^(j.val+1)+189<(10500*searchRows j.val)^2 := by
  unfold searchRows
  decide

set_option maxRecDepth 12000
set_option maxHeartbeats 9000000

private def tableAt (j f : ℕ) : Prop :=
  ∀ (row : Fin (searchRows j)) (col : Fin 50), checkPairIndex j f (50*row.val+col.val)

private def allDigitsAt (j : ℕ) : Prop := tableAt j 1 ∧ tableAt j 3 ∧ tableAt j 7 ∧ tableAt j 9

private theorem first_rows : ∀ j : Fin 8, allDigitsAt j.val := by
  unfold allDigitsAt tableAt searchRows checkPairIndex ResetPair
  decide

private theorem ninth_row : allDigitsAt 8 := by
  unfold allDigitsAt tableAt searchRows checkPairIndex ResetPair
  decide

private theorem tenth_row : allDigitsAt 9 := by
  unfold allDigitsAt tableAt searchRows checkPairIndex ResetPair
  decide

private theorem eleventh_row : allDigitsAt 10 := by
  unfold allDigitsAt tableAt searchRows checkPairIndex ResetPair
  decide

private theorem reset_pair_table_checked {j f : ℕ} (window : j<11)
    (digit : f=1 ∨ f=3 ∨ f=7 ∨ f=9) : tableAt j f := by
  have row : allDigitsAt j := by
    by_cases small : j<8
    · exact first_rows ⟨j,small⟩
    · have ix : j=8 ∨ j=9 ∨ j=10 := by omega
      rcases ix with rfl|rfl|rfl
      · exact ninth_row
      · exact tenth_row
      · exact eleventh_row
  rcases digit with rfl|rfl|rfl|rfl
  · exact row.1
  · exact row.2.1
  · exact row.2.2.1
  · exact row.2.2.2

private theorem factor_last_digit : ∀ (b q f : Fin 10),
    (f.val=1 ∨ f.val=3 ∨ f.val=7 ∨ f.val=9) → (9*b.val)%10=f.val →
    (b.val*q.val)%10=f.val → q.val=9 := by decide

/-- The fixed denominator and the two endpoint equations locate each positive
    factor in one residue class modulo 210. -/
theorem paired_factor_classes {j f b q : ℕ} (digit : f=1 ∨ f=3 ∨ f=7 ∨ f=9)
    (atEnd : (9*b)%10=f) (phase : q%21=10) (prod : b*q=10^(j+1)+21*f) :
    b%210=(21*9*f+190*10^j)%210 ∧ q%210=199 := by
  have ph : q ≡ 10 [MOD 21] := phase
  have same : b*10 ≡ 10^j*10 [MOD 21] := by
    calc
      b*10 ≡ b*q [MOD 21] := ph.symm.mul_left b
      _ = 10^(j+1)+21*f := prod
      _ ≡ 10^j*10 [MOD 21] := by change _%21=_%21; rw [pow_succ]; omega
  have b21 := Nat.ModEq.cancel_right_of_coprime (by decide : Nat.gcd 21 10=1) same
  change b%21=10^j%21 at b21
  have b10 : b%10=9*f%10 := by omega
  have rem10 : ((b%10)*(q%10))%10=f := by
    rw [← Nat.mul_mod,prod,pow_succ]
    omega
  have q10 := factor_last_digit ⟨b%10,by omega⟩ ⟨q%10,by omega⟩ ⟨f,by omega⟩ digit
    (by change (9*(b%10))%10=f; omega) rem10
  change q%10=9 at q10
  constructor
  · apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 10 21)).mp
    change b%10=_%10 ∧ b%21=_%21
    constructor <;> omega
  · change q ≡ 199 [MOD 10*21]
    apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 10 21)).mp
    exact ⟨q10,phase⟩

/-- One factor is below 316228; the table covers both possible smaller factors.
    The exponent of the complete cofactor product is unrestricted. -/
theorem eleven_reset_denominator_obstruction {j f b q t : ℕ} (window : j<11)
    (digit : f=1 ∨ f=3 ∨ f=7 ∨ f=9) (large : 17≤b)
    (factor : b ∣ 10^(t+1)+7) (atEnd : (9*b)%10=f) (phase : q%21=10)
    (prod : b*q=10^(j+1)+21*f) : False := by
  have cop := (seven_excess_coprime_small t).coprime_dvd_left factor
  have avoid : b≠17671 := fun equal => excess_seven_avoids_17671 (t+1) (equal ▸ factor)
  have pair : ResetPair (10^(j+1)+21*f) f b q := ⟨prod,atEnd,phase,large,cop,avoid⟩
  obtain ⟨bcode,qcode⟩ := paired_factor_classes digit atEnd phase prod
  have table (i : ℕ) (small : i<50*searchRows j) : checkPairIndex j f i := by
    have part := reset_pair_table_checked window digit
      ⟨i/50,by omega⟩ ⟨i%50,by omega⟩
    change checkPairIndex j f (50*(i/50)+i%50) at part
    rwa [Nat.div_add_mod] at part
  have cap := search_cap ⟨j,window⟩
  change 10^(j+1)+189<(10500*searchRows j)^2 at cap
  by_cases small : b<10500*searchRows j
  · let i := b/210
    have place : 210*i+(21*9*f+190*10^j)%210=b := by dsimp [i]; omega
    have divide : (10^(j+1)+21*f)/b=q := by rw [← prod,Nat.mul_div_cancel_left _ (by omega)]
    have look := table i (by dsimp [i]; omega)
    unfold checkPairIndex at look
    have exclude := look.1
    rw [place,divide] at exclude
    exact exclude pair
  · have qs : q<10500*searchRows j := by
      by_contra! no
      have high := Nat.mul_le_mul (le_of_not_gt small) no
      rw [sq] at cap
      omega
    let i := q/210
    have place : 210*i+199=q := by dsimp [i]; omega
    have divide : (10^(j+1)+21*f)/q=b := by rw [← prod,Nat.mul_div_cancel _ (by omega)]
    have look := table i (by dsimp [i]; omega)
    unfold checkPairIndex at look
    have exclude := look.2
    rw [place,divide] at exclude
    exact exclude pair

/-- Eliminate the same limiting height from the two exact endpoint equations. -/
theorem paired_reset_difference {b v y N c f : ℤ} {r : ℕ}
    (old : N=63*b*v+c) (new : 10^r*N=63*b*y+30*b-63*f) :
    63*b*(10^r*v-y)=30*b-63*f-10^r*c := by
  nlinarith only [congrArg (fun w : ℤ => 10^r*w) old,new]

theorem paired_reset_numerator {b n c f : ℤ} {r : ℕ} (cop : ¬ 3 ∣ b)
    (digit : c=1 ∨ c=3 ∨ c=9)
    (phase : 63*b*n=30*b-63*f-10^r*c) :
    c=3 ∧ ∃ q : ℤ, b*q=10^r+21*f ∧ q%21=10 := by
  have period : (10:ℤ)^r % 9 = 1 := by
    clear phase
    induction r with
    | zero => decide
    | succ r ih => rw [pow_succ,Int.mul_emod,ih]; decide
  have eq : (10:ℤ)^r*c=30*b-63*(f+b*n) := by nlinarith only [phase]
  have small : c=3 := by
    rcases digit with h|h|h
    · rw [h,mul_one] at eq
      omega
    · exact h
    · rw [h] at eq
      omega
  refine ⟨small,10-21*n,?_,by omega⟩
  rw [small] at phase
  nlinarith only [phase]

/-- All signed height offsets are allowed. Under the actual digit and full-product
    hypotheses, none of the eleven offsets can link the two claimed exact endpoints. -/
theorem exact_paired_resets_impossible {j f b t : ℕ} {v y c : ℤ} (window : j<11)
    (digit : f=1 ∨ f=3 ∨ f=7 ∨ f=9) (large : 17≤b)
    (factor : b ∣ 10^(t+1)+7) (atEnd : (9*b)%10=f)
    (oldDigit : c=1 ∨ c=3 ∨ c=9)
    (paired : 63*(b:ℤ)*(10^(j+1)*v-y)=30*b-63*f-10^(j+1)*c) : False := by
  have cop := (seven_excess_coprime_small t).coprime_dvd_left factor
  have noThree : ¬ (3:ℤ) ∣ (b:ℤ) := by
    intro yes
    have divides : 3 ∣ b := by exact_mod_cast yes
    have common := Nat.dvd_gcd divides (by decide : 3 ∣ 30030)
    rw [cop.gcd_eq_one] at common
    exact (by decide : ¬ 3 ∣ 1) common
  obtain ⟨_,q,prod,phase⟩ := paired_reset_numerator noThree oldDigit paired
  have positive : (0:ℤ)<10^(j+1)+21*(f:ℤ) := by positivity
  have qpos : 0≤q := by
    by_contra! bad
    have neg := mul_nonpos_of_nonneg_of_nonpos (show 0≤(b:ℤ) by positivity) bad.le
    linarith
  lift q to ℕ using qpos
  exact eleven_reset_denominator_obstruction window digit large factor atEnd
    (by exact_mod_cast phase) (by exact_mod_cast prod)

/-- In these eleven transfers the single-reduction candidate can occur arithmetically
    only at offset six, where the independent long-block obstruction T18 applies. -/
theorem single_endpoint_phase_table : ∀ (j : Fin 11) (c f : Fin 10),
    (c.val=1 ∨ c.val=3 ∨ c.val=9) → (f.val=3 ∨ f.val=9) →
    (10^(j.val+1)*c.val)%63=f.val%63 → j.val+1=6 := by decide

end PrimeDynamics
