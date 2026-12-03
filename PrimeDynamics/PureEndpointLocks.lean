import PrimeDynamics.EndpointLoss

namespace PrimeDynamics

private def pureResidue (q r d : ℕ) : ℕ → ℕ
  | 0 => r
  | i+1 => (10*pureResidue q r d i+d)%q

private theorem pureRun_residue (x q i : ℕ) :
    pureRun x i % q = pureResidue q (x%q) (lastDigit x%q) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (10*pureRun x i+lastDigit (pureRun x i))%q=_
    rw [pureRun_digit,pureResidue,← ih]
    simp [Nat.add_mod,Nat.mul_mod]

def RunResidueLock (q L : ℕ) : Prop :=
  ∀ (r : Fin q) (b : Bool), let d : ℕ := if b then 9 else 3
    (∀ i : Fin L, pureResidue q r.val (d%q) i.val ≠ 0) → (9*r.val+d)%q=0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
theorem five_run_residue_locks : RunResidueLock 7 6 ∧ RunResidueLock 17 16 ∧
    RunResidueLock 19 18 ∧ RunResidueLock 23 22 ∧ RunResidueLock 29 28 := by
  unfold RunResidueLock
  decide

theorem primeRun_height_dvd {x q L : ℕ} (prime : q.Prime) (cop : Nat.Coprime q 10)
    (small : q<x) (digit : lastDigit x=3 ∨ lastDigit x=9) (test : RunResidueLock q L)
    (pr : ∀ i < L, (pureRun x i).Prime) (k : ℕ) : q ∣ decimalHeight (pureRun x k) := by
  have avoid (i : Fin L) : pureResidue q (x%q) (lastDigit x%q) i.val ≠ 0 := by
    rw [← pureRun_residue]
    intro h
    have lt := small.trans_le (seed_le_pureRun x i)
    rcases (Nat.dvd_prime (pr i i.isLt)).mp (Nat.dvd_iff_mod_eq_zero.mpr h) with bad | bad
    · exact prime.ne_one bad
    · omega
  let r : Fin q := ⟨x%q,Nat.mod_lt _ prime.pos⟩
  have found : (9*(x%q)+lastDigit x)%q=0 := by
    rcases digit with d | d
    · simpa [r,d] using test r false (by simpa [d] using avoid)
    · simpa [r,d] using test r true (by simpa [d] using avoid)
  have div : q ∣ 9*x+lastDigit x := Nat.dvd_iff_mod_eq_zero.mpr (by
    simpa [Nat.add_mod,Nat.mul_mod] using found)
  rw [← decimalHeight_scaled] at div
  induction k with
  | zero => exact cop.dvd_of_dvd_mul_left div
  | succ k ih =>
    change q ∣ decimalHeight (digitExtend (pureRun x k))
    rw [decimalHeight_extend]
    exact dvd_mul_of_dvd_right ih 10

/-- The point may occur anywhere inside the certified run. -/
def InPure28 (z : ℕ) : Prop := ∃ x k : ℕ, x.Prime ∧ 29<x ∧ k<28 ∧
  (∀ i < 27, cofactor x i=1) ∧ state x k=z

theorem pure28_height (z : ℕ) (member : InPure28 z) :
    z.Prime ∧ (lastDigit z=3 ∨ lastDigit z=9) ∧ 4524261 ∣ decimalHeight z := by
  obtain ⟨x,k,hx,large,before,units,rfl⟩ := member
  have reg := regular_in_long_run hx (by omega) (by decide : 5 ≤ 27) units k (by omega)
  have source := (regular_in_long_run hx (by omega) (by decide : 5 ≤ 27) units 0 (by decide)).1
  have digit : lastDigit x=3 ∨ lastDigit x=9 := source
  have path (i : ℕ) (bound : i ≤ 27) : state x i=pureRun x i :=
    (actual_pure_prefix hx i (fun a ha => units a (by omega))).1
  have locked (q L : ℕ) (hq : q.Prime) (cop : q.Coprime 10) (sq : q≤29)
      (limit : L≤28) (t : RunResidueLock q L) : q ∣ decimalHeight (state x k) := by
    rw [path k (by omega)]
    exact primeRun_height_dvd hq cop (by omega) digit t
      (fun i hi => (path i (by omega)) ▸ iterate_prime hx i) k
  obtain ⟨a,b,c,d,f⟩ := five_run_residue_locks
  have h3 : 3 ∣ decimalHeight (state x k) := by
    have eq := decimalHeight_scaled (state x k)
    rcases reg.1 with h | h <;> rw [h] at eq <;> omega
  have h7 := locked 7 6 (by decide) (by decide) (by decide) (by decide) a
  have h17 := locked 17 16 (by decide) (by decide) (by decide) (by decide) b
  have h19 := locked 19 18 (by decide) (by decide) (by decide) (by decide) c
  have h23 := locked 23 22 (by decide) (by decide) (by decide) (by decide) d
  have h29 := locked 29 28 (by decide) (by decide) (by decide) (by decide) f
  have ab := (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd h3 h7
  have abc := (by decide : Nat.Coprime 21 17).mul_dvd_of_dvd_of_dvd ab h17
  have abcd := (by decide : Nat.Coprime 357 19).mul_dvd_of_dvd_of_dvd abc h19
  have abcde := (by decide : Nat.Coprime 6783 23).mul_dvd_of_dvd_of_dvd abcd h23
  exact ⟨iterate_prime hx k,reg.1,
    (by decide : Nat.Coprime 156009 29).mul_dvd_of_dvd_of_dvd abcde h29⟩

private theorem pure28_gap_arithmetic {z y hz hy dz dy : ℕ}
    (a : 10*hz=9*z+dz) (b : 10*hy=9*y+dy) (order : hy<hz)
    (big : 4524261 ≤ hz-hy) (delta : dz ≤ dy+6) : 5026956 ≤ z-y := by omega

private theorem equal_digit_height_gap {z y hz hy d : ℕ}
    (a : 10*hz=9*z+d) (b : 10*hy=9*y+d) : 9*(z-y)=10*(hz-hy) := by omega

private theorem equal_digits_dvd {a b : ℕ} (same : lastDigit a=lastDigit b) : 10 ∣ a-b := by
  unfold lastDigit at same
  omega

theorem pure28_endpoint_gap {z y : ℕ} (hz : InPure28 z) (hy : InPure28 y) (drop : y<z) :
    5026956 ≤ z-y ∧ (lastDigit z=lastDigit y → 15080870 ∣ z-y) := by
  obtain ⟨prime,dz,d1⟩ := pure28_height z hz
  obtain ⟨_,dy,d2⟩ := pure28_height y hy
  have hlt := decimalHeight_prime_strict prime drop
  have divides := Nat.dvd_sub d1 d2
  have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) divides
  have sz := decimalHeight_scaled z
  have sy := decimalHeight_scaled y
  have delta : lastDigit z ≤ lastDigit y+6 := by
    rcases dz with a | a <;> rcases dy with b | b <;> rw [a,b] <;> decide
  refine ⟨pure28_gap_arithmetic sz sy hlt gap delta,?_⟩
  intro same
  rw [same] at sz
  have eq := equal_digit_height_gap sz sy
  have div : 1508087 ∣ decimalHeight z-decimalHeight y :=
    (show 1508087 ∣ 4524261 from ⟨3,rfl⟩).trans divides
  have d9 : 1508087 ∣ 9*(z-y) := by rw [eq]; exact dvd_mul_of_dvd_right div 10
  have gp : 1508087 ∣ z-y := (by decide : Nat.Coprime 1508087 9).dvd_of_dvd_mul_left d9
  have ten : 10 ∣ z-y := equal_digits_dvd same
  exact (by decide : Nat.Coprime 10 1508087).mul_dvd_of_dvd_of_dvd ten gp

end PrimeDynamics
