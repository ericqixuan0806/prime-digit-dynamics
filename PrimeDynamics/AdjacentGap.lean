import PrimeDynamics.RecordBoundaries

open Nat

namespace PrimeDynamics

/-- The two run equations and a unit product gap express the long-run head. -/
theorem adjacent_gap_head {u v A x y B d : ℕ} (long : u*y=A*x+B)
    (short : v*x=10*y+d) (unit : u*v=10*A+1) : x=10*B+u*d := by
  have equal : (u*v)*x=10*(u*y)+u*d := by rw [Nat.mul_assoc,short]; ring
  rw [unit,long] at equal
  nlinarith only [equal]

/-- If q divides 10^n+1 then the exponent 2n returns and n does not, for q>2. -/
theorem plus_one_return {q n : ℕ} (big : 2<q) (hit : q ∣ 10^n+1) :
    10^(2*n) ≡ 1 [MOD q] ∧ ¬ (10^n ≡ 1 [MOD q]) := by
  have plus := hit.modEq_zero_nat
  have multiplied : 10^n*10^n+10^n ≡ 0 [MOD q] := by
    simpa [Nat.mul_add] using plus.mul_left (10^n)
  constructor
  · rw [two_mul,pow_add]
    exact (multiplied.trans (show 1+10^n ≡ 0 [MOD q] by simpa [add_comm] using plus).symm).add_right_cancel' (10^n)
  · intro returns
    have d : q ∣ 2 := Nat.modEq_zero_iff_dvd.mp ((returns.add_right 1).symm.trans plus)
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega

/-- There are no return exponents in (n,2n) either: their complements would
    lie in the prohibited interval (0,n). -/
theorem double_first_return {q n : ℕ} (big : 2<q) (hit : q ∣ 10^n+1)
    (early : ∀ s, 0<s → s<n → ¬(10^s ≡ 1 [MOD q])) :
    10^(2*n) ≡ 1 [MOD q] ∧ ∀ s, 0<s → s<2*n → ¬(10^s ≡ 1 [MOD q]) := by
  obtain ⟨full,middle⟩ := plus_one_return big hit
  refine ⟨full,?_⟩
  intro s positive before ret
  rcases lt_trichotomy s n with lt | eq | gt
  · exact early s positive lt ret
  · exact middle (eq ▸ ret)
  · let j := 2*n-s
    have idx : s+j=2*n := Nat.add_sub_of_le before.le
    have both : 10^s*10^j ≡ 1 [MOD q] := by rw [← pow_add,idx]; exact full
    have remain : 10^j ≡ 1 [MOD q] := by
      simpa only [one_mul] using (ret.mul_right (10^j)).symm.trans both
    exact early j (by dsimp [j]; omega) (by dsimp [j]; omega) remain

/-- An adjacent two-reduction cycle with unit gap. For every prime q>3
    dividing the long-run cofactor, 2n is the exact order of ten modulo q. -/
theorem actual_adjacent_gap_order {p k q : ℕ} (hp : p.Prime)
    (startDigit : 0<lastDigit p) (otherDigit : 0<lastDigit (state p (k+1)))
    (units : ∀ j < k, cofactor p j=1) (close : state p ((k+1)+1)=p)
    (gap : M p ((k+1)+1)=10^((k+1)+1)+1) (prime : q.Prime) (big : 3<q)
    (hit : q ∣ M p (k+1)) :
    10^(2*((k+1)+1)) ≡ 1 [MOD q] ∧
      ∀ s, 0<s → s<2*((k+1)+1) → ¬(10^s ≡ 1 [MOD q]) := by
  have long := actual_run_edge hp k units
  have short := step_factor hp (k+1)
  rw [close] at short
  unfold digitExtend at short
  have prod : M p (k+1)*cofactor p (k+1) = 10*10^(k+1)+1 := by
    change M p (k+1)*cofactor p (k+1) = 10^((k+1)+1)+1 at gap
    rw [pow_succ (10:ℕ) (k+1),Nat.mul_comm (10^(k+1)) 10] at gap
    exact gap
  have head := adjacent_gap_head long short prod
  have rpos : 0 < repunit (k+1) := by rw [repunit]; omega
  have bpos := Nat.mul_pos startDigit rpos
  have small : M p (k+1) < p := by
    have ub := Nat.mul_le_mul_left (M p (k+1)) otherDigit
    simp only [Nat.mul_one] at ub
    omega
  have mpos : 0<M p (k+1) := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,zero_mul] at prod
    omega
  have less := (Nat.le_of_dvd mpos hit).trans_lt small
  have xhit := dvd_mul_of_dvd_left hit (state p (k+1))
  rw [long,← pureRun_affine] at xhit
  have all : q ∣ 10^((k+1)+1)+1 := by
    rw [← gap,M]; exact dvd_mul_of_dvd_left hit _
  apply double_first_return (by omega) all
  intro s positive before
  have nine : ¬q ∣ 9 := by
    intro h
    have sq : q ∣ 3*3 := h
    rcases prime.dvd_mul.mp sq with d | d <;>
      have := Nat.le_of_dvd (by decide : 0<3) d <;> omega
  apply no_short_return_in_run prime nine (x := p) (h := k+1) _ xhit positive (by omega)
  intro j hj
  exact ⟨(actual_pure_prefix hp j (fun l hl => units l (by omega))).1 ▸ iterate_prime hp j,
    less.trans_le (seed_le_pureRun p j)⟩

end PrimeDynamics
