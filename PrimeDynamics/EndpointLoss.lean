import PrimeDynamics.ValleyOrbit
import PrimeDynamics.RegularRecords

namespace PrimeDynamics

open Finset Set Filter
open scoped Topology

/-- Integer height for which a pure decimal extension is exactly multiplication by ten. -/
def decimalHeight (x : ℕ) := x-x/10

theorem decimalHeight_scaled (x : ℕ) : 10*decimalHeight x=9*x+lastDigit x := by
  unfold decimalHeight lastDigit
  omega

theorem decimalHeight_extend (x : ℕ) : decimalHeight (digitExtend x)=10*decimalHeight x := by
  unfold decimalHeight digitExtend lastDigit
  omega

theorem decimalHeight_mono : Monotone decimalHeight := by
  intro x y h
  unfold decimalHeight
  omega

theorem decimalHeight_prime_strict {x y : ℕ} (hx : x.Prime) (lt : y<x) :
    decimalHeight y < decimalHeight x := by
  have last : x%10 ≠ 0 := by
    intro zero
    rcases (Nat.dvd_prime hx).1 (Nat.dvd_iff_mod_eq_zero.2 zero) with bad | eq
    · omega
    · exact (by decide : ¬ Nat.Prime 10) (eq.symm ▸ hx)
  unfold decimalHeight
  omega

/-- The integer carry on a true edge is determined by the cofactor and target digit. -/
theorem decimalHeight_edge {x y u : ℕ} (edge : u*y=digitExtend x) :
    u*decimalHeight y = 10*decimalHeight x + u*lastDigit y/10 := by
  have last : u*lastDigit y % 10=lastDigit x := by
    change u*y=10*x+x%10 at edge
    change u*(y%10)%10=x%10
    rw [Nat.mul_mod_mod,edge]
    omega
  have eq : 10*(u*decimalHeight y)=9*(u*y)+u*lastDigit y := by
    calc
      _ = u*(10*decimalHeight y) := by ring
      _ = _ := by rw [decimalHeight_scaled]; ring
  rw [edge,digitExtend] at eq
  have lhs := decimalHeight_scaled x
  omega

private theorem valley_head_below_raw {p : ℕ} (hp : p.Prime) (j : ℕ) :
    valleyHead p j ≤ digitExtend (valleyValue p j) := by
  change state p (valleyTime p j+1) ≤ digitExtend (state p (valleyTime p j))
  rw [show state p (valleyTime p j+1) = T (state p (valleyTime p j)) from
    Function.iterate_succ_apply' T (valleyTime p j) p]
  exact Nat.le_of_dvd (lt_trans Nat.zero_lt_one (extend_gt_one (iterate_prime hp _).pos))
    (T_dvd (iterate_prime hp _).pos)

noncomputable def valleyHeightLoss (p j : ℕ) :=
  10*decimalHeight (valleyValue p j)-decimalHeight (valleyValue p (j+1))

theorem valleyHeightLoss_balance {p : ℕ} (hp : p.Prime) (j : ℕ) :
    valleyHeightLoss p j + decimalHeight (valleyValue p (j+1)) = 10*decimalHeight (valleyValue p j) := by
  apply Nat.sub_add_cancel
  rw [← decimalHeight_extend]
  exact decimalHeight_mono (((suffixMinimumTime_spec p (valleyTime p j+1)).2 _ le_rfl).trans
    (valley_head_below_raw hp j))

/-- Exact finite additive budget, including head edges, with no digit-error term. -/
theorem valleyHeightLoss_budget {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (∑ j ∈ range n, (valleyHeightLoss p j : ℝ)/(10:ℝ)^(j+1)) +
      (decimalHeight (valleyValue p n) : ℝ)/10^n = decimalHeight (valleyValue p 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc]
    have balance : (valleyHeightLoss p n : ℝ)+decimalHeight (valleyValue p (n+1)) =
        10*decimalHeight (valleyValue p n) := by exact_mod_cast valleyHeightLoss_balance hp n
    rw [← add_div,balance,pow_succ]
    convert ih using 2
    field_simp
    ring

/-- A finite family of distinct multiples occupies at least K times (its size minus one)
    units of an integer interval. -/
theorem marked_heights_span {K lo hi : ℕ} (marks : Finset ℕ)
    (inside : ∀ h ∈ marks, lo ≤ h ∧ h ≤ hi ∧ K ∣ h) :
    K*(marks.card-1) ≤ hi-lo := by
  classical
  by_cases ne : marks.Nonempty
  · let a := marks.min' ne
    have am : a ∈ marks := marks.min'_mem ne
    have amin (h : ℕ) (mem : h ∈ marks) : a ≤ h := marks.min'_le _ mem
    have divs (h : ℕ) (mem : h ∈ marks) : K*((h-a)/K)=h-a :=
      Nat.mul_div_cancel' (Nat.dvd_sub (inside h mem).2.2 (inside a am).2.2)
    have card : marks.card ≤ (hi-lo)/K+1 := by
      calc
        _ ≤ (range ((hi-lo)/K+1)).card := by
          apply card_le_card_of_injOn (fun h => (h-a)/K)
          · intro h hm
            have limits := inside h hm
            have lower := (inside a am).1
            exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
          · intro x hx y hy same
            have dx := divs x hx
            have dy := divs y hy
            change (x-a)/K=(y-a)/K at same
            rw [same] at dx
            have ax := amin x hx
            have ay := amin y hy
            omega
        _ = _ := card_range _
    have nonneg := Nat.zero_le ((hi-lo)/K)
    exact (Nat.mul_le_mul_left K (show marks.card-1 ≤ (hi-lo)/K by omega)).trans
      (by simpa [Nat.mul_comm] using Nat.div_mul_le_self (hi-lo) K)
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

/-- Chronological running minima inside one *actual* transfer, including its two endpoints. -/
noncomputable def transferRecordTimes (p j : ℕ) : Finset ℕ := by
  classical
  let a := valleyTime p j+1
  exact (Finset.Icc a (valleyTime p (j+1))).filter fun n =>
    ∀ i ∈ Finset.Icc a n, state p n ≤ state p i

noncomputable def markedFloorHeights (p j K : ℕ) : Finset ℕ :=
  ((transferRecordTimes p j).image (fun n => decimalHeight (state p n))).filter fun h => K ∣ h

theorem transferRecordTimes_strict {p j i k : ℕ} (hp : p.Prime) (hu : UnboundedOrbit p)
    (hi : i ∈ transferRecordTimes p j) (hk : k ∈ transferRecordTimes p j) (lt : i<k) :
    decimalHeight (state p k) < decimalHeight (state p i) := by
  have left := (Finset.mem_Icc.mp (mem_filter.mp hi).1).1
  have low := (mem_filter.mp hk).2 i (Finset.mem_Icc.mpr ⟨left,lt.le⟩)
  exact decimalHeight_prime_strict (iterate_prime hp i)
    (lt_of_le_of_ne low fun eq => lt.ne' (state_injective_of_unbounded hu eq))

/-- The marked minima need not be consecutive. The given transfer pays each gap only once. -/
theorem transfer_marked_gap (p j K : ℕ) :
    K*((markedFloorHeights p j K).card-1) ≤
      decimalHeight (valleyHead p j)-decimalHeight (valleyValue p (j+1)) := by
  apply marked_heights_span
  intro h hm
  obtain ⟨inImage,divides⟩ := mem_filter.mp hm
  obtain ⟨n,mark,rfl⟩ := mem_image.mp inImage
  obtain ⟨whereAt,record⟩ := mem_filter.mp mark
  have left := (mem_Icc.mp whereAt).1
  exact ⟨decimalHeight_mono ((suffixMinimumTime_spec p (valleyTime p j+1)).2 n left),
    decimalHeight_mono (record _ (mem_Icc.mpr ⟨le_rfl,left⟩)),divides⟩

theorem positive_valley_marked_summable {p : ℕ} (hp : p.Prime)
    (pos : 0 < valleyLimit p) (K : ℕ → ℕ) :
    Summable (fun j => ((K j*((markedFloorHeights p j (K j)).card-1) : ℕ) : ℝ) /
      (decimalHeight (valleyHead p j) : ℝ)) := by
  let marks (j : ℕ) := K j*((markedFloorHeights p j (K j)).card-1)
  have floor (j : ℕ) : valleyLimit p*(10:ℝ)^(j+1) ≤ 4*(decimalHeight (valleyHead p j) : ℝ) := by
    have lower : BddBelow (Set.range (normalizedValley p)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨i,rfl⟩
      unfold normalizedValley
      positivity
    have h := ciInf_le lower (j+1)
    change valleyLimit p ≤ ((valleyValue p (j+1) : ℝ)+1)/10^(j+1) at h
    have head : valleyValue p (j+1) ≤ valleyHead p j := (suffixMinimumTime_spec p (valleyTime p j+1)).2 _ le_rfl
    have prim : 0 < valleyHead p j := (iterate_prime hp _).pos
    have hs : valleyValue p (j+1)+1 ≤ 4*decimalHeight (valleyHead p j) := by
      unfold decimalHeight
      omega
    exact ((le_div_iff₀ (by positivity)).1 h).trans (by exact_mod_cast hs)
  have paid (j : ℕ) : marks j ≤ valleyHeightLoss p j := by
    have cap := decimalHeight_mono (valley_head_below_raw hp j)
    rw [decimalHeight_extend] at cap
    exact (transfer_marked_gap p j (K j)).trans (Nat.sub_le_sub_right cap _)
  apply summable_of_sum_range_le (fun _ => by positivity) (c := 4/valleyLimit p * decimalHeight (valleyValue p 0))
  intro n
  calc
    _ ≤ ∑ j ∈ range n, 4/valleyLimit p *
        ((valleyHeightLoss p j : ℝ)/(10:ℝ)^(j+1)) := by
      apply sum_le_sum
      intro j _
      have hH : 0 < (decimalHeight (valleyHead p j) : ℝ) := by
        have h := floor j
        have hpos : 0 < valleyLimit p * (10:ℝ)^(j+1) := by positivity
        linarith
      have step : (marks j : ℝ) ≤ valleyHeightLoss p j := by exact_mod_cast paid j
      change (marks j : ℝ)/_ ≤ _
      have powpos : 0 < (10:ℝ)^(j+1) := by positivity
      rw [div_mul_div_comm,div_le_div_iff₀ hH (mul_pos pos powpos)]
      nlinarith only [mul_le_mul_of_nonneg_left (floor j) (by positivity : 0 ≤ (marks j : ℝ)),
        mul_le_mul_of_nonneg_right step (by positivity : 0 ≤ 4*(decimalHeight (valleyHead p j) : ℝ))]
    _ = (4/valleyLimit p)*(∑ j ∈ range n, (valleyHeightLoss p j : ℝ)/(10:ℝ)^(j+1)) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have eq := valleyHeightLoss_budget hp n
      have term : 0 ≤ (decimalHeight (valleyValue p n) : ℝ)/(10:ℝ)^n := by positivity
      linarith

/-- A definite positive charge on infinitely many disjoint dyadic windows contradicts summability. -/
theorem summable_dyadic_windows {f : ℕ → ℝ} (hs : Summable f) :
    Tendsto (fun m : ℕ => ∑ i ∈ range (2^m), f (2^m+i)) atTop (𝓝 0) := by
  have grow : Tendsto (fun n : ℕ => 2^n) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b,fun n hn => hn.trans (show n < 2^n from Nat.lt_two_pow_self).le⟩
  have grow' : Tendsto (fun n : ℕ => 2^n+2^n) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b,fun n hn =>
      (hn.trans (show n < 2^n from Nat.lt_two_pow_self).le).trans (Nat.le_add_right ..)⟩
  have diff := (hs.tendsto_sum_tsum_nat.comp grow').sub (hs.tendsto_sum_tsum_nat.comp grow)
  simpa only [Function.comp_def,Finset.sum_range_add,add_sub_cancel_left,sub_self] using diff

end PrimeDynamics
