import PrimeDynamics.EndpointLoss

namespace PrimeDynamics

open Finset Set

noncomputable def scaledValleyHeight (p j : ℕ) : ℝ :=
  (decimalHeight (valleyValue p j) : ℝ)/10^j

noncomputable def scaledRecordHeight (p j i : ℕ) : ℝ :=
  (decimalHeight (state p i) : ℝ)/10^(j+1)

/-- Only a strict new floor after the head of a transfer counts as a paid event. -/
def PaidRecord (p j i : ℕ) : Prop := i ∈ transferRecordTimes p j ∧ valleyTime p j + 1 < i

theorem scaledValleyHeight_antitone {p : ℕ} (hp : p.Prime) : Antitone (scaledValleyHeight p) := by
  apply antitone_nat_of_succ_le
  intro j
  have hn := valleyHeightLoss_balance hp j
  have h : (decimalHeight (valleyValue p (j+1)) : ℝ) ≤ 10*decimalHeight (valleyValue p j) := by
    exact_mod_cast (show decimalHeight (valleyValue p (j+1)) ≤ 10*decimalHeight (valleyValue p j) by omega)
  unfold scaledValleyHeight
  rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (10:ℝ)^j)]

theorem paidRecord_scaled_bounds {p j i : ℕ} (hp : p.Prime) (hu : UnboundedOrbit p)
    (hit : PaidRecord p j i) :
    scaledValleyHeight p (j+1) ≤ scaledRecordHeight p j i ∧
    scaledRecordHeight p j i < scaledValleyHeight p j := by
  obtain ⟨whereAt,record⟩ := Finset.mem_filter.mp hit.1
  have left := (Finset.mem_Icc.mp whereAt).1
  have floor := (suffixMinimumTime_spec p (valleyTime p j+1)).2 i left
  have head : i ≠ valleyTime p j+1 := hit.2.ne'
  have high := decimalHeight_prime_strict (iterate_prime hp (valleyTime p j+1))
    (lt_of_le_of_ne (record _ (Finset.mem_Icc.mpr ⟨le_rfl,left⟩)) (fun eq => head (state_injective_of_unbounded hu eq)))
  have headbound : valleyHead p j ≤ digitExtend (valleyValue p j) :=
    Nat.le_of_dvd (lt_trans Nat.zero_lt_one (extend_gt_one (iterate_prime hp _).pos))
      (show valleyHead p j ∣ digitExtend (valleyValue p j) by
        exact ⟨_,(step_factor hp _).symm.trans (Nat.mul_comm ..)⟩)
  have bound := decimalHeight_mono headbound
  rw [decimalHeight_extend] at bound
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast decimalHeight_mono floor) (by positivity),?_⟩
  unfold scaledRecordHeight scaledValleyHeight
  rw [pow_succ,div_lt_div_iff₀ (by positivity) (by positivity)]
  have strict : (decimalHeight (state p i) : ℝ) < 10*decimalHeight (valleyValue p j) := by
    exact_mod_cast high.trans_le bound
  nlinarith only [mul_lt_mul_of_pos_right strict (by positivity : 0 < (10:ℝ)^j)]

theorem paidRecord_scaled_strict {p j k i n : ℕ} (hp : p.Prime) (hu : UnboundedOrbit p)
    (a : PaidRecord p j i) (b : PaidRecord p k n) (earlier : j<k ∨ j=k ∧ i<n) :
    scaledRecordHeight p k n < scaledRecordHeight p j i := by
  rcases earlier with jk | ⟨rfl,lt⟩
  · exact (paidRecord_scaled_bounds hp hu b).2.trans_le
      ((scaledValleyHeight_antitone hp (show j+1 ≤ k by omega)).trans (paidRecord_scaled_bounds hp hu a).1)
  · apply div_lt_div_of_pos_right _ (by positivity)
    exact_mod_cast transferRecordTimes_strict hp hu a.1 b.1 lt

/-- Any finite set of paid events on the same decimal grid injects into its positive levels. -/
theorem paidRecord_grid_count {p : ℕ} (hp : p.Prime) (hu : UnboundedOrbit p)
    (B : ℕ) (events : Finset (ℕ × ℕ))
    (paid : ∀ a ∈ events, PaidRecord p a.1 a.2)
    (grid : ∀ a ∈ events, ∃ c : ℕ, (c : ℝ)=10^B*scaledRecordHeight p a.1 a.2) :
    events.card ≤ 10^B*decimalHeight (valleyValue p 0) := by
  classical
  let code (a : ℕ × ℕ) := if h : a ∈ events then Classical.choose (grid a h) else 0
  have code_eq (a : ℕ × ℕ) (mem : a ∈ events) :
      (code a : ℝ) = 10^B*scaledRecordHeight p a.1 a.2 := by
    simpa [code,mem] using Classical.choose_spec (grid a mem)
  let cap := 10^B*decimalHeight (valleyValue p 0)
  calc
    events.card ≤ (Finset.Icc 1 cap).card := by
      apply Finset.card_le_card_of_injOn code
      · intro a mem
        have h := ((paidRecord_scaled_bounds hp hu (paid a mem)).2.le).trans
          (scaledValleyHeight_antitone hp (Nat.zero_le a.1))
        have top : scaledValleyHeight p 0 = decimalHeight (valleyValue p 0) := by simp [scaledValleyHeight]
        rw [top] at h
        have upper : (code a : ℝ) ≤ 10^B*decimalHeight (valleyValue p 0) := by
          rw [code_eq a mem]
          exact mul_le_mul_of_nonneg_left h (by positivity)
        have hprime : 0 < state p a.2 := (iterate_prime hp _).pos
        have hnat : 0 < decimalHeight (state p a.2) := by unfold decimalHeight; omega
        have pos : (0:ℝ) < code a := by rw [code_eq a mem]; unfold scaledRecordHeight; positivity
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show 0 < code a by exact_mod_cast pos),by exact_mod_cast upper⟩
      · intro a ha b hb equal
        have same := (code_eq a ha).symm.trans ((congrArg (fun n : ℕ => (n:ℝ)) equal).trans (code_eq b hb))
        have eq := mul_left_cancel₀ (by positivity : (10:ℝ)^B ≠ 0) same
        by_contra different
        have diff : a.1≠b.1 ∨ a.2≠b.2 := by
          by_contra! e
          exact different (Prod.ext e.1 e.2)
        rcases lt_trichotomy a.1 b.1 with lt | samej | gt
        · exact (paidRecord_scaled_strict hp hu (paid a ha) (paid b hb) (Or.inl lt)).ne' eq
        · rcases lt_or_gt_of_ne (diff.resolve_left (not_not_intro samej)) with lt | gt
          · exact (paidRecord_scaled_strict hp hu (paid a ha) (paid b hb) (Or.inr ⟨samej,lt⟩)).ne' eq
          · exact (paidRecord_scaled_strict hp hu (paid b hb) (paid a ha) (Or.inr ⟨samej.symm,gt⟩)).ne eq
        · exact (paidRecord_scaled_strict hp hu (paid b hb) (paid a ha) (Or.inl gt)).ne eq
    _ = _ := by simp [cap,Nat.card_Icc]

/-- Exact position of the endpoint for any terminal pure block, with arbitrary earlier edges. -/
theorem terminal_scaled_gap {x y e k : ℕ} (less : y<x)
    (edge : (10^(k+1)+e)*y=pureRun x (k+1)) :
    9*e*y+lastDigit x=10^(k+1)*(9*(x-y)+lastDigit x) := by
  have scale := pureRun_scaled_shift x 0 (k+1)
  change 9*pureRun x (0+(k+1))+lastDigit x=10^(k+1)*(9*x+lastDigit x) at scale
  rw [Nat.zero_add,← edge] at scale
  have sub := Nat.sub_add_cancel less.le
  nlinarith only [scale,congrArg (fun a : ℕ => 9*10^(k+1)*a) sub]

theorem terminal_grid_equation {x y e k : ℕ} (less : y<x)
    (edge : (10^(k+1)+e)*y=pureRun x (k+1)) :
    e*decimalHeight y = 10^k*(9*(x-y)+lastDigit x) + e*lastDigit y/10 := by
  have d := congrArg lastDigit edge
  rw [pureRun_digit] at d
  have rem : (e*lastDigit y)%10=lastDigit x := by
    unfold lastDigit at d ⊢
    rw [pow_succ,Nat.add_mul] at d
    rw [Nat.mul_mod_mod]
    have many : 10 ∣ 10^k*10*y := dvd_mul_of_dvd_left (dvd_mul_left 10 (10^k)) y
    simpa [Nat.add_mod,many.modEq_zero_nat,Nat.mod_eq_zero_of_dvd many] using d
  have s := terminal_scaled_gap less edge
  rw [pow_succ] at s
  have h := congrArg (fun a : ℕ => e*a) (decimalHeight_scaled y)
  have remEq := Nat.mod_add_div (e*lastDigit y) 10
  rw [rem] at remEq
  nlinarith only [s,h,remEq]

theorem terminal_carry_lt {e y : ℕ} (pos : 0<e) : e*lastDigit y/10 < e := by
  have digit : lastDigit y<10 := Nat.mod_lt _ (by decide)
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by nlinarith only [Nat.mul_lt_mul_of_pos_left digit pos])

/-- Once the shifted grid level has stabilized at the limiting height, an integer strictly
    smaller than the marked endpoint cannot still be above the same lower bound. -/
theorem terminal_rounding_forces_floor {y w c e : ℕ} {l : ℝ} (pos : 0<e) (small : c<e)
    (eq : (y : ℝ)=l+c/e) (floor : l ≤ w) (before : w ≤ y) : w=y := by
  have ep : (0 : ℝ) < e := by exact_mod_cast pos
  have frac : (c : ℝ)/e < 1 := (div_lt_one ep).2 (by exact_mod_cast small)
  by_contra diff
  have gap : (w : ℝ)+1 ≤ y := by exact_mod_cast (show w+1 ≤ y by omega)
  linarith

/-- The no-carry terminal block may follow any earlier nonunit edges of the descent. -/
theorem terminal_no_carry_divisor {x y e k : ℕ}
    (edge : (10^(k+1)+e)*y=pureRun x (k+1)) (nocarry : e*lastDigit y=lastDigit x)
    (cop : Nat.Coprime 10 (10^(k+1)+e)) : 10^k ∣ decimalHeight y := by
  have eq := scaled_single_endpoint edge nocarry
  rw [← decimalHeight_scaled,← decimalHeight_scaled] at eq
  have scaled : (10^(k+1)+e)*decimalHeight y=10^k*(10*decimalHeight x+lastDigit y) := by
    rw [pow_succ] at eq ⊢
    nlinarith only [eq]
  exact (cop.pow_left k).dvd_of_dvd_mul_left (scaled ▸ dvd_mul_right _ _)

/-- Divisibility of an actual record height produces the integer required by the packing theorem. -/
theorem record_on_grid_of_dvd {p j i k B : ℕ} (hit : 10^k ∣ decimalHeight (state p i))
    (long : j+1 ≤ B+k) : ∃ c : ℕ, (c : ℝ)=10^B*scaledRecordHeight p j i := by
  obtain ⟨a,ha⟩ := hit
  refine ⟨10^(B+k-(j+1))*a,?_⟩
  unfold scaledRecordHeight
  rw [ha]
  push_cast
  field_simp
  have pow : (10:ℝ)^(B+k-(j+1))*10^(j+1)=10^B*10^k := by
    rw [← pow_add,Nat.sub_add_cancel long,pow_add]
  nlinarith only [congrArg (fun z : ℝ => z*a) pow]

/-- Actual cofactor data from the last pure block of each chosen record suffice for the
    cardinal bound. The earlier part of the same descent is unrestricted. -/
theorem actual_terminal_grid_count {p : ℕ} (hp : p.Prime) (hu : UnboundedOrbit p)
    (B : ℕ) (events : Finset (ℕ × ℕ))
    (paid : ∀ v ∈ events, PaidRecord p v.1 v.2)
    (blocks : ∀ v ∈ events, ∃ a k e : ℕ, a+(k+1)=v.2 ∧
      (∀ i < k, cofactor (state p a) i=1) ∧ cofactor (state p a) k=10^(k+1)+e ∧
      e*lastDigit (state p v.2)=lastDigit (state p a) ∧
      Nat.Coprime 10 (10^(k+1)+e) ∧ v.1+1 ≤ B+k) :
    events.card ≤ 10^B*decimalHeight (valleyValue p 0) := by
  apply paidRecord_grid_count hp hu B events paid
  intro v mem
  obtain ⟨a,k,e,time,units,last,digits,cop,cap⟩ := blocks v mem
  have start : (state p a).Prime := iterate_prime hp a
  have raw := actual_run_edge start k units
  rw [← pureRun_affine,M,(actual_pure_prefix start k units).2,one_mul,last,
    ← state_add,time] at raw
  exact record_on_grid_of_dvd (terminal_no_carry_divisor raw digits cop) cap

end PrimeDynamics
