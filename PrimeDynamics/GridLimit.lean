import PrimeDynamics.RecordGrid

namespace PrimeDynamics

open Filter
open scoped Topology

private theorem reciprocal_ten_tendsto :
    Tendsto (fun n : ℕ => (1:ℝ)/10^n) atTop (𝓝 0) := by
  have big : Tendsto (fun n : ℕ => (10:ℝ)^n) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ)<10)
    exact eventually_atTop.2 ⟨n,fun k hk => hn.le.trans (pow_le_pow_right₀ (by norm_num) hk)⟩
  simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp big

theorem scaledValleyHeight_tendsto {p : ℕ} (hp : p.Prime) :
    Tendsto (scaledValleyHeight p) atTop (𝓝 ((9/10:ℝ)*valleyLimit p)) := by
  have top := (normalizedValley_tendsto hp).const_mul (9/10:ℝ)
  have low := top.sub reciprocal_ten_tendsto
  rw [sub_zero] at low
  apply low.squeeze top
  · intro j
    have h : 10*(decimalHeight (valleyValue p j) : ℝ)=9*(valleyValue p j : ℝ)+lastDigit (valleyValue p j) := by
      exact_mod_cast decimalHeight_scaled _
    have pos : 0 ≤ (lastDigit (valleyValue p j) : ℝ) := by positivity
    unfold normalizedValley scaledValleyHeight
    simp only [← mul_div_assoc,← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · intro j
    have h : 10*(decimalHeight (valleyValue p j) : ℝ)=9*(valleyValue p j : ℝ)+lastDigit (valleyValue p j) := by
      exact_mod_cast decimalHeight_scaled _
    have cap : (lastDigit (valleyValue p j) : ℝ) ≤ 9 := by
      exact_mod_cast (show lastDigit (valleyValue p j) ≤ 9 from
        Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10)))
    unfold normalizedValley scaledValleyHeight
    simp only [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith

theorem scaledRecordHeight_tendsto {p : ℕ} (hp : p.Prime) (hu : UnboundedOrbit p)
    (j i : ℕ → ℕ) (large : Tendsto j atTop atTop) (paid : ∀ n, PaidRecord p (j n) (i n)) :
    Tendsto (fun n => scaledRecordHeight p (j n) (i n)) atTop (𝓝 ((9/10:ℝ)*valleyLimit p)) := by
  have next := tendsto_atTop_mono (fun n => Nat.le_succ (j n)) large
  exact ((scaledValleyHeight_tendsto hp).comp next).squeeze ((scaledValleyHeight_tendsto hp).comp large)
    (fun n => (paidRecord_scaled_bounds hp hu (paid n)).1)
    (fun n => (paidRecord_scaled_bounds hp hu (paid n)).2.le)

private theorem integer_limit_stabilizes {a : ℕ → ℕ} {l : ℝ}
    (h : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 l)) :
    ∃ t : ℕ, (t:ℝ)=l ∧ ∀ᶠ n in atTop, a n=t := by
  obtain ⟨N,near⟩ := Metric.tendsto_atTop.mp h (1/3) (by norm_num)
  have alone : ∀ᶠ n in atTop, a n=a N := by
    apply eventually_atTop.2
    refine ⟨N,fun n hn => ?_⟩
    have base := near N le_rfl
    have now := near n hn
    rw [Real.dist_eq,abs_lt] at base now
    rcases lt_trichotomy (a n) (a N) with lt | eq | gt
    · have gap : (a n : ℝ)+1 ≤ a N := by exact_mod_cast Nat.succ_le_of_lt lt
      linarith
    · exact eq
    · have gap : (a N : ℝ)+1 ≤ a n := by exact_mod_cast Nat.succ_le_of_lt gt
      linarith
  have fixed : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 (a N : ℝ)) :=
    tendsto_const_nhds.congr' (alone.mono fun n hn => by simp [hn])
  exact ⟨a N,tendsto_nhds_unique fixed h,alone⟩

/-- Actual endpoint heights approach the same limit even when marked events in different
    transfers are far apart. Integer levels on one fixed shifted grid must stabilize. -/
theorem shifted_record_grid_stabilizes {p : ℕ} (hp : p.Prime) (hu : UnboundedOrbit p)
    (j i code : ℕ → ℕ) (large : Tendsto j atTop atTop)
    (paid : ∀ n, PaidRecord p (j n) (i n)) (E c B : ℕ)
    (level : ∀ n, (code n : ℝ) = (10:ℝ)^B * ((E:ℝ)*scaledRecordHeight p (j n) (i n) -
      (c:ℝ)*(1/10^(j n+1)))) :
    ∃ t : ℕ, (t:ℝ) = (10:ℝ)^B*((E:ℝ)*((9/10:ℝ)*valleyLimit p)) ∧
      ∀ᶠ n in atTop, code n=t := by
  have tail := reciprocal_ten_tendsto.comp (tendsto_atTop_mono (fun n => Nat.le_succ (j n)) large)
  have h := (((scaledRecordHeight_tendsto hp hu j i large paid).const_mul (E:ℝ)).sub
    (tail.const_mul (c:ℝ))).const_mul ((10:ℝ)^B)
  simp only [mul_zero,sub_zero] at h
  exact integer_limit_stabilizes (h.congr' (Eventually.of_forall fun n => (level n).symm))

/-- A sequence of actual terminal blocks with common excess and carry supplies the grid
    codes, a strictly positive level, and ultimately the next valley itself. -/
theorem actual_resonant_endpoints {p E c B : ℕ} (hp : p.Prime) (hu : UnboundedOrbit p)
    (j i a k : ℕ → ℕ) (large : Tendsto j atTop atTop) (ep : 0 < E) (small : c < E)
    (paid : ∀ n, PaidRecord p (j n) (i n))
    (data : ∀ n, a n+(k n+1)=i n ∧
      (∀ t < k n, cofactor (state p (a n)) t=1) ∧ cofactor (state p (a n)) (k n)=10^(k n+1)+E ∧
      state p (i n)<state p (a n) ∧ E*lastDigit (state p (i n))/10=c ∧ j n+1≤B+k n) :
    ∃ t : ℕ, 0<t ∧ (t:ℝ)=(10:ℝ)^B*((E:ℝ)*((9/10:ℝ)*valleyLimit p)) ∧
      ∀ᶠ n in atTop, state p (i n)=valleyValue p (j n+1) := by
  let A (n : ℕ) := 9*(state p (a n)-state p (i n))+lastDigit (state p (a n))
  let code (n : ℕ) := 10^(B+k n-(j n+1))*A n
  have level (n : ℕ) : (code n:ℝ)=(10:ℝ)^B*((E:ℝ)*scaledRecordHeight p (j n) (i n)-
      (c:ℝ)*(1/10^(j n+1))) := by
    obtain ⟨time,units,last,less,carry,long⟩ := data n
    have start : (state p (a n)).Prime := iterate_prime hp _
    have raw := actual_run_edge start (k n) units
    rw [← pureRun_affine,M,(actual_pure_prefix start (k n) units).2,one_mul,last,← state_add,time] at raw
    have eq := terminal_grid_equation less raw
    rw [carry] at eq
    have realEq : (E:ℝ)*decimalHeight (state p (i n))=10^(k n)*(A n:ℝ)+c := by exact_mod_cast eq
    have powers : (10:ℝ)^(B+k n-(j n+1))*10^(j n+1)=10^B*10^(k n) := by
      rw [← pow_add,Nat.sub_add_cancel long,pow_add]
    unfold code scaledRecordHeight
    push_cast
    field_simp
    nlinarith only [congrArg (fun w : ℝ => w*(A n:ℝ)) powers,
      congrArg (fun w : ℝ => (10:ℝ)^B*w) realEq]
  obtain ⟨t,stable,onLevel⟩ := shifted_record_grid_stabilizes hp hu j i code large paid E c B level
  obtain ⟨N,later⟩ := eventually_atTop.mp onLevel
  have tpos : 0<t := by
    rw [← later N le_rfl]
    have less := (data N).2.2.2.1
    have gap : 0<state p (a N)-state p (i N) := Nat.sub_pos_of_lt less
    dsimp [code,A]
    positivity
  refine ⟨t,tpos,stable,onLevel.mono fun n hn => ?_⟩
  have eq := (level n).symm.trans ((congrArg (fun z : ℕ => (z:ℝ)) hn).trans stable)
  have same := mul_left_cancel₀ (by positivity : (10:ℝ)^B≠0) eq
  let L := (9/10:ℝ)*valleyLimit p
  let P := (10:ℝ)^(j n+1)
  have Ppos : 0<P := by dsimp [P]; positivity
  have Epos : (0:ℝ)<E := by exact_mod_cast ep
  change (E:ℝ)*((decimalHeight (state p (i n)):ℝ)/P)-(c:ℝ)*(1/P)=(E:ℝ)*L at same
  have solved : (decimalHeight (state p (i n)):ℝ)=L*P+(c:ℝ)/E := by
    field_simp [Ppos.ne'] at same
    field_simp [Epos.ne']
    linarith only [same]
  have below := (scaledValleyHeight_antitone hp).le_of_tendsto (scaledValleyHeight_tendsto hp) (j n+1)
  have lower : L*P ≤ decimalHeight (valleyValue p (j n+1)) := (le_div_iff₀ Ppos).mp below
  have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp (paid n).1).1).1
  have order := (suffixMinimumTime_spec p (valleyTime p (j n)+1)).2 _ hi
  change valleyValue p (j n+1) ≤ state p (i n) at order
  have rounded := terminal_rounding_forces_floor ep small solved lower (decimalHeight_mono order)
  exact (eq_of_le_of_not_lt order fun lt => (decimalHeight_prime_strict (iterate_prime hp _) lt).ne rounded).symm

/-- A sub-nine-tenths discrepancy at one valley bounds every pair of later record
    states in the same transfer, including its first state. -/
theorem after_reset_record_span {p m k i n : ℕ} (hp : p.Prime) (later : m≤k)
    (before : i ∈ transferRecordTimes p k) (after : n ∈ transferRecordTimes p k)
    (reset : scaledValleyHeight p m < (9/10:ℝ)*valleyLimit p+(9/10:ℝ)/(10:ℝ)^m) :
    state p i ≤ state p n + 10^(k+1-m) := by
  have head := (Finset.mem_filter.mp before).2 _ (Finset.mem_Icc.mpr
    ⟨le_rfl,(Finset.mem_Icc.mp (Finset.mem_filter.mp before).1).1⟩)
  have source := decimalHeight_mono (head.trans (valleyHead_le hp k))
  rw [decimalHeight_extend] at source
  have floor := decimalHeight_mono ((suffixMinimumTime_spec p (valleyTime p k+1)).2 n
    (Finset.mem_Icc.mp (Finset.mem_filter.mp after).1).1)
  let L := (9/10:ℝ)*valleyLimit p
  have lower : L ≤ (decimalHeight (state p n):ℝ)/10^(k+1) :=
    ((scaledValleyHeight_antitone hp).le_of_tendsto (scaledValleyHeight_tendsto hp) (k+1)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast floor) (by positivity))
  have upper : (decimalHeight (state p i):ℝ)/10^(k+1) ≤ scaledValleyHeight p m := by
    apply le_trans _ (scaledValleyHeight_antitone hp later)
    calc
      _ ≤ (10*decimalHeight (valleyValue p k):ℝ)/10^(k+1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast source) (by positivity)
      _ = _ := by unfold scaledValleyHeight; rw [pow_succ]; field_simp; ring
  change scaledValleyHeight p m < L+(9/10:ℝ)/10^m at reset
  have diff : ((decimalHeight (state p i):ℝ)-decimalHeight (state p n))/10^(k+1) < (9/10:ℝ)/10^m := by
    rw [sub_div]; linarith
  have raw := (div_lt_div_iff₀ (by positivity) (by positivity)).mp diff
  have factor : (10:ℝ)^m*10^(k+1-m)=10^(k+1) := by
    rw [← pow_add,Nat.add_sub_of_le (show m≤k+1 by omega)]
  rw [← factor] at raw
  have heightDiff : (decimalHeight (state p i):ℝ)-decimalHeight (state p n) < (9/10:ℝ)*10^(k+1-m) := by
    apply lt_of_mul_lt_mul_right (a := (10:ℝ)^m) _ (by positivity)
    linarith only [raw]
  have sz : 10*(decimalHeight (state p i):ℝ)=9*(state p i:ℝ)+lastDigit (state p i) := by exact_mod_cast decimalHeight_scaled _
  have sy : 10*(decimalHeight (state p n):ℝ)=9*(state p n:ℝ)+lastDigit (state p n) := by exact_mod_cast decimalHeight_scaled _
  have dy : (lastDigit (state p n):ℝ) ≤ 9 := by exact_mod_cast (show lastDigit (state p n) ≤ 9 from Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
  have dz : (0:ℝ) ≤ lastDigit (state p i) := by positivity
  have bound : (state p i:ℝ) < state p n + (10:ℝ)^(k+1-m)+1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast bound)

end PrimeDynamics
