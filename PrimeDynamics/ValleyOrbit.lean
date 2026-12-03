import PrimeDynamics.RunningMinima

namespace PrimeDynamics

open Finset Filter Set
open scoped Topology

private theorem suffixMinimum_exists (p k : ℕ) :
    ∃ i ≥ k, ∀ n ≥ k, state p i ≤ state p n := by
  classical
  have vals : ∃ v : ℕ, ∃ i ≥ k, state p i=v := ⟨state p k,k,le_rfl,rfl⟩
  obtain ⟨i,hi,eq⟩ := Nat.find_spec vals
  exact ⟨i,hi,fun n hn => eq ▸ Nat.find_min' vals ⟨n,hn,rfl⟩⟩

noncomputable def suffixMinimumTime (p k : ℕ) := Classical.choose (suffixMinimum_exists p k)

theorem suffixMinimumTime_spec (p k : ℕ) : k ≤ suffixMinimumTime p k ∧
    ∀ n ≥ k, state p (suffixMinimumTime p k) ≤ state p n :=
  Classical.choose_spec (suffixMinimum_exists p k)

theorem suffixMinimumTime_unique {p k i : ℕ} (hu : UnboundedOrbit p) (hi : k ≤ i)
    (least : ∀ n ≥ k, state p i ≤ state p n) : i=suffixMinimumTime p k :=
  state_injective_of_unbounded hu (le_antisymm (least _ (suffixMinimumTime_spec p k).1)
    ((suffixMinimumTime_spec p k).2 _ hi))

noncomputable def valleyTime (p : ℕ) : ℕ → ℕ
  | 0 => suffixMinimumTime p 0
  | j+1 => suffixMinimumTime p (valleyTime p j+1)

noncomputable def valleyValue (p j : ℕ) := state p (valleyTime p j)
noncomputable def valleyHead (p j : ℕ) := state p (valleyTime p j+1)

theorem valleyTime_strictMono (p : ℕ) : StrictMono (valleyTime p) :=
  strictMono_nat_of_lt_succ fun j => (suffixMinimumTime_spec p (valleyTime p j+1)).1

theorem valley_minimum_future (p j n : ℕ) (hn : valleyTime p j ≤ n) : valleyValue p j ≤ state p n := by
  cases j with
  | zero => exact (suffixMinimumTime_spec p 0).2 n (Nat.zero_le _)
  | succ j =>
    exact (suffixMinimumTime_spec p (valleyTime p j+1)).2 n ((suffixMinimumTime_spec p _).1.trans hn)

theorem valleyValue_strictMono {p : ℕ} (hu : UnboundedOrbit p) : StrictMono (valleyValue p) := by
  intro a b lt
  have times := valleyTime_strictMono p lt
  exact lt_of_le_of_ne (valley_minimum_future p a _ times.le)
    (fun eq => times.ne (state_injective_of_unbounded hu eq))

theorem valleyTime_complete {p n : ℕ} (hu : UnboundedOrbit p) :
    (∀ i ≥ n, state p n ≤ state p i) ↔ ∃ j, valleyTime p j=n := by
  classical
  constructor
  · intro h
    have grow : ∃ j, n ≤ valleyTime p j := ⟨n,(valleyTime_strictMono p).id_le _⟩
    let j := Nat.find grow
    have upper : n ≤ valleyTime p j := Nat.find_spec grow
    refine ⟨j,?_⟩
    apply state_injective_of_unbounded hu
    apply le_antisymm _ (h _ upper)
    cases hj : j with
    | zero => exact (suffixMinimumTime_spec p 0).2 n (Nat.zero_le _)
    | succ k =>
      have low : ¬ n ≤ valleyTime p k := Nat.find_min grow (by change k<j; omega)
      exact (suffixMinimumTime_spec p (valleyTime p k+1)).2 n (by omega)
  · rintro ⟨j,rfl⟩
    exact valley_minimum_future p j

/-- Successive durations are first strict drops from the then-current minimum. -/
def FirstDropChain (x : ℕ) : List ℕ → Prop
  | [] => True
  | t::ts => (∀ i < t, x ≤ state x i) ∧ state x t < x ∧ FirstDropChain (state x t) ts

theorem exists_firstDropChain (t x : ℕ) (last : ∀ i<t, state x t < state x i) :
    ∃ ts : List ℕ, ts.sum=t ∧ FirstDropChain x ts := by
  classical
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    rcases t.eq_zero_or_pos with rfl | pos
    · exact ⟨[],rfl,trivial⟩
    have down : ∃ i, state x i<x := ⟨t,last 0 pos⟩
    let k := Nat.find down
    have hk : state x k < x := Nat.find_spec down
    have kp : 0<k := by
      by_contra! hz
      have : k=0 := by omega
      rw [this] at hk
      exact (lt_irrefl x) hk
    have kt : k≤t := Nat.find_min' down (last 0 pos)
    have fin (i : ℕ) (hi : i<t-k) : state (state x k) (t-k) < state (state x k) i := by
      rw [← state_add,← state_add,Nat.add_sub_of_le kt]
      exact last _ (by omega)
    obtain ⟨rest,sum,path⟩ := ih (t-k) (by omega) (state x k) fin
    exact ⟨k::rest,by simp [sum,Nat.add_sub_of_le kt],
      fun i hi => le_of_not_gt (Nat.find_min down hi),hk,path⟩

theorem firstDropChain_unique {x : ℕ} {as bs : List ℕ} (ha : FirstDropChain x as)
    (hb : FirstDropChain x bs) (same : as.sum=bs.sum) : as=bs := by
  induction as generalizing x bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons t ts =>
      have zero : t=0 := by simpa using (show t=0 from by simp at same; omega)
      have h := hb.2.1
      rw [zero] at h
      exact False.elim ((lt_irrefl x) h)
  | cons t ts ih =>
    cases bs with
    | nil =>
      have zero : t=0 := by simp at same; omega
      have h := ha.2.1
      rw [zero] at h
      exact False.elim ((lt_irrefl x) h)
    | cons k ks =>
      have e : t=k := le_antisymm (le_of_not_gt fun lt => (not_lt_of_ge (ha.1 k lt)) hb.2.1)
        (le_of_not_gt fun lt => (not_lt_of_ge (hb.1 t lt)) ha.2.1)
      subst k
      congr 1
      exact ih ha.2.2 hb.2.2 (by simpa using same)

theorem valley_transfer_firstDrops {p : ℕ} (hu : UnboundedOrbit p) (j : ℕ) :
    ∃! ts : List ℕ, ts.sum=valleyTime p (j+1)-(valleyTime p j+1) ∧ FirstDropChain (valleyHead p j) ts := by
  let a := valleyTime p j+1
  let b := valleyTime p (j+1)
  have leab : a≤b := (suffixMinimumTime_spec p a).1
  have last (i : ℕ) (lt : i<b-a) : state (valleyHead p j) (b-a)<state (valleyHead p j) i := by
    change state (state p a) (b-a)<state (state p a) i
    rw [← state_add, ← state_add,Nat.add_sub_of_le leab]
    exact lt_of_le_of_ne ((suffixMinimumTime_spec p a).2 _ (by omega))
      (fun eq => (show a+i≠b by omega) (state_injective_of_unbounded hu eq).symm)
  obtain ⟨ts,s,h⟩ := exists_firstDropChain (b-a) (valleyHead p j) last
  exact ⟨ts,⟨s,h⟩,fun _ hb => firstDropChain_unique hb.2 h (hb.1.trans s.symm)⟩

noncomputable def firstDropCost (x : ℕ) : List ℕ → ℝ
  | [] => 1
  | k::ks => ((x:ℝ)/state x k)*firstDropCost (state x k) ks

theorem firstDropCost_endpoint {x : ℕ} (hx : x.Prime) (ks : List ℕ) :
    firstDropCost x ks*(state x ks.sum:ℝ)=x := by
  induction ks generalizing x with
  | nil => simp [firstDropCost,state]
  | cons k ks ih =>
    rw [firstDropCost,List.sum_cons,state_add,mul_assoc,ih (x := state x k) (iterate_prime hx k)]
    have nonzero : state x k ≠ 0 := (iterate_prime hx k).ne_zero
    exact div_mul_cancel₀ _ (by exact_mod_cast nonzero)

theorem valley_firstDrop_price {p j : ℕ} (hp : p.Prime) (ks : List ℕ)
    (dur : ks.sum=valleyTime p (j+1)-(valleyTime p j+1)) :
    firstDropCost (valleyHead p j) ks*(valleyValue p (j+1):ℝ)=valleyHead p j := by
  have endAt : state (valleyHead p j) ks.sum=valleyValue p (j+1) := by
    unfold valleyHead valleyValue
    rw [← state_add,dur,Nat.add_sub_of_le (show valleyTime p j+1 ≤ valleyTime p (j+1) from (suffixMinimumTime_spec p _).1)]
  exact endAt ▸ firstDropCost_endpoint (iterate_prime hp (valleyTime p j+1)) ks

noncomputable def normalizedValley (p j : ℕ) : ℝ := ((valleyValue p j:ℝ)+1)/10^j
noncomputable def valleyLimit (p : ℕ) : ℝ := ⨅ j, normalizedValley p j
noncomputable def valleyFactor (p j : ℕ) : ℝ :=
  (cofactor p (valleyTime p j):ℝ)*((valleyHead p j:ℝ)/valleyValue p (j+1))
noncomputable def valleyCost (p n : ℕ) : ℝ := ∏ j ∈ range n, valleyFactor p j

theorem valleyHead_le {p : ℕ} (hp : p.Prime) (j : ℕ) : valleyHead p j ≤ digitExtend (valleyValue p j) := by
  change state p (valleyTime p j+1) ≤ digitExtend (state p (valleyTime p j))
  rw [show state p (valleyTime p j+1)=T (state p (valleyTime p j)) from Function.iterate_succ_apply' ..]
  exact Nat.le_of_dvd (lt_trans Nat.zero_lt_one (extend_gt_one (iterate_prime hp _).pos)) (T_dvd (iterate_prime hp _).pos)

theorem normalizedValley_antitone {p : ℕ} (hp : p.Prime) : Antitone (normalizedValley p) := by
  apply antitone_nat_of_succ_le
  intro j
  have le := ((suffixMinimumTime_spec p (valleyTime p j+1)).2 _ le_rfl).trans (valleyHead_le hp j)
  change valleyValue p (j+1) ≤ 10*valleyValue p j+valleyValue p j%10 at le
  have up : (valleyValue p (j+1):ℝ)+1 ≤ 10*((valleyValue p j:ℝ)+1) := by
    exact_mod_cast (show valleyValue p (j+1)+1≤10*(valleyValue p j+1) by omega)
  unfold normalizedValley
  rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right up (by positivity : (0:ℝ)≤10^j)]

theorem valleyLimit_le (p j : ℕ) : valleyLimit p ≤ normalizedValley p j := by
  apply ciInf_le _ j
  refine ⟨0,?_⟩
  rintro _ ⟨i,rfl⟩
  unfold normalizedValley
  positivity

theorem normalizedValley_tendsto {p : ℕ} (hp : p.Prime) :
    Tendsto (normalizedValley p) atTop (𝓝 (valleyLimit p)) := by
  apply tendsto_atTop_ciInf (normalizedValley_antitone hp)
  exact ⟨valleyLimit p,by rintro _ ⟨i,rfl⟩; exact valleyLimit_le p i⟩

private theorem actual_valley_edge {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (cofactor p (valleyTime p j):ℝ)*(valleyHead p j:ℝ)=10*(valleyValue p j:ℝ)+lastDigit (valleyValue p j) := by
  exact_mod_cast step_factor hp (valleyTime p j)

theorem valleyCost_mono {p : ℕ} (hp : p.Prime) : Monotone (valleyCost p) := by
  have one (j : ℕ) : 1 ≤ valleyFactor p j := by
    have head := actual_valley_edge hp j
    have pos : 0 < (valleyValue p j:ℝ) := by exact_mod_cast (iterate_prime hp (valleyTime p j)).pos
    have pos' : 0 < (valleyValue p (j+1):ℝ) := by exact_mod_cast (iterate_prime hp _).pos
    have hv : 0 < valleyHead p j := (iterate_prime hp _).pos
    have co : 0 < cofactor p (valleyTime p j) := by
      by_contra! h
      have hz : cofactor p (valleyTime p j)=0 := by omega
      rw [hz,Nat.cast_zero,zero_mul] at head
      linarith [show (0:ℝ) ≤ lastDigit (valleyValue p j) by positivity]
    apply one_le_mul_of_one_le_of_one_le (by exact_mod_cast co)
    exact (one_le_div pos').2 (by exact_mod_cast (suffixMinimumTime_spec p (valleyTime p j+1)).2 _ le_rfl)
  apply monotone_nat_of_le_succ
  intro j
  unfold valleyCost
  rw [prod_range_succ]
  exact le_mul_of_one_le_right (prod_nonneg (fun i _ => le_trans zero_le_one (one i))) (one j)

/-- The inputs are the actual prime seed and its suffix minima. -/
theorem actual_valley_limit_iff_bounded_cost {p : ℕ} (hp : p.Prime) :
    0 < valleyLimit p ↔ ∃ B : ℝ, ∀ n, valleyCost p n ≤ B := by
  let v (j : ℕ) : ℝ := valleyValue p j
  let s (j : ℕ) : ℝ := valleyHead p j
  let a (j : ℕ) : ℝ := cofactor p (valleyTime p j)
  let d (j : ℕ) : ℝ := lastDigit (valleyValue p j)
  have pos (i : ℕ) : 0<v i := by dsimp [v,valleyValue,state]; exact_mod_cast (iterate_prime hp (valleyTime p i)).pos
  have digit (i : ℕ) : 0≤d i ∧ d i≤9 := by
    exact ⟨by dsimp [d]; positivity,by dsimp [d]; exact_mod_cast (show lastDigit (valleyValue p i) ≤ 9 from
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10)))⟩
  have edge (j : ℕ) : a j*s j=10*v j+d j := actual_valley_edge hp j
  constructor
  · intro hl
    obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (3/valleyLimit p) (by norm_num : (1:ℝ)<10)
    have base : 3<valleyLimit p*(10:ℝ)^J := by
      have := (div_lt_iff₀ hl).mp hJ
      linarith
    have geom (j : ℕ) : 2*(10:ℝ)^j ≤ v (J+j) := by
      have floor := valleyLimit_le p (J+j)
      change valleyLimit p ≤ (v (J+j)+1)/10^(J+j) at floor
      have lhs := (le_div_iff₀ (by positivity)).mp floor
      rw [pow_add,← mul_assoc] at lhs
      have big := mul_le_mul_of_nonneg_right base.le (by positivity : (0:ℝ)≤10^j)
      linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤10) (n := j)]
    have later (n : ℕ) : valleyCost p (J+n) ≤ valleyCost p J * v J := by
      have h := valley_cost_height_bound (fun i => v (J+i)) (fun i => s (J+i)) (fun i => a (J+i))
        (fun i => d (J+i)) (by norm_num : (1:ℝ)<2) geom (fun i => digit (J+i)) (fun i => edge (J+i)) n
      norm_num at h
      unfold valleyCost
      rw [prod_range_add]
      apply mul_le_mul_of_nonneg_left _ (by unfold valleyFactor; positivity)
      exact h
    refine ⟨valleyCost p J * v J,fun n => ?_⟩
    by_cases ge : J≤n
    · simpa [Nat.add_sub_of_le ge] using later (n-J)
    · exact (valleyCost_mono hp (by omega : n≤J)).trans (by simpa using later 0)
  · rintro ⟨B,bud⟩
    have one : 1≤B := by simpa [valleyCost] using bud 0
    have bpos : 0<B := by linarith
    have lower (n : ℕ) : v 0/B ≤ normalizedValley p n := by
      have h := valley_height_of_cost_bound v s a d pos (fun i => (digit i).1) edge n (bud n)
      change v 0/B ≤ (v n+1)/10^n
      rw [div_le_div_iff₀ bpos (by positivity)]
      linarith
    exact lt_of_lt_of_le (div_pos (pos 0) bpos) (le_ciInf lower)

theorem escaping_valley_criterion {p : ℕ} (hp : p.Prime) (hu : UnboundedOrbit p) :
    StrictMono (valleyValue p) ∧ Tendsto (normalizedValley p) atTop (𝓝 (valleyLimit p)) ∧
    (∀ j, ∃! ts : List ℕ, ts.sum=valleyTime p (j+1)-(valleyTime p j+1) ∧ FirstDropChain (valleyHead p j) ts) ∧
    (0<valleyLimit p ↔ ∃ B : ℝ, ∀ n, valleyCost p n≤B) :=
  ⟨valleyValue_strictMono hu, normalizedValley_tendsto hp, valley_transfer_firstDrops hu,
    actual_valley_limit_iff_bounded_cost hp⟩

end PrimeDynamics
