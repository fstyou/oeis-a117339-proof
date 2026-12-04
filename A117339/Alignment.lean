module

public import A117339.Baker
public import A117339.Comparison

@[expose] public section

-- oeis-a117339-logarithmic-gap
section

/-!
# A117339 from a weighted bound for four logarithms

The fourth base is the ratio of the clearing coefficients. The weighted
coefficient parameter divides the contribution from the three fixed bases
by the logarithmic height bound of that fourth base.
-/

namespace A117339Separation

private theorem log_ratio_le_two_relative {H L D : ℕ} (low : 0 < L) (diff : 0 < D)
    (sum : L + D = H) (half : 2 * D ≤ H) :
    0 < Real.log ((H : ℝ) / L) ∧ Real.log ((H : ℝ) / L) ≤ (2 * D : ℝ) / H := by
  have realSum : (L : ℝ) + D = H := by exact_mod_cast sum
  have realHalf : (2 : ℝ) * D ≤ H := by exact_mod_cast half
  have lowReal : (0 : ℝ) < L := by exact_mod_cast low
  have highReal : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have diffReal : (0 : ℝ) < D := by exact_mod_cast diff
  have ratio : (1 : ℝ) < H / L := (one_lt_div lowReal).mpr (by linarith)
  refine ⟨Real.log_pos ratio, ?_⟩
  calc
    _ ≤ (H : ℝ) / L - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = (D : ℝ) / L := by
      field_simp
      linarith
    _ ≤ _ := (div_le_div_iff₀ lowReal highReal).mpr (by nlinarith)

/-- A lower bound polynomial in the logarithmic height of the fourth base.
The bound is weaker than the weighted Matveev estimate and admits wider
separation between the kept and dropped divisor scales. -/
def PolynomialLogEstimate (K : ℝ) (degree : ℕ) : Prop :=
  ∀ {u v m n : ℕ},
    Smooth u → Smooth v → 0 < m → 0 < n → m * u ≠ n * v →
    let x := m * u
    let y := n * v
    let A := Real.log (max 5 (m * n) : ℕ)
    let Z := Real.log (max x y : ℕ)
    (-K * A ^ degree * (1 + Real.log (max 1 Z))) ≤
      Real.log (Real.log (((max x y : ℕ) : ℝ) / ((min x y : ℕ) : ℝ)))

def PolynomialLogSmoothBound : Prop :=
  ∃ (K : ℝ) (degree : ℕ), 0 < K ∧ 0 < degree ∧ PolynomialLogEstimate K degree

/-- A relative error bounded by `C / Q` forces equality when the logarithmic
size of `Q` exceeds the cost of the coefficient heights. -/
theorem equal_of_logarithmic_gap {u v m n : ℕ} {K C Q : ℝ} {degree : ℕ}
    (estimate : PolynomialLogEstimate K degree)
    (us : Smooth u) (vs : Smooth v) (mp : 0 < m) (np : 0 < n) (Cp : 0 < C) (size : 2 * C ≤ Q)
    (close : (Nat.dist (m * u) (n * v) : ℝ) / (max (m * u) (n * v) : ℕ) ≤ C / Q)
    (gap : K * Real.log (max 5 (m * n) : ℕ) ^ degree *
      (1 + Real.log (max 1 (Real.log (max (m * u) (n * v) : ℕ)))) + Real.log (2 * C) < Real.log Q) :
    m * u = n * v := by
  by_contra unequal
  let x := m * u
  let y := n * v
  let H := max x y
  let L := min x y
  let D := Nat.dist x y
  have hQ : 0 < Q := (by linarith : 0 < 2 * C).trans_le size
  have hH : (0 : ℝ) < H := by
    exact_mod_cast (Nat.mul_pos mp us.1).trans_le (le_max_left x y)
  have low : 0 < L := lt_min (Nat.mul_pos mp us.1) (Nat.mul_pos np vs.1)
  have diff : 0 < D := Nat.dist_pos_of_ne unequal
  have sum : L + D = H := by
    rcases le_total x y with h | h
    · exact by simp [L, D, H, min_eq_left h, max_eq_right h, Nat.dist_eq_sub_of_le h, Nat.add_sub_of_le h]
    · exact by simp [L, D, H, min_eq_right h, max_eq_left h, Nat.dist_eq_sub_of_le_right h, Nat.add_sub_of_le h]
  have rel : (2 * D : ℝ) / H ≤ 2 * C / Q := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left close (by norm_num)
  have half : 2 * D ≤ H := by
    have h := rel.trans ((div_le_one₀ hQ).mpr size)
    exact_mod_cast (div_le_one₀ hH).mp h
  obtain ⟨positive, upper⟩ := log_ratio_le_two_relative low diff sum half
  have logUpper := Real.log_le_log positive (upper.trans rel)
  rw [Real.log_div (by positivity) hQ.ne'] at logUpper
  have logLower := estimate us vs mp np unequal
  change _ ≤ Real.log (Real.log ((H : ℝ) / L)) at logLower
  linarith only [logUpper, logLower, gap]

end A117339Separation

namespace A117339Conditional

end A117339Conditional

end

-- oeis-a117339-logarithmic-cutoffs
section

/-!
# Separated logarithmic cutoffs

The cutoffs are defined on the logarithm of the window scale. A fixed
cutoff remains smaller than any fixed positive power of the scale.
-/

namespace A117339Scales

open Filter
open scoped Topology

noncomputable def logBandScale (z : ℝ) : ℝ := 2 + max 0 (Real.log z)

def logBandPower (degree band : ℕ) : ℕ := (degree + 2) ^ band

noncomputable def logBandCutoff (degree : ℕ) (z : ℝ) (band : ℕ) : ℕ :=
  ⌈Real.exp (logBandScale z ^ logBandPower degree band)⌉₊

theorem logBandScale_ge (z : ℝ) : 2 ≤ logBandScale z :=
  le_add_of_nonneg_right (le_max_left _ _)

theorem logBandScale_eventually_gt (b : ℝ) : ∀ᶠ z : ℝ in atTop, b < logBandScale z := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop b] with z hz
  have hlog : Real.log z ≤ max 0 (Real.log z) := le_max_right _ _
  unfold logBandScale
  linarith

theorem logBandPower_pos (degree band : ℕ) : 0 < logBandPower degree band := by
  unfold logBandPower
  positivity

theorem logBandPower_gap (degree band : ℕ) :
    degree * logBandPower degree band + 1 < logBandPower degree (band + 1) := by
  have positive := logBandPower_pos degree band
  rw [show logBandPower degree (band + 1) = (degree + 2) * logBandPower degree band by
    rw [logBandPower, pow_succ, logBandPower, Nat.mul_comm]]
  rw [Nat.add_mul]
  omega

theorem logBandCutoff_monotone (degree : ℕ) (z : ℝ) : Monotone (logBandCutoff degree z) := by
  intro a b order
  apply Nat.ceil_mono
  apply Real.exp_le_exp.mpr
  have ge : 1 ≤ logBandScale z := (by norm_num : (1 : ℝ) ≤ 2).trans (logBandScale_ge z)
  apply pow_le_pow_right₀ ge
  exact Nat.pow_le_pow_right (by omega : 0 < degree + 2) order

theorem logBandCutoff_pos (degree band : ℕ) (z : ℝ) : 0 < logBandCutoff degree z band := by
  have positive := (Real.exp_pos (logBandScale z ^ logBandPower degree band)).trans_le
    (Nat.le_ceil (Real.exp (logBandScale z ^ logBandPower degree band)))
  exact_mod_cast positive

theorem logBandCutoff_two_le (degree band : ℕ) (z : ℝ) : 2 ≤ logBandCutoff degree z band := by
  have base : 0 < logBandScale z := (by norm_num : (0 : ℝ) < 2).trans_le (logBandScale_ge z)
  have expLarge : 1 < Real.exp (logBandScale z ^ logBandPower degree band) := by
    rw [← Real.exp_zero, Real.exp_lt_exp]
    exact pow_pos base _
  have positive := expLarge.trans_le
    (Nat.le_ceil (Real.exp (logBandScale z ^ logBandPower degree band)))
  exact Nat.succ_le_of_lt (by exact_mod_cast positive)

theorem logBandCutoff_log_bounds (degree band : ℕ) (z : ℝ) :
    logBandScale z ^ logBandPower degree band ≤ Real.log (logBandCutoff degree z band) ∧
      Real.log (logBandCutoff degree z band) ≤ logBandScale z ^ logBandPower degree band + Real.log 2 := by
  let x := logBandScale z ^ logBandPower degree band
  have expOne : 1 ≤ Real.exp x := Real.one_le_exp (pow_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans
    (logBandScale_ge z)) _)
  have lower := Real.log_le_log (Real.exp_pos x) (Nat.le_ceil (Real.exp x))
  rw [Real.log_exp] at lower
  refine ⟨lower, ?_⟩
  have ceilUpper : (logBandCutoff degree z band : ℝ) ≤ 2 * Real.exp x :=
    (Nat.ceil_lt_add_one (Real.exp_nonneg x)).le.trans (by linarith)
  have upper := Real.log_le_log (by exact_mod_cast logBandCutoff_pos degree band z :
    (0 : ℝ) < logBandCutoff degree z band) ceilUpper
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp, add_comm] at upper
  exact upper

/-- Each cutoff has logarithmic size smaller than any positive multiple of
the logarithm of the window scale. -/
theorem logBandCutoff_eventually_below (degree band : ℕ) {p : ℝ} (positive : 0 < p) :
    ∀ᶠ z : ℝ in atTop, p * Real.log (logBandCutoff degree z band) < z := by
  let power := logBandPower degree band
  let weight : ℝ := 2 * p * 2 ^ power
  have wPos : 0 < weight := by dsimp [weight]; positivity
  have small := (Real.isLittleO_pow_log_id_atTop (n := power)).bound
    (c := 1 / (2 * weight)) (by positivity)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_gt_atTop (0 : ℝ), small]
    with z hz zPos hSmall
  have logZ : 0 ≤ Real.log z := (by norm_num : (0 : ℝ) ≤ 2).trans hz
  have base : logBandScale z ≤ 2 * Real.log z := by
    simp only [logBandScale, max_eq_right logZ]
    linarith
  have logTwo : Real.log 2 ≤ logBandScale z ^ power := by
    have one : 1 ≤ logBandScale z := (by norm_num : (1 : ℝ) ≤ 2).trans (logBandScale_ge z)
    have large := pow_le_pow_right₀ one (Nat.succ_le_of_lt (logBandPower_pos degree band))
    rw [pow_one] at large
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans
      ((by linarith [one] : (2 : ℝ) - 1 ≤ logBandScale z).trans large)
  have major : Real.log (logBandCutoff degree z band) ≤ 2 * (2 * Real.log z) ^ power := by
    have first := (logBandCutoff_log_bounds degree band z).2
    have second := pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 2).trans (logBandScale_ge z)) base power
    linarith only [first, second, logTwo]
  have realSmall : Real.log z ^ power ≤ (1 / (2 * weight)) * z := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg zPos.le, abs_of_nonneg (pow_nonneg logZ _)] using hSmall
  calc
    _ ≤ p * (2 * (2 * Real.log z) ^ power) := mul_le_mul_of_nonneg_left major positive.le
    _ = weight * Real.log z ^ power := by rw [mul_pow]; dsimp [weight]; ring1
    _ ≤ weight * ((1 / (2 * weight)) * z) := mul_le_mul_of_nonneg_left realSmall wPos.le
    _ = z / 2 := by field_simp
    _ < z := by linarith

theorem logBandCutoff_succ_pow_eventually_le (degree band exponent : ℕ) (Y : ℕ → ℕ)
    (large : Tendsto Y atTop atTop) :
    ∀ᶠ k in atTop, (logBandCutoff degree (Real.log (Y k)) band + 1) ^ exponent ≤ Y k := by
  have logLarge := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp large)
  have bound := logLarge.eventually (logBandCutoff_eventually_below degree band
    (p := 2 * (exponent + 1 : ℕ)) (by positivity))
  filter_upwards [bound, large.eventually_ge_atTop 2] with k hk ybig
  let Q := logBandCutoff degree (Real.log (Y k)) band
  have qbig := logBandCutoff_two_le degree band (Real.log (Y k))
  have qle : Q + 1 ≤ Q ^ 2 := by
    have twice := Nat.mul_le_mul_left Q qbig
    rw [pow_two]
    dsimp [Q] at *
    omega
  have logQ : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))
  have exponentLe : ((2 * exponent : ℕ) : ℝ) ≤ 2 * (exponent + 1 : ℕ) := by push_cast; linarith
  have logY := (mul_le_mul_of_nonneg_right exponentLe logQ).trans_lt hk
  change ((2 * exponent : ℕ) : ℝ) * Real.log Q < Real.log (Y k) at logY
  rw [← Real.log_pow] at logY
  have qPowPos : (0 : ℝ) < (Q : ℝ) ^ (2 * exponent) := by
    have h : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
    positivity
  have yp : (0 : ℝ) < Y k := by exact_mod_cast (by omega : 0 < Y k)
  have qPow : Q ^ (2 * exponent) ≤ Y k := by
    exact_mod_cast ((Real.log_le_log_iff qPowPos yp).mp logY.le)
  exact (Nat.pow_le_pow_left qle exponent).trans (by simpa [pow_mul] using qPow)

/-- The first band controls the coefficient height, and the next band
dominates its entire cost in the polynomial logarithmic estimate. -/
theorem logBandCutoff_eventually_dominates (degree band : ℕ) (K a b c : ℝ) :
    ∀ᶠ z : ℝ in atTop,
      K * (a * logBandScale z ^ logBandPower degree band) ^ degree * (b * logBandScale z) + c <
        Real.log (logBandCutoff degree z (band + 1)) := by
  let power := degree * logBandPower degree band + 1
  let constant := K * a ^ degree * b
  let C := constant + max 0 c
  filter_upwards [logBandScale_eventually_gt C] with z hC
  let L := logBandScale z
  have Lgreat : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 2).trans (logBandScale_ge z)
  have Lpos : 0 < L := zero_lt_one.trans_le Lgreat
  have one : 1 ≤ L ^ power := one_le_pow₀ Lgreat
  have cCost : c ≤ max 0 c * L ^ power := (le_max_right _ _).trans
    (le_mul_of_one_le_right (le_max_left _ _) one)
  calc
    _ = constant * L ^ power + c := by
      change K * (a * L ^ logBandPower degree band) ^ degree * (b * L) + c = _
      rw [mul_pow, ← pow_mul, Nat.mul_comm (logBandPower degree band) degree]
      unfold constant power
      rw [pow_succ L (degree * logBandPower degree band)]
      ring1
    _ ≤ C * L ^ power := by
      unfold C
      rw [add_mul]
      exact add_le_add le_rfl cCost
    _ < L * L ^ power := mul_lt_mul_of_pos_right (show C < L from hC) (pow_pos Lpos _)
    _ = L ^ (power + 1) := (pow_succ' L power).symm
    _ ≤ L ^ logBandPower degree (band + 1) :=
      pow_le_pow_right₀ Lgreat (Nat.succ_le_of_lt (logBandPower_gap degree band))
    _ ≤ _ := (logBandCutoff_log_bounds degree (band + 1) z).1

end A117339Scales

namespace A117339Separation

open A117339Scales Filter
open scoped Topology

theorem log_clearing_height_of_band {m n exponent degree band : ℕ} (z : ℝ)
    (mp : 0 < m) (np : 0 < n) (bound : m * n ≤ (logBandCutoff degree z band + 1) ^ exponent) :
    Real.log (max 5 (m * n) : ℕ) ≤ (2 + 3 * (exponent : ℝ)) * logBandScale z ^ logBandPower degree band := by
  let Q := logBandCutoff degree z band
  let P := logBandScale z ^ logBandPower degree band
  have Qp : (0 : ℝ) < (Q : ℝ) := by
    dsimp [Q]
    exact_mod_cast logBandCutoff_pos degree band z
  have Qbig : (1 : ℝ) ≤ Q := by
    exact_mod_cast Nat.succ_le_of_lt (logBandCutoff_pos degree band z)
  have Pbig : 2 ≤ P := by
    have base := logBandScale_ge z
    have p := pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans base)
      (Nat.succ_le_of_lt (logBandPower_pos degree band))
    simpa only [pow_one] using base.trans (show logBandScale z ≤ P by simpa only [pow_one] using p)
  have logTwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have logQ := (logBandCutoff_log_bounds degree band z).2
  change Real.log Q ≤ P + Real.log 2 at logQ
  have logNext : Real.log ((Q : ℝ) + 1) ≤ 3 * P := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (Q : ℝ) + 1) (by linarith : (Q : ℝ) + 1 ≤ 2 * Q)
    rw [Real.log_mul (by norm_num) Qp.ne'] at h
    linarith only [h, logQ, logTwo, Pbig]
  rcases le_total 5 (m * n) with small | large
  · have castBound : ((m * n : ℕ) : ℝ) ≤ ((Q : ℝ) + 1) ^ exponent := by exact_mod_cast bound
    have h := Real.log_le_log (by exact_mod_cast Nat.mul_pos mp np : (0 : ℝ) < ((m * n : ℕ) : ℝ)) castBound
    rw [Real.log_pow] at h
    have hl := mul_le_mul_of_nonneg_left logNext (Nat.cast_nonneg exponent)
    rw [max_eq_right small]
    change _ ≤ (2 + 3 * (exponent : ℝ)) * P
    nlinarith only [h, hl, Pbig]
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    rw [max_eq_left large, Nat.cast_ofNat]
    change Real.log 5 ≤ (2 + 3 * (exponent : ℝ)) * P
    have extra : 0 ≤ (exponent : ℝ) * P := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith only [h, Pbig, extra]

theorem log_scaled_height_of_power {H Y exponent : ℕ} (hH : 0 < H) (loge : 1 ≤ Real.log Y)
    (size : H ≤ Y ^ exponent) :
    1 + Real.log (max 1 (Real.log H)) ≤ (2 + (exponent : ℝ)) * logBandScale (Real.log Y) := by
  let z := Real.log Y
  have castBound : (H : ℝ) ≤ (Y : ℝ) ^ exponent := by exact_mod_cast size
  have h := Real.log_le_log (by exact_mod_cast hH : (0 : ℝ) < H) castBound
  rw [Real.log_pow] at h
  have upper : max 1 (Real.log H) ≤ ((exponent : ℝ) + 1) * z := by
    have extra : 0 ≤ (exponent : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    exact max_le (by nlinarith [loge, extra]) (h.trans (by nlinarith [loge]))
  have hlog := Real.log_le_log (zero_lt_one.trans_le (le_max_left (1 : ℝ) _)) upper
  have coeffPos : 0 < (exponent : ℝ) + 1 := by positivity
  have zpos : 0 < z := zero_lt_one.trans_le loge
  rw [Real.log_mul coeffPos.ne' zpos.ne'] at hlog
  have logCoeff := Real.log_le_sub_one_of_pos coeffPos
  have zlog : 0 ≤ Real.log z := Real.log_nonneg loge
  have scale : logBandScale z = 2 + Real.log z := by simp [logBandScale, max_eq_right zlog]
  rw [scale]
  have extra : 0 ≤ (exponent : ℝ) * Real.log z := mul_nonneg (Nat.cast_nonneg _) zlog
  nlinarith only [hlog, logCoeff, zlog, extra, Nat.cast_nonneg (α := ℝ) exponent]

/-- The polynomial logarithmic estimate forces exact alignment across a
separated band. The heights of the clearing coefficients are controlled by
the lower cutoff, and the error is controlled by the upper cutoff. -/
theorem eventually_equal_of_logBand {K a b C : ℝ} {degree band : ℕ}
    (estimate : PolynomialLogEstimate K degree) (Kpos : 0 < K) (Cpos : 0 < C)
    (z : ℕ → ℝ) (large : Tendsto z atTop atTop) (U V m n : ℕ → ℕ)
    (smooth : ∀ᶠ k in atTop, Smooth (U k) ∧ Smooth (V k) ∧ 0 < m k ∧ 0 < n k)
    (coeff : ∀ᶠ k in atTop, Real.log (max 5 (m k * n k) : ℕ) ≤
      a * logBandScale (z k) ^ logBandPower degree band)
    (height : ∀ᶠ k in atTop,
      1 + Real.log (max 1 (Real.log (max (m k * U k) (n k * V k) : ℕ))) ≤ b * logBandScale (z k))
    (close : ∀ᶠ k in atTop, (Nat.dist (m k * U k) (n k * V k) : ℝ) /
      (max (m k * U k) (n k * V k) : ℕ) ≤ C / logBandCutoff degree (z k) (band + 1)) :
    ∀ᶠ k in atTop, m k * U k = n k * V k := by
  have dominance := large.eventually (logBandCutoff_eventually_dominates degree band K a b (Real.log (2 * C)))
  have enough := large.eventually (logBandCutoff_eventually_dominates degree band 0 0 0 (Real.log (2 * C)))
  filter_upwards [smooth, coeff, height, close, dominance, enough] with k hs hc hh he hg hq
  obtain ⟨hu, hv, hm, hn⟩ := hs
  let H := max (m k * U k) (n k * V k)
  let A := Real.log (max 5 (m k * n k) : ℕ)
  let Q : ℝ := logBandCutoff degree (z k) (band + 1)
  have Qpos : 0 < Q := by
    change (0 : ℝ) < (logBandCutoff degree (z k) (band + 1) : ℝ)
    exact_mod_cast logBandCutoff_pos degree (band + 1) (z k)
  have hQ : 2 * C ≤ Q := by
    apply (Real.log_le_log_iff (by positivity : (0 : ℝ) < 2 * C) Qpos).mp
    simpa only [neg_zero, zero_mul, zero_add] using hq.le
  have Afinal : 0 ≤ A := Real.log_nonneg (by exact_mod_cast ((by decide : (1 : ℕ) ≤ 5).trans (le_max_left ..)))
  have hA := pow_le_pow_left₀ Afinal hc degree
  have hH : 0 ≤ 1 + Real.log (max 1 (Real.log H)) := by
    linarith [Real.log_nonneg (le_max_left 1 (Real.log H))]
  have major := mul_le_mul hA hh hH (pow_nonneg (Afinal.trans hc) _)
  have major' := mul_le_mul_of_nonneg_left major Kpos.le
  apply equal_of_logarithmic_gap estimate hu hv hm hn Cpos hQ he
  have bound : K * A ^ degree * (1 + Real.log (max 1 (Real.log H))) + Real.log (2 * C) ≤
      K * (a * logBandScale (z k) ^ logBandPower degree band) ^ degree * (b * logBandScale (z k)) +
        Real.log (2 * C) := by
    simpa only [H, mul_assoc] using add_le_add major' (le_refl (Real.log (2 * C)))
  exact bound.trans_lt hg

end A117339Separation

namespace A117339Word

open A117339Scales A117339Separation Filter
open scoped Topology

/-- Bounded-length comparison words determine the exact ratio of two
smooth sums when the divisor cutoffs separate their coefficient heights
from their approximation errors. -/
theorem eventually_align_words_of_logBands {K : ℝ} {degree band lenW lenZ exponent : ℕ}
    (estimate : PolynomialLogEstimate K degree) (Kpos : 0 < K) {C : ℚ} (Cpos : 0 < C)
    (Y U V : ℕ → ℕ) (large : Tendsto Y atTop atTop) (w z : ℕ → List ℕ) (B : ℕ → ℚ)
    (positiveW : ∀ k, 0 < sumCoefficient (w k)) (positiveZ : ∀ k, 0 < sumCoefficient (z k))
    (lengthW : ∀ k, (w k).length ≤ lenW) (lengthZ : ∀ k, (z k).length ≤ lenZ)
    (retained : ∀ᶠ k in atTop, ∀ d, d ∈ w k ∨ d ∈ z k → d ≤ logBandCutoff degree (Real.log (Y k)) band)
    (smooth : ∀ᶠ k in atTop, Smooth (U k) ∧ Smooth (V k))
    (size : ∀ᶠ k in atTop, U k ≤ Y k ^ exponent ∧ V k ≤ Y k ^ exponent)
    (close : ∀ᶠ k in atTop, ∃ lower t : ℚ,
      0 < lower ∧ lower ≤ (U k : ℚ) ∧ lower ≤ (V k : ℚ) ∧
        |(U k : ℚ) - B k * sumCoefficient (w k)| ≤ t ∧
        |(V k : ℚ) - B k * sumCoefficient (z k)| ≤ t ∧
        2 * t / lower ≤ C / logBandCutoff degree (Real.log (Y k)) (band + 1)) :
    ∀ᶠ k in atTop, (U k : ℚ) / (V k : ℚ) = sumCoefficient (w k) / sumCoefficient (z k) := by
  classical
  choose m n clear using fun k => clear_positive_sums (w k) (z k) (positiveW k) (positiveZ k)
  let logY (k : ℕ) := Real.log (Y k)
  let total := lenW + lenZ + (lenW + lenZ)
  have powerBound : ∀ᶠ k in atTop, m k * n k ≤ (logBandCutoff degree (logY k) band + 1) ^ total := by
    filter_upwards [retained] with k h
    let Q := logBandCutoff degree (logY k) band
    have wUpper : coefficientBound (w k) ≤ (Q + 1) ^ lenW :=
      (coefficientBound_le_pow _ _ (fun d hd => h d (Or.inl hd))).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (lengthW k))
    have zUpper : coefficientBound (z k) ≤ (Q + 1) ^ lenZ :=
      (coefficientBound_le_pow _ _ (fun d hd => h d (Or.inr hd))).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (lengthZ k))
    have both := Nat.mul_le_mul wUpper zUpper
    rw [← pow_add] at both
    have hm := (clear k).2.2.2.1.trans both
    have hn := (clear k).2.2.2.2.trans both
    simpa only [total, pow_add] using Nat.mul_le_mul hm hn
  have coefficients : ∀ᶠ k in atTop, Real.log (max 5 (m k * n k) : ℕ) ≤
      (2 + 3 * (total : ℝ)) * logBandScale (logY k) ^ logBandPower degree band := by
    filter_upwards [powerBound] with k hk
    exact log_clearing_height_of_band (logY k) (clear k).1 (clear k).2.1 hk
  have logLarge : Tendsto logY atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp large)
  have totalBound := logBandCutoff_succ_pow_eventually_le degree band total Y large
  have heights : ∀ᶠ k in atTop,
      1 + Real.log (max 1 (Real.log (max (m k * U k) (n k * V k) : ℕ))) ≤
        (2 + ((exponent + 1 : ℕ) : ℝ)) * logBandScale (logY k) := by
    filter_upwards [powerBound, totalBound, size, smooth, logLarge.eventually_ge_atTop 1] with k hp hY hs hSm hlog
    have mn := hp.trans hY
    have mY := (Nat.le_mul_of_pos_right _ (clear k).2.1).trans mn
    have nY := (Nat.le_mul_of_pos_left _ (clear k).1).trans mn
    apply log_scaled_height_of_power ((Nat.mul_pos (clear k).1 hSm.1.1).trans_le (le_max_left _ _)) hlog
    rw [pow_succ']
    exact max_le (Nat.mul_le_mul mY hs.1) (Nat.mul_le_mul nY hs.2)
  have smoothAndPos : ∀ᶠ k in atTop, Smooth (U k) ∧ Smooth (V k) ∧ 0 < m k ∧ 0 < n k := by
    filter_upwards [smooth] with k hs
    exact ⟨hs.1, hs.2, (clear k).1, (clear k).2.1⟩
  have relative : ∀ᶠ k in atTop,
      (Nat.dist (m k * U k) (n k * V k) : ℝ) / (max (m k * U k) (n k * V k) : ℕ) ≤
        (C : ℝ) / logBandCutoff degree (logY k) (band + 1) := by
    filter_upwards [close] with k hk
    obtain ⟨lower, t, hl, hu, hv, hwe, hze, herror⟩ := hk
    have hm : (0 : ℚ) < m k := by exact_mod_cast (clear k).1
    have hn : (0 : ℚ) < n k := by exact_mod_cast (clear k).2.1
    have cleared := relative_cleared_error hm hn hl hu hv hwe hze (clear k).2.2.1
    have rat : (Nat.dist (m k * U k) (n k * V k) : ℚ) / (max (m k * U k) (n k * V k) : ℕ) ≤
        C / logBandCutoff degree (logY k) (band + 1) := by
      simpa only [cast_dist_eq_abs, Nat.cast_mul, Nat.cast_max] using cleared.trans herror
    simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr rat
  have equality := eventually_equal_of_logBand estimate Kpos (by exact_mod_cast Cpos) logY logLarge
    U V m n smoothAndPos coefficients heights relative
  filter_upwards [equality, smooth] with k he hs
  have heq : (m k : ℚ) * (U k : ℚ) = (n k : ℚ) * (V k : ℚ) := by exact_mod_cast he
  have vm : (m k : ℚ) ≠ 0 := by exact_mod_cast (clear k).1.ne'
  have vV : (V k : ℚ) ≠ 0 := by exact_mod_cast hs.2.1.ne'
  apply (div_eq_div_iff vV (positiveZ k).ne').mpr
  apply mul_left_cancel₀ vm
  calc
    _ = ((m k : ℚ) * (U k : ℚ)) * sumCoefficient (z k) := by ring1
    _ = ((n k : ℚ) * (V k : ℚ)) * sumCoefficient (z k) := by rw [heq]
    _ = (V k : ℚ) * ((n k : ℚ) * sumCoefficient (z k)) := by ring1
    _ = (V k : ℚ) * ((m k : ℚ) * sumCoefficient (w k)) := by rw [(clear k).2.2.1]
    _ = _ := by ring1

end A117339Word

end

-- oeis-a117339-logarithmic-alignment
section

/-!
# Finite prefix cuts for the polynomial logarithm estimate

The lower cutoff bounds every retained divisor, and the upper cutoff is
passed by the omitted divisors and by any polynomially large anchor.
-/

namespace A117339Windows

open A117339Scales Filter
open scoped Topology

/-- Choose a fixed mask and a fixed band on a subsequence. The upper
cutoff lies below every prescribed positive power of the large scale,
and a divisor fixed on a tail stays outside the omitted columns. -/
theorem logBand_prefix_plan (q : ℕ → ℕ → ℕ) (Y d : ℕ → ℕ) (len degree power : ℕ)
    (large : Tendsto Y atTop atTop)
    (fixed : ∀ h, d h ≠ 0 → ∃ K, ∀ k ≥ K, q k h = d h) :
    ∃ (m : Fin (len + 1)) (f : ℕ → ℕ) (cut : ℕ → Bool), StrictMono f ∧
      (∀ h, cut h = true → d h = 0) ∧
      (∀ k, logBandCutoff degree (Real.log (Y (f k))) ((m : ℕ) + 1) ^ power < Y (f k)) ∧
      ∀ k h, h < len →
        (cut h = true → logBandCutoff degree (Real.log (Y (f k))) ((m : ℕ) + 1) ≤ q (f k) h) ∧
        (cut h = false → q (f k) h ≤ logBandCutoff degree (Real.log (Y (f k))) m) := by
  obtain ⟨m, g, cut, mono, outside, bands⟩ := exists_separated_prefix_cut q
    (fun k => logBandCutoff degree (Real.log (Y k))) len
    (fun k => logBandCutoff_monotone degree (Real.log (Y k)))
  let high (k : ℕ) := logBandCutoff degree (Real.log (Y k)) ((m : ℕ) + 1)
  have below : ∀ᶠ k in atTop, high k ^ power < Y k := by
    filter_upwards [logBandCutoff_succ_pow_eventually_le degree ((m : ℕ) + 1) (power + 1) Y large]
      with k hk
    have qPos : 0 < high k := logBandCutoff_pos degree ((m : ℕ) + 1) (Real.log (Y k))
    exact ((Nat.pow_le_pow_left (Nat.le_succ (high k)) power).trans_lt
      (Nat.pow_lt_pow_right (by omega : 1 < high k + 1) (Nat.lt_succ_self power))).trans_le hk
  have logLarge : Tendsto (fun k => Real.log (Y k)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp large)
  have rises (B : ℕ) : ∀ᶠ k in atTop, B < high k := by
    by_cases zero : B = 0
    · exact Eventually.of_forall (fun k => by
        simpa only [zero, high] using logBandCutoff_pos degree ((m : ℕ) + 1) (Real.log (Y k)))
    · have threshold := logLarge.eventually (logBandCutoff_eventually_dominates degree m 0 0 0 (Real.log B))
      filter_upwards [threshold] with k hk
      have hp : (0 : ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero zero
      have hq : (0 : ℝ) < high k := by
        change (0 : ℝ) < (logBandCutoff degree (Real.log (Y k)) ((m : ℕ) + 1) : ℝ)
        exact_mod_cast logBandCutoff_pos degree ((m : ℕ) + 1) (Real.log (Y k))
      have logs : Real.log B < Real.log (high k) := by simpa only [zero_mul, zero_add] using hk
      exact_mod_cast (Real.log_lt_log_iff hp hq).mp logs
  have valid (h : ℕ) (dropped : cut h = true) : d h = 0 := by
    by_contra nonzero
    have inside : h < len := by
      by_contra! beyond
      rw [outside h beyond] at dropped
      contradiction
    obtain ⟨K, hK⟩ := fixed h nonzero
    obtain ⟨M, hM⟩ := eventually_atTop.mp (rises (d h))
    let k := max K M
    have later := index_le_of_strictMono mono k
    have highFixed := hM (g k) ((le_max_right ..).trans later)
    have dEq := hK (g k) ((le_max_left ..).trans later)
    have upper := (bands k h inside).1 dropped
    rw [dEq] at upper
    exact highFixed.not_ge upper
  obtain ⟨N, hN⟩ := eventually_atTop.mp below
  let f (k : ℕ) := g (N + k)
  have grows : StrictMono f := fun _ _ order => mono (Nat.add_lt_add_left order N)
  refine ⟨m, f, cut, grows, valid, fun k => hN (f k) ?_, fun k h hi => bands (N + k) h hi⟩
  exact (Nat.le_add_right ..).trans (index_le_of_strictMono mono (N + k))

end A117339Windows

namespace A117339Word

open A117339Scales A117339Separation Filter
open scoped Topology

private theorem retained_entries_le {q : ℕ → ℕ} {cut : ℕ → Bool} {l Q : ℕ}
    (small : ∀ h < l, cut h = false → q h ≤ Q) (d : ℕ) (member : d ∈ retainedPrefix q cut l) : d ≤ Q := by
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp member
  cases flag : cut h
  · simpa only [flag, Bool.false_eq_true, if_false] using small h (List.mem_range.mp hh) flag
  · simp

/-- The omitted updates in a finite recurrence prefix are small enough
for exact alignment when their divisors exceed the upper cutoff. -/
theorem eventually_align_tagged_of_logBands {K : ℝ} {degree band exponent C : ℕ}
    (estimate : PolynomialLogEstimate K degree) (Kpos : 0 < K) (Cpos : 0 < C)
    (x divisor : ℕ → ℕ → ℕ) (cut : ℕ → Bool) (i j : ℕ) (Y : ℕ → ℕ) (large : Tendsto Y atTop atTop)
    (positiveI : ∀ k, 0 < sumCoefficient (retainedPrefix (divisor k) cut i))
    (positiveJ : ∀ k, 0 < sumCoefficient (retainedPrefix (divisor k) cut j))
    (smooth : ∀ᶠ k in atTop, Smooth (x k i + x k (i + 1)) ∧ Smooth (x k j + x k (j + 1)))
    (size : ∀ᶠ k in atTop,
      x k i + x k (i + 1) ≤ Y k ^ exponent ∧ x k j + x k (j + 1) ≤ Y k ^ exponent)
    (retained : ∀ k h, h < max i j → cut h = false → divisor k h ≤ logBandCutoff degree (Real.log (Y k)) band)
    (recurrence : ∀ k h, h < max i j →
      0 < divisor k h ∧ divisor k h * x k (h + 2) = x k h + x k (h + 1))
    (windows : ∀ k, ∃ H L : ℚ,
      0 ≤ H ∧ 0 < L ∧ H ≤ (C : ℚ) * L ∧
      (x k 1 : ℚ) ≤ H / (logBandCutoff degree (Real.log (Y k)) (band + 1) : ℕ) ∧
      L ≤ (x k i : ℚ) + (x k (i + 1) : ℚ) ∧ L ≤ (x k j : ℚ) + (x k (j + 1) : ℚ) ∧
      (∀ h < max i j, (x k h : ℚ) + (x k (h + 1) : ℚ) ≤ H) ∧
      (∀ h < max i j, cut h = true → logBandCutoff degree (Real.log (Y k)) (band + 1) ≤ divisor k h)) :
    ∀ᶠ k in atTop,
      ((x k i + x k (i + 1) : ℕ) : ℚ) / ((x k j + x k (j + 1) : ℕ) : ℚ) =
        sumCoefficient (retainedPrefix (divisor k) cut i) / sumCoefficient (retainedPrefix (divisor k) cut j) := by
  let n := max i j
  let C' : ℚ := (2 : ℚ) ^ (n + 2) * C
  refine eventually_align_words_of_logBands (band := band) estimate Kpos (C := C') (by positivity) Y
    (fun k => x k i + x k (i + 1)) (fun k => x k j + x k (j + 1)) large
    (fun k => retainedPrefix (divisor k) cut i) (fun k => retainedPrefix (divisor k) cut j)
    (fun k => (x k 0 : ℚ)) positiveI positiveJ
    (lenW := i) (lenZ := j) (fun _ => by simp [retainedPrefix, prefixWord])
    (fun _ => by simp [retainedPrefix, prefixWord]) ?_ smooth size ?_
  · refine Eventually.of_forall fun k d member => ?_
    have bounded (l : ℕ) (hl : l ≤ n) (hd : d ∈ retainedPrefix (divisor k) cut l) :
        d ≤ logBandCutoff degree (Real.log (Y k)) band :=
      retained_entries_le (fun h hh => retained k h (hh.trans_le hl)) d hd
    exact member.elim (bounded i (le_max_left _ _)) (bounded j (le_max_right _ _))
  · refine Eventually.of_forall fun k => ?_
    obtain ⟨H, L, hH, hL, major, start, lowI, lowJ, upper, omitted⟩ := windows k
    let Q := logBandCutoff degree (Real.log (Y k)) (band + 1)
    have Qp : 0 < (Q : ℚ) := by
      dsimp [Q]
      exact_mod_cast logBandCutoff_pos degree (band + 1) (Real.log (Y k))
    let bound := (2 : ℚ) ^ (n + 1) * (H / Q)
    have err (l : ℕ) (leN : l ≤ n) :
        |((x k l + x k (l + 1) : ℕ) : ℚ) -
          (x k 0 : ℚ) * sumCoefficient (retainedPrefix (divisor k) cut l)| ≤ bound := by
      rw [Nat.cast_add]
      have raw := sum_error_of_word_prefix (x k) (divisor k) cut l hH Qp start
        (fun h hh => recurrence k h (hh.trans_le leN))
        (fun h hh => upper h (hh.trans_le leN))
        (fun h hh hc => by exact_mod_cast omitted h (hh.trans_le leN) hc)
      exact raw.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by decide : (1 : ℚ) ≤ 2) (Nat.succ_le_succ leN))
        (div_nonneg hH Qp.le))
    refine ⟨L, bound, hL, by simpa only [Nat.cast_add] using lowI, by simpa only [Nat.cast_add] using lowJ,
      err i (le_max_left _ _), err j (le_max_right _ _), ?_⟩
    apply (div_le_div_iff₀ hL Qp).mpr
    have identity : 2 * bound * (Q : ℚ) = (2 : ℚ) ^ (n + 2) * H := by
      dsimp only [bound]
      rw [pow_succ]
      field_simp
      ring1
    rw [identity]
    simpa only [C', mul_assoc] using mul_le_mul_of_nonneg_left major (by positivity : (0 : ℚ) ≤ 2 ^ (n + 2))

/-- After the first alignment, use the old word to obtain bounded
representatives of the exact smooth ratio before cutting a further band. -/
theorem preserve_aligned_ratio_of_logBands {K : ℝ} {degree band : ℕ}
    (estimate : PolynomialLogEstimate K degree) (Kpos : 0 < K)
    (divisor : ℕ → ℕ → ℕ) (cut : ℕ → Bool) (i j : ℕ) (Y U V : ℕ → ℕ) (large : Tendsto Y atTop atTop)
    {lower : ℚ} (lowerPos : 0 < lower)
    (positiveI : ∀ k, 0 < sumCoefficient (retainedPrefix (divisor k) cut i))
    (positiveJ : ∀ k, 0 < sumCoefficient (retainedPrefix (divisor k) cut j))
    (smooth : ∀ᶠ k in atTop, Smooth (U k) ∧ Smooth (V k))
    (previous : ∀ᶠ k in atTop, (U k : ℚ) / (V k : ℚ) =
      sumCoefficient (prefixWord (divisor k) i) / sumCoefficient (prefixWord (divisor k) j))
    (oldLower : ∀ k, lower ≤ sumCoefficient (prefixWord (divisor k) i) ∧
      lower ≤ sumCoefficient (prefixWord (divisor k) j))
    (oldBounds : ∀ k h, h < max i j → divisor k h ≤ Y k)
    (retained : ∀ k h, h < max i j → cut h = false → divisor k h ≤ logBandCutoff degree (Real.log (Y k)) band)
    (omitted : ∀ k h, h < max i j → cut h = true → logBandCutoff degree (Real.log (Y k)) (band + 1) ≤ divisor k h) :
    ∀ᶠ k in atTop, (U k : ℚ) / (V k : ℚ) =
      sumCoefficient (retainedPrefix (divisor k) cut i) / sumCoefficient (retainedPrefix (divisor k) cut j) := by
  classical
  let oldI (k : ℕ) := prefixWord (divisor k) i
  let oldJ (k : ℕ) := prefixWord (divisor k) j
  let bound (k : ℕ) := coefficientBound (oldI k) * coefficientBound (oldJ k)
  let P (k : ℕ) := (Smooth (U k) ∧ Smooth (V k)) ∧
    (U k : ℚ) / (V k : ℚ) = sumCoefficient (oldI k) / sumCoefficient (oldJ k)
  have reduced (k : ℕ) : ∃ u v : ℕ, P k → Smooth u ∧ Smooth v ∧ u ≤ bound k ∧ v ≤ bound k ∧
      (u : ℚ) / (v : ℚ) = (U k : ℚ) / (V k : ℚ) := by
    by_cases hk : P k
    · obtain ⟨u, v, hu, hv, bu, bv, ratio⟩ := reduced_ratio_of_word hk.1.1 hk.1.2
        (lowerPos.trans_le (oldLower k).1) (lowerPos.trans_le (oldLower k).2) hk.2
      exact ⟨u, v, fun _ => ⟨hu, hv, bu, bv, ratio⟩⟩
    · exact ⟨1, 1, fun h => (hk h).elim⟩
  choose u v spec using reduced
  have onTail : ∀ᶠ k in atTop, P k := smooth.and previous
  have repSmooth : ∀ᶠ k in atTop, Smooth (u k) ∧ Smooth (v k) := by
    filter_upwards [onTail] with k hk
    exact ⟨(spec k hk).1, (spec k hk).2.1⟩
  have size : ∀ᶠ k in atTop, u k ≤ Y k ^ (2 * i + 2 * j) ∧ v k ≤ Y k ^ (2 * i + 2 * j) := by
    filter_upwards [onTail, large.eventually_ge_atTop 2] with k hk ybig
    have coeff (m : ℕ) (hm : m ≤ max i j) : coefficientBound (prefixWord (divisor k) m) ≤ Y k ^ (2 * m) := by
      have entry (d : ℕ) (hd : d ∈ prefixWord (divisor k) m) : d ≤ Y k := by
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hd
        exact oldBounds k h ((List.mem_range.mp hh).trans_le hm)
      simpa only [prefixWord, List.length_map, List.length_range] using
        coefficientBound_le_scale_power (prefixWord (divisor k) m) ybig entry
    have both : bound k ≤ Y k ^ (2 * i + 2 * j) := by
      rw [pow_add]
      exact Nat.mul_le_mul (coeff i (le_max_left _ _)) (coeff j (le_max_right _ _))
    exact ⟨(spec k hk).2.2.1.trans both, (spec k hk).2.2.2.1.trans both⟩
  let B (k : ℕ) := (v k : ℚ) / sumCoefficient (oldJ k)
  let n := max i j
  let C : ℚ := (2 : ℚ) ^ (n + 2) * (2 : ℚ) ^ n / lower
  have align := eventually_align_words_of_logBands (band := band) estimate Kpos (C := C) (by positivity)
    Y u v large (fun k => retainedPrefix (divisor k) cut i) (fun k => retainedPrefix (divisor k) cut j)
    B positiveI positiveJ (lenW := i) (lenZ := j) (fun _ => by simp [retainedPrefix, prefixWord])
    (fun _ => by simp [retainedPrefix, prefixWord]) ?_ repSmooth size ?_
  · filter_upwards [align, onTail] with k ha hk
    exact (spec k hk).2.2.2.2.symm.trans ha
  · exact Eventually.of_forall fun k d member => member.elim
      (retained_entries_le (fun h hh => retained k h (hh.trans_le (le_max_left _ _))) d)
      (retained_entries_le (fun h hh => retained k h (hh.trans_le (le_max_right _ _))) d)
  · filter_upwards [onTail] with k hk
    let Q : ℚ := logBandCutoff degree (Real.log (Y k)) (band + 1)
    have Qpos : 0 < Q := by
      dsimp [Q]
      exact_mod_cast logBandCutoff_pos degree (band + 1) (Real.log (Y k))
    let t : ℚ := (2 : ℚ) ^ (n + 1) * ((2 : ℚ) ^ n / Q)
    have vPos : (0 : ℚ) < v k := by exact_mod_cast (spec k hk).2.1.1
    have oldJPos : 0 < sumCoefficient (oldJ k) := lowerPos.trans_le (oldLower k).2
    have Bpos : 0 < B k := div_pos vPos oldJPos
    have eqV : B k * sumCoefficient (oldJ k) = v k := div_mul_cancel₀ _ oldJPos.ne'
    have eqU : B k * sumCoefficient (oldI k) = u k := by
      have ratio := (spec k hk).2.2.2.2.trans hk.2
      have cross := (div_eq_div_iff vPos.ne' oldJPos.ne').mp ratio
      dsimp only [B]
      rw [div_mul_eq_mul_div₀, mul_comm (v k : ℚ), ← cross, mul_div_cancel_right₀ _ oldJPos.ne']
    have err (l : ℕ) (hl : l ≤ n) :
        |sumCoefficient (prefixWord (divisor k) l) - sumCoefficient (retainedPrefix (divisor k) cut l)| ≤ t := by
      have raw := cut_error_prefix_coefficient (divisor k) cut l Qpos
        (fun h hh drop => by
          dsimp only [Q]
          exact_mod_cast omitted k h (hh.trans_le hl) drop)
      exact raw.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hl))
        (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hl) Qpos.le)
        (by positivity) (by positivity))
    refine ⟨B k * lower, B k * t, mul_pos Bpos lowerPos, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← eqU]
      exact mul_le_mul_of_nonneg_left (oldLower k).1 Bpos.le
    · rw [← eqV]
      exact mul_le_mul_of_nonneg_left (oldLower k).2 Bpos.le
    · rw [← eqU, ← mul_sub, abs_mul, abs_of_nonneg Bpos.le]
      exact mul_le_mul_of_nonneg_left (err i (le_max_left _ _)) Bpos.le
    · rw [← eqV, ← mul_sub, abs_mul, abs_of_nonneg Bpos.le]
      exact mul_le_mul_of_nonneg_left (err j (le_max_right _ _)) Bpos.le
    · change 2 * (B k * t) / (B k * lower) ≤ C / Q
      rw [mul_left_comm (2 : ℚ), mul_div_mul_left _ _ Bpos.ne']
      apply le_of_eq
      dsimp only [C, t]
      rw [pow_succ]
      ring1

end A117339Word

namespace A117339Windows

open A117339Scales A117339Separation A117339Word A117339Spacing A117339Bounded
open OMA.S_oeis_a117339 Filter
open scoped Topology

private theorem tendsto_of_escapes {Y : ℕ → ℕ} (large : Escapes Y) : Tendsto Y atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := large B
  exact eventually_atTop.mpr ⟨N, fun k hk => (hN k hk).le⟩

private theorem logBand_word_positive {q : ℕ → ℕ → ℕ} {d : ℕ → ℕ} {cut : ℕ → Bool} {len : ℕ}
    (columns : ∀ h, DivisorLimit (fun k => q k h) (d h)) (valid : ∀ h, cut h = true → d h = 0)
    {ε : ℚ} (εpos : 0 < ε) (lower : ∀ h ≤ len, ε ≤ comparisonTerm d h + comparisonTerm d (h + 1)) :
    ∃ N, ∀ k ≥ N, ∀ h ≤ len, 0 < sumCoefficient (retainedPrefix (q k) cut h) := by
  obtain ⟨N, hN⟩ := sumCoefficient_eventually_lower_bound q d (fun _ => cut) columns
    (fun _ h hc => valid h hc) (len + 1) εpos (fun h hh => lower h (by omega))
  exact ⟨N, fun k hk h hh => (div_pos εpos (by norm_num : (0 : ℚ) < 2)).trans_le
    (hN k hk h (Nat.lt_succ_of_le hh))⟩

/-- The first prefix alignment using the polynomial logarithmic estimate.
The anchor divisor is already polynomially large and is omitted regardless
of which separated band is selected. -/
theorem first_alignment_of_logBands {K : ℝ} {degree : ℕ}
    (estimate : PolynomialLogEstimate K degree) (Kpos : 0 < K)
    {a b r : ℕ} {start : ℕ → ℕ} (windows : FutureWindows a b start) (ha : 0 < a) (hb : 0 < b)
    (anchor : PolynomiallyLarge (fun k => orbitDivisor a b (start k + r)) (fun k => height a b (start k)))
    (d : ℕ → ℕ) (columns : ∀ h, DivisorLimit (fun k => windowDivisor a b r start k h) (d h))
    (len : ℕ) {ε : ℚ} (εpos : 0 < ε)
    (lower : ∀ h ≤ len, ε ≤ comparisonTerm d h + comparisonTerm d (h + 1)) :
    ∃ (f : ℕ → ℕ) (cut : ℕ → Bool), StrictMono f ∧ (∀ h, cut h = true → d h = 0) ∧
      AlignedPrefix (fun k => windowSum a b r start (f k))
        (fun k => windowDivisor a b r start (f k)) cut (Marked a b r start) len := by
  let X (k : ℕ) := height a b (start k)
  let q := windowDivisor a b r start
  obtain ⟨p, anchorLarge⟩ := anchor
  have fixed (h : ℕ) (ordinary : d h ≠ 0) : ∃ N, ∀ k ≥ N, q k h = d h := by
    rcases columns h with ⟨zero, _⟩ | ⟨_, N, hN⟩
    · exact (ordinary zero).elim
    · exact ⟨N, hN⟩
  obtain ⟨band, g, cut, mono, valid, high, split⟩ :=
    logBand_prefix_plan q X d len degree (p + 1) (tendsto_of_escapes windows.divergent) fixed
  obtain ⟨N, wordPos⟩ := logBand_word_positive (fun h => (columns h).comp mono) valid εpos lower
  let f (k : ℕ) := g (N + k)
  have grows : StrictMono f := fun _ _ order => mono (Nat.add_lt_add_left order N)
  let t := windowTerm a b r (start ∘ f)
  let divisor := windowDivisor a b r (start ∘ f)
  let Y (k : ℕ) := X (f k)
  let Q (k : ℕ) := logBandCutoff degree (Real.log (Y k)) ((band : ℕ) + 1)
  let cap := 2 * 3220 ^ (r + 1 + len)
  let C := cap * 1610
  have Cpos : 0 < C := by dsimp [C, cap]; positivity
  have late : Tendsto Y atTop atTop := tendsto_of_escapes (windows.subseq grows).divergent
  have positive (k h : ℕ) (hh : h ≤ len) : 0 < sumCoefficient (retainedPrefix (divisor k) cut h) :=
    wordPos (N + k) (Nat.le_add_right ..) h hh
  have sumEq (k h : ℕ) : t k h + t k (h + 1) = orbitSum a b (start (f k) + (r + 1 + h)) := by
    simp only [t, windowTerm, orbitSum, Function.comp_apply, Nat.add_assoc]
  have sumBound (k h : ℕ) (hh : h ≤ r + 1 + len) : orbitSum a b (start (f k) + h) ≤ cap * Y k := by
    refine ((windows.bounds ha hb (f k) h).2).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_right (by decide : 0 < (3220 : ℕ)) hh))
  have upper (k h : ℕ) (hh : h ≤ len) : t k h + t k (h + 1) ≤ cap * Y k := by
    rw [sumEq]
    exact sumBound k _ (by omega)
  have low (k h : ℕ) : Y k ≤ 1610 * (t k h + t k (h + 1)) := by
    rw [sumEq]
    exact (windows.bounds ha hb (f k) (r + 1 + h)).1
  refine ⟨f, cut, grows, valid, ?_⟩
  intro i hi j hj markI markJ
  have pairSmooth (h : ℕ) (mark : Marked a b r start h) : ∀ᶠ k in atTop, Smooth (t k h + t k (h + 1)) := by
    obtain ⟨M, hM⟩ := mark.comp grows
    refine eventually_atTop.mpr ⟨M, fun k hk => ⟨?_, ?_⟩⟩
    · exact Nat.add_pos_left (positive_term a b _ ha hb) _
    · simpa only [sumEq, OrbitSmooth, Function.comp_apply] using hM k hk
  have size : ∀ᶠ k in atTop,
      t k i + t k (i + 1) ≤ Y k ^ 2 ∧ t k j + t k (j + 1) ≤ Y k ^ 2 := by
    filter_upwards [late.eventually_ge_atTop cap] with k big
    have capLe : cap * Y k ≤ Y k ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ big
    exact ⟨(upper k i hi).trans capLe, (upper k j hj).trans capLe⟩
  apply eventually_atTop.mp
  apply eventually_align_tagged_of_logBands (band := (band : ℕ)) estimate Kpos Cpos t divisor cut i j Y late
    (fun k => positive k i hi) (fun k => positive k j hj) ((pairSmooth i markI).and (pairSmooth j markJ)) size
  · intro k h hh kept
    exact (split (N + k) h (hh.trans_le (max_le hi hj))).2 kept
  · intro k h _
    simpa only [divisor, t, windowDivisor, windowTerm, orbitSum, Function.comp_apply, Nat.add_assoc] using
      (divisor_and_update a b (start (f k) + (r + 1 + h)) ha hb)
  · intro k
    let H : ℚ := (cap : ℚ) * Y k
    let L : ℚ := (Y k : ℚ) / 1610
    have qp : (0 : ℚ) < Q k := by
      change (0 : ℚ) < (logBandCutoff degree (Real.log (Y k)) ((band : ℕ) + 1) : ℚ)
      exact_mod_cast logBandCutoff_pos degree ((band : ℕ) + 1) (Real.log (Y k))
    have XY : 0 < Y k := (Nat.zero_le _).trans_lt (high (N + k))
    have Yp : (0 : ℚ) < Y k := by exact_mod_cast XY
    have low' (h : ℕ) : L ≤ (t k h : ℚ) + (t k (h + 1) : ℚ) := by
      apply (div_le_iff₀ (by decide : (0 : ℚ) < 1610)).mpr
      rw [mul_comm]
      exact_mod_cast low k h
    refine ⟨H, L, by dsimp [H]; positivity, div_pos Yp (by norm_num), ?_, ?_, low' i, low' j, ?_, ?_⟩
    · dsimp [H, L, C]
      push_cast
      rw [mul_assoc, mul_div_cancel₀ _ (by norm_num : (1610 : ℚ) ≠ 0)]
    · have anchor_ge : Q k ≤ orbitDivisor a b (start (f k) + r) := by
        by_contra! small
        have upperPow := Nat.pow_le_pow_left small.le (p + 1)
        exact ((anchorLarge (f k)).trans_le upperPow).not_gt (high (N + k))
      have init := (divisor_and_update a b (start (f k) + r) ha hb).2
      have initBound : Q k * t k 1 ≤ cap * Y k := calc
        _ ≤ orbitDivisor a b (start (f k) + r) * t k 1 := Nat.mul_le_mul_right _ anchor_ge
        _ = orbitSum a b (start (f k) + r) := by
          simpa only [t, windowTerm, Function.comp_apply, ← Nat.add_assoc] using init
        _ ≤ _ := sumBound k r (by omega)
      apply (le_div_iff₀ qp).mpr
      rw [mul_comm]
      dsimp only [H]
      exact_mod_cast initBound
    · intro h hh
      dsimp only [H]
      exact_mod_cast upper k h (hh.le.trans (max_le hi hj))
    · intro h hh dropped
      exact (split (N + k) h (hh.trans_le (max_le hi hj))).1 dropped

/-- A subsequent cut at the scale of the largest remaining divergent
divisor preserves the alignment and removes at least one more column. -/
theorem refinement_pass_of_logBands {K : ℝ} {degree : ℕ}
    (estimate : PolynomialLogEstimate K degree) (Kpos : 0 < K)
    (q values : ℕ → ℕ → ℕ) (d : ℕ → ℕ) (old : ℕ → Bool) (mark : ℕ → Prop) (len : ℕ)
    {ε : ℚ} (εpos : 0 < ε) (lower : ∀ j ≤ len, ε ≤ comparisonTerm d j + comparisonTerm d (j + 1))
    (columns : ∀ h, DivisorLimit (fun k => q k h) (d h))
    (oldZero : ∀ h, old h = true → d h = 0) (uncut : ∃ h < len, old h = false ∧ d h = 0)
    (smooth : ∀ j ≤ len, mark j → ∃ N, ∀ k ≥ N, Smooth (values k j))
    (previous : AlignedPrefix values q old mark len) :
    ∃ (f : ℕ → ℕ) (cut : ℕ → Bool), StrictMono f ∧
      (∀ h, old h = true → cut h = true) ∧ (∃ h < len, old h = false ∧ cut h = true) ∧
      (∀ h, cut h = true → d h = 0) ∧ AlignedPrefix (fun k => values (f k)) (fun k => q (f k)) cut mark len := by
  obtain ⟨Y, large, attained, maximum⟩ := remaining_maximum q d old len columns uncut
  obtain ⟨M, oldBound⟩ := old_prefix_bounded q d old len Y columns large maximum
  let oldQ := maskedDivisor q (fun _ => old)
  have fixed (h : ℕ) (nonzero : d h ≠ 0) : ∃ N, ∀ k ≥ N, oldQ k h = d h := by
    have kept : old h = false := by
      cases ho : old h
      · rfl
      · exact (nonzero (oldZero h ho)).elim
    rcases columns h with ⟨zero, _⟩ | ⟨_, N, hN⟩
    · exact (nonzero zero).elim
    · exact ⟨N, fun k hk => by simpa only [oldQ, maskedDivisor, kept, Bool.false_eq_true, if_false] using hN k hk⟩
  obtain ⟨band, g, extra, mono, validExtra, high, bands⟩ := logBand_prefix_plan oldQ Y d len degree 1
    (tendsto_of_escapes large) fixed
  have progress : ∃ h < len, old h = false ∧ extra h = true := by
    obtain ⟨h, hh, ⟨notOld, _⟩, maximumEq⟩ := attained (g 0)
    refine ⟨h, hh, notOld, ?_⟩
    cases he : extra h with
    | true => rfl
    | false =>
      have v : oldQ (g 0) h = Y (g 0) := by
        simpa only [oldQ, maskedDivisor, notOld, Bool.false_eq_true, if_false] using maximumEq.symm
      have low := (bands 0 h hh).2 he
      have hhigh : logBandCutoff degree (Real.log (Y (g 0))) ((band : ℕ) + 1) < Y (g 0) := by
        simpa only [pow_one] using high 0
      have below := (logBandCutoff_monotone degree (Real.log (Y (g 0))) (Nat.le_succ (band : ℕ))).trans_lt hhigh
      exact ((v ▸ low).not_gt below).elim
  let cut (h : ℕ) := old h || extra h
  have valid (h : ℕ) (drop : cut h = true) : d h = 0 := by
    rcases Bool.or_eq_true_iff.mp drop with oldDrop | extraDrop
    · exact oldZero h oldDrop
    · exact validExtra h extraDrop
  obtain ⟨N, newPos⟩ := logBand_word_positive (fun h => (columns h).comp mono) valid εpos lower
  obtain ⟨L, oldLower⟩ := sumCoefficient_eventually_lower_bound q d (fun _ => old) columns
    (fun _ h hc => oldZero h hc) (len + 1) εpos (fun h hh => lower h (by omega))
  let after := max N (max L M)
  let f (k : ℕ) := g (after + k)
  have grows : StrictMono f := fun _ _ order => mono (Nat.add_lt_add_left order after)
  have tail (k : ℕ) : after ≤ f k := (Nat.le_add_right ..).trans (index_le_of_strictMono mono (after + k))
  let divisor (k : ℕ) := oldQ (f k)
  let scale (k : ℕ) := Y (f k)
  have large' : Tendsto scale atTop atTop := by
    exact (tendsto_of_escapes large).comp grows.tendsto_atTop
  have newPos' (k h : ℕ) (hh : h ≤ len) : 0 < sumCoefficient (retainedPrefix (divisor k) extra h) := by
    change 0 < sumCoefficient (retainedPrefix (fun l => if old l then 0 else q (f k) l) extra h)
    rw [retainedPrefix_or]
    exact newPos (after + k) ((le_max_left ..).trans (Nat.le_add_right ..)) h hh
  obtain ⟨h, hh, notOld, newDrop⟩ := progress
  refine ⟨f, cut, grows, fun l hl => by simp [cut, hl],
    ⟨h, hh, notOld, by simp [cut, newDrop]⟩, valid, ?_⟩
  intro i hi j hj mi mj
  obtain ⟨SI, hSI⟩ := smooth i hi mi
  obtain ⟨SJ, hSJ⟩ := smooth j hj mj
  obtain ⟨A, hA⟩ := previous i hi j hj mi mj
  have smooth' : ∀ᶠ k in atTop, Smooth (values (f k) i) ∧ Smooth (values (f k) j) := by
    refine eventually_atTop.mpr ⟨max SI SJ, fun k hk => ?_⟩
    have hf := hk.trans (index_le_of_strictMono grows k)
    exact ⟨hSI _ ((le_max_left ..).trans hf), hSJ _ ((le_max_right ..).trans hf)⟩
  have previous' : ∀ᶠ k in atTop, (values (f k) i : ℚ) / (values (f k) j : ℚ) =
      sumCoefficient (prefixWord (divisor k) i) / sumCoefficient (prefixWord (divisor k) j) := by
    refine eventually_atTop.mpr ⟨A, fun k hk => ?_⟩
    exact hA (f k) (hk.trans (index_le_of_strictMono grows k))
  have oldLow (k l : ℕ) (hl : l ≤ len) : ε / 2 ≤ sumCoefficient (prefixWord (divisor k) l) :=
    oldLower (f k) (((le_max_left ..).trans (le_max_right ..)).trans (tail k)) l (Nat.lt_succ_of_le hl)
  have aligned := preserve_aligned_ratio_of_logBands (band := (band : ℕ)) estimate Kpos divisor extra i j scale
    (fun k => values (f k) i) (fun k => values (f k) j) large' (div_pos εpos (by norm_num))
    (fun k => newPos' k i hi) (fun k => newPos' k j hj) smooth' previous'
    (fun k => ⟨oldLow k i hi, oldLow k j hj⟩)
    (fun k l hl => oldBound (f k) (((le_max_right ..).trans (le_max_right ..)).trans (tail k)) l
      (hl.trans_le (max_le hi hj)))
    (fun k l hl kept => (bands (after + k) l (hl.trans_le (max_le hi hj))).2 kept)
    (fun k l hl drop => (bands (after + k) l (hl.trans_le (max_le hi hj))).1 drop)
  apply eventually_atTop.mp
  filter_upwards [aligned] with k hk
  simpa only [show divisor k = fun l => if old l then 0 else q (f k) l from rfl, retainedPrefix_or] using hk

/-- All divergent columns in a fixed prefix can be omitted in finitely
many separated cuts. -/
theorem exact_alignment_on_prefix_of_logBands {K : ℝ} {degree : ℕ}
    (estimate : PolynomialLogEstimate K degree) (Kpos : 0 < K)
    {a b r : ℕ} {start : ℕ → ℕ} (windows : FutureWindows a b start) (ha : 0 < a) (hb : 0 < b)
    (anchor : PolynomiallyLarge (fun k => orbitDivisor a b (start k + r)) (fun k => height a b (start k)))
    (d : ℕ → ℕ) (columns : ∀ h, DivisorLimit (fun k => windowDivisor a b r start k h) (d h))
    (len : ℕ) {ε : ℚ} (εpos : 0 < ε)
    (lower : ∀ h ≤ len, ε ≤ comparisonTerm d h + comparisonTerm d (h + 1)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ExactPrefixAlignment (fun k => windowSum a b r start (f k)) d (Marked a b r start) len := by
  let values := windowSum a b r start
  let divisor := windowDivisor a b r start
  let mark := Marked a b r start
  let Invariant (f : ℕ → ℕ) (cut : ℕ → Bool) :=
    AlignedPrefix (fun k => values (f k)) (fun k => divisor (f k)) cut mark len
  have base : ∃ f cut, StrictMono f ∧ (∀ h, cut h = true → d h = 0) ∧ Invariant f cut :=
    first_alignment_of_logBands estimate Kpos windows ha hb anchor d columns len εpos lower
  have advance (f : ℕ → ℕ) (cut : ℕ → Bool) (hf : StrictMono f)
      (valid : ∀ h, cut h = true → d h = 0) (aligned : Invariant f cut)
      (uncut : ∃ h < len, cut h = false ∧ d h = 0) :
      ∃ g next, StrictMono g ∧ (∀ h, next h = true → d h = 0) ∧
        (∀ h < len, cut h = true → next h = true) ∧
        (∃ h < len, cut h = false ∧ next h = true) ∧ Invariant (f ∘ g) next := by
    have smooth (h : ℕ) (_ : h ≤ len) (hm : mark h) : ∃ N, ∀ k ≥ N, Smooth (values (f k) h) := by
      obtain ⟨N, hN⟩ := Marked.comp hm hf
      exact ⟨N, fun k hk => ⟨Nat.add_pos_left (positive_term a b _ ha hb) _, hN k hk⟩⟩
    obtain ⟨g, next, hg, included, progress, newValid, newAlignment⟩ :=
      refinement_pass_of_logBands estimate Kpos (fun k => divisor (f k)) (fun k => values (f k)) d cut mark len
        εpos lower (fun h => (columns h).comp hf) valid uncut smooth aligned
    exact ⟨g, next, hg, newValid, fun h _ => included h, progress, newAlignment⟩
  obtain ⟨f, cut, hf, exactCuts, aligned⟩ := finish_finite_cut_refinement len d Invariant base advance
  exact ⟨f, hf, final_cut_gives_exact_ratios (fun k => values (f k)) (fun k => divisor (f k))
    d mark len cut (fun h => (columns h).comp hf) exactCuts aligned⟩

end A117339Windows

namespace A117339Conditional

open A117339Windows A117339Separation

/-- The exact target follows from the polynomial logarithm estimate via
separated prefix cuts, finite refinement, and diagonal selection. -/
theorem periodic_of_polynomial_logarithms (bound : PolynomialLogSmoothBound) :
    OMA.S_oeis_a117339.EventualPeriodicity := by
  obtain ⟨K, degree, Kpos, _, estimate⟩ := bound
  exact periodic_of_exact_window_alignment
    (exact_alignment_on_diagonal_of_prefix (exact_alignment_on_prefix_of_logBands estimate Kpos))

end A117339Conditional

end

-- oeis-a117339-prime-support
section

/-!
# Prime supports of smooth sums in stabilized windows

The support here consists of the primes whose exponents diverge along
the windows. Within one phase between resets, different smooth sums
have disjoint such supports.
-/

namespace A117339Windows

open A117339Separation A117339Spacing A117339EdgeBridge OMA.S_oeis_a117339

theorem smooth_eq_prime_powers {s : ℕ} (smooth : Smooth s) :
    s = 2 ^ s.factorization 2 * 3 ^ s.factorization 3 * 5 ^ s.factorization 5 := by
  have small : s.factorization.support ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    have pCount : s.primeFactorsList.count p ≠ 0 := by
      simpa only [Nat.primeFactorsList_count_eq] using Finsupp.mem_support_iff.mp hp
    have mem : p ∈ s.primeFactorsList := List.count_pos_iff.mp (Nat.pos_of_ne_zero pCount)
    have prime := Nat.prime_of_mem_primeFactorsList mem
    have upper := smooth.2 p mem
    have lower := prime.two_le
    have notFour : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ prime)
    have cases : p = 2 ∨ p = 3 ∨ p = 5 := by omega
    simpa using cases
  calc
    s = s.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self smooth.1.ne').symm
    _ = (∏ p ∈ ({2, 3, 5} : Finset ℕ), p ^ s.factorization p) :=
      s.factorization.prod_of_support_subset small (· ^ ·) (fun p _ => pow_zero p)
    _ = _ := by simp [Finset.prod_insert, Nat.mul_assoc]

open A117339Seeds

end A117339Windows

end

-- SmoothLogarithms
section

/-! Apply the rational logarithm estimate to the clearing coefficients. -/

namespace A117339Separation

open Finset A117339Windows RiemannMasullo.Baker

private def largePart (x : ℕ) : ℕ := (x.primeFactorsList.filter (fun p => decide (5 < p))).prod

private theorem largePart_dvd (x : ℕ) : largePart x ∣ x := by
  by_cases zero : x = 0
  · simp [zero]
  · have sub : (x.primeFactorsList.filter (fun p => decide (5 < p))).Sublist x.primeFactorsList := List.filter_sublist
    simpa only [largePart, Nat.prod_primeFactorsList zero] using sub.prod_dvd_prod

private theorem largePart_mul_smooth {m u : ℕ} (mp : 0 < m) (us : Smooth u) :
    largePart (m * u) = largePart m := by
  unfold largePart
  have perm := (Nat.perm_primeFactorsList_mul mp.ne' us.1.ne').filter (fun p => decide (5 < p))
  have empty : (u.primeFactorsList.filter (fun p => decide (5 < p))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    simp [not_lt_of_ge (us.2 p hp)]
  simpa only [List.filter_append, empty, List.append_nil] using perm.prod_eq

private theorem largePart_factorization_lt {x p : ℕ} (small : p ≤ 5) :
    (largePart x).factorization p = 0 := by
  have wanted := Nat.primeFactorsList_unique (n := largePart x) rfl
    (fun q h => Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp h).1)
  rw [← Nat.primeFactorsList_count_eq, ← List.Perm.count_eq wanted]
  apply List.count_eq_zero.mpr
  intro mem
  have := of_decide_eq_true (List.mem_filter.mp mem).2
  omega

private theorem log_decomposition {x : ℕ} (xp : 0 < x) :
    Real.log x = (x.factorization 2 : ℝ) * Real.log 2 + (x.factorization 3 : ℝ) * Real.log 3 +
      (x.factorization 5 : ℝ) * Real.log 5 + Real.log (largePart x) := by
  let sm := (x.primeFactorsList.filter (fun p => decide (p ≤ 5))).prod
  have primeS (p : ℕ) (hp : p ∈ x.primeFactorsList.filter (fun p => decide (p ≤ 5))) : p.Prime :=
    Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hp).1
  have perm := Nat.primeFactorsList_unique (n := sm) rfl primeS
  have mul : sm * largePart x = x := by
    have permutation := (List.filter_append_perm (fun p => decide (p ≤ 5)) x.primeFactorsList).prod_eq
    have complement : (fun p : ℕ => !decide (p ≤ 5)) = (fun p : ℕ => decide (5 < p)) := by
      funext p
      by_cases small : p ≤ 5
      · simp [small, Nat.not_lt_of_ge small]
      · simp [small, Nat.lt_of_not_ge small]
    have product : sm * largePart x = x.primeFactorsList.prod := by
      simpa only [largePart, sm, List.prod_append, complement] using permutation
    exact product.trans (Nat.prod_primeFactorsList xp.ne')
  have smooth : Smooth sm := by
    refine ⟨Nat.pos_of_dvd_of_pos ⟨largePart x, mul.symm⟩ xp, fun p hp => ?_⟩
    exact of_decide_eq_true (List.mem_filter.mp (perm.mem_iff.mpr hp)).2
  have same (p : ℕ) (hp : p ≤ 5) : sm.factorization p = x.factorization p := by
    rw [← Nat.primeFactorsList_count_eq, ← Nat.primeFactorsList_count_eq, ← List.Perm.count_eq perm]
    exact List.count_filter (show decide (p ≤ 5) = true from decide_eq_true hp)
  have eq : sm = 2 ^ x.factorization 2 * 3 ^ x.factorization 3 * 5 ^ x.factorization 5 := by
    rw [smooth_eq_prime_powers smooth, same 2 (by decide), same 3 (by decide), same 5 (by decide)]
  have largePos : 0 < largePart x := Nat.pos_of_dvd_of_pos (largePart_dvd x) xp
  have real : (x : ℝ) = (2 : ℝ) ^ x.factorization 2 * 3 ^ x.factorization 3 * 5 ^ x.factorization 5 * largePart x := by
    exact_mod_cast ((congrArg (· * largePart x) eq).symm.trans mul).symm
  conv_lhs => rw [real]
  rw [Real.log_mul (by positivity) (by exact_mod_cast largePos.ne'), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]

private theorem nat_log_ratio_abs {x y : ℕ} (xp : 0 < x) (yp : 0 < y) :
    |Real.log ((x : ℝ) / y)| = Real.log (((max x y : ℕ) : ℝ) / ((min x y : ℕ) : ℝ)) := by
  have xr : (0 : ℝ) < x := by exact_mod_cast xp
  have yr : (0 : ℝ) < y := by exact_mod_cast yp
  rcases le_total x y with xy | yx
  · have logs := Real.log_le_log xr (show (x : ℝ) ≤ y by exact_mod_cast xy)
    rw [max_eq_right xy, min_eq_left xy, Real.log_div xr.ne' yr.ne', Real.log_div yr.ne' xr.ne',
      abs_of_nonpos (sub_nonpos.mpr logs), neg_sub]
  · have logs := Real.log_le_log yr (show (y : ℝ) ≤ x by exact_mod_cast yx)
    rw [max_eq_left yx, min_eq_right yx, Real.log_div xr.ne' yr.ne', abs_of_nonneg (sub_nonneg.mpr logs)]

private theorem rational_log_height {x y : ℕ} (xp : 0 < x) (yp : 0 < y) (unequal : x ≠ y) :
    (1 : ℝ) / (max x y : ℕ) ≤ |Real.log ((x : ℝ) / y)| ∧
      |Real.log ((x : ℝ) / y)| ≤ Real.log (max x y : ℕ) := by
  rw [nat_log_ratio_abs xp yp]
  let H := max x y
  let L := min x y
  have lp : 0 < L := lt_min xp yp
  have hl : L + 1 ≤ H := by
    rcases lt_or_gt_of_ne unequal with h | h
    · exact Nat.succ_le_of_lt (by simpa [H, L, max_eq_right h.le, min_eq_left h.le] using h)
    · exact Nat.succ_le_of_lt (by simpa [H, L, max_eq_left h.le, min_eq_right h.le] using h)
  have Lp : (0 : ℝ) < L := by exact_mod_cast lp
  have Hp : (0 : ℝ) < H := by exact_mod_cast xp.trans_le (le_max_left x y)
  have hlog := Real.log_le_sub_one_of_pos (div_pos Lp Hp)
  rw [Real.log_div Lp.ne' Hp.ne'] at hlog
  have linear : (1 : ℝ) / H ≤ 1 - (L : ℝ) / H := by
    have hle : (1 : ℝ) ≤ H - (L : ℝ) := by
      have hl' : (L : ℝ) + 1 ≤ H := by exact_mod_cast hl
      linarith
    calc
      _ ≤ ((H : ℝ) - L) / H := div_le_div_of_nonneg_right hle Hp.le
      _ = _ := by rw [sub_div, div_self Hp.ne']
  change (1 : ℝ) / H ≤ Real.log ((H : ℝ) / L) ∧ Real.log ((H : ℝ) / L) ≤ Real.log H
  rw [Real.log_div Hp.ne' Lp.ne']
  exact ⟨by linarith only [hlog, linear], by linarith [Real.log_nonneg (by exact_mod_cast lp : (1 : ℝ) ≤ L)]⟩

private theorem padicValRat_prod {p : ℕ} [Fact p.Prime] (s : Finset ℕ) (f : ℕ → ℚ)
    (nonzero : ∀ r ∈ s, f r ≠ 0) :
    padicValRat p (∏ r ∈ s, f r) = ∑ r ∈ s, padicValRat p (f r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert r s absent ih =>
    have nr : f r ≠ 0 := nonzero r (mem_insert_self _ _)
    have ns (j : ℕ) (hj : j ∈ s) : f j ≠ 0 := nonzero j (mem_insert_of_mem hj)
    rw [prod_insert absent, sum_insert absent, padicValRat.mul nr (prod_ne_zero_iff.mpr ns), ih ns]

private theorem log_relation_valuation {p : ℕ} [Fact p.Prime] (s : Finset ℕ)
    (f : ℕ → ℚ) (c : ℕ → ℤ) (positive : ∀ r ∈ s, 0 < f r)
    (relation : ∑ r ∈ s, (c r : ℝ) * Real.log (f r) = 0) :
    ∑ r ∈ s, c r * padicValRat p (f r) = 0 := by
  have each (r : ℕ) (hr : r ∈ s) : (0 : ℝ) < (f r : ℝ) ^ c r :=
    zpow_pos (by exact_mod_cast positive r hr) _
  have pos : (0 : ℝ) < ∏ r ∈ s, (f r : ℝ) ^ c r := prod_pos each
  have logSum := Real.log_prod (fun r hr => (each r hr).ne')
  simp only [Real.log_zpow, relation] at logSum
  have prodOne : (∏ r ∈ s, (f r : ℝ) ^ c r) = 1 := by
    rw [← Real.exp_log pos, logSum, Real.exp_zero]
  have ratOne : (∏ r ∈ s, f r ^ c r) = 1 := by
    exact_mod_cast prodOne
  have values := padicValRat_prod (p := p) s (fun r => f r ^ c r) (fun r hr => zpow_ne_zero _ (positive r hr).ne')
  rw [ratOne, padicValRat.one] at values
  simpa only [padicValRat.zpow] using values.symm

private theorem padicValRat_large_ratio {p x y : ℕ} [Fact p.Prime] (small : p ≤ 5)
    (xp : 0 < largePart x) (yp : 0 < largePart y) :
    padicValRat p ((largePart x : ℚ) / largePart y) = 0 := by
  rw [padicValRat.div (by exact_mod_cast xp.ne') (by exact_mod_cast yp.ne')]
  simp only [padicValRat.of_nat, ← Nat.factorization_def _ (Fact.out : p.Prime),
    largePart_factorization_lt small, Nat.cast_zero, sub_zero]

private def smallPrime (r : ℕ) : ℕ := if r = 1 then 2 else if r = 2 then 3 else 5

private theorem smallPrime_prime (r : ℕ) : (smallPrime r).Prime := by
  unfold smallPrime
  split <;> try decide
  split <;> decide

private theorem smallPrime_bounds (r : ℕ) : 2 ≤ smallPrime r ∧ smallPrime r ≤ 5 := by
  unfold smallPrime
  split <;> try decide
  split <;> decide

private theorem smallPrime_injective {r t : ℕ} (hr : r ∈ Icc 1 3) (ht : t ∈ Icc 1 3)
    (same : smallPrime r = smallPrime t) : r = t := by
  obtain ⟨_, _⟩ := mem_Icc.mp hr
  obtain ⟨_, _⟩ := mem_Icc.mp ht
  interval_cases r <;> interval_cases t <;> simp [smallPrime] at *

private def formNumer (x r : ℕ) : ℕ := if r = 4 then largePart x else smallPrime r
private def formDenom (y r : ℕ) : ℕ := if r = 4 then largePart y else 1
private def formBase (x y r : ℕ) : ℚ := (formNumer x r : ℚ) / formDenom y r

private theorem form_independent {x y n : ℕ} (shape : n = 3 ∨ n = 4)
    (xp : 0 < largePart x) (yp : 0 < largePart y)
    (different : n = 4 → largePart x ≠ largePart y) (c : ℕ → ℤ)
    (relation : ∑ r ∈ Icc 1 n, (c r : ℝ) *
      Real.log ((formNumer x r : ℝ) / formDenom y r) = 0) : ∀ r ∈ Icc 1 n, c r = 0 := by
  let f := formBase x y
  have baseSmall (r : ℕ) (hr : r ≠ 4) : f r = (smallPrime r : ℚ) := by
    simp [f, formBase, formNumer, formDenom, hr]
  have baseBig : f 4 = (largePart x : ℚ) / largePart y := by simp [f, formBase, formNumer, formDenom]
  have positive (r : ℕ) (_ : r ∈ Icc 1 n) : 0 < f r := by
    by_cases eq : r = 4
    · rw [eq, baseBig]
      exact div_pos (by exact_mod_cast xp) (by exact_mod_cast yp)
    · rw [baseSmall r eq]
      exact_mod_cast (smallPrime_prime r).pos
  have rel : ∑ r ∈ Icc 1 n, (c r : ℝ) * Real.log (f r) = 0 := by
    simpa only [f, formBase, Rat.cast_div, Rat.cast_natCast] using relation
  have fixed (t : ℕ) (ht : t ∈ Icc 1 3) : c t = 0 := by
    let p := smallPrime t
    let _ : Fact p.Prime := ⟨smallPrime_prime t⟩
    have ht' : t ∈ Icc 1 n := by
      obtain ⟨tl, th⟩ := mem_Icc.mp ht
      exact mem_Icc.mpr ⟨tl, by omega⟩
    have enforce : ∑ r ∈ Icc 1 n, c r * padicValRat p (f r) = 0 :=
      log_relation_valuation (p := p) (Icc 1 n) f c positive rel
    have v (r : ℕ) (hr : r ∈ Icc 1 n) : padicValRat p (f r) = if r = t then 1 else 0 := by
      obtain ⟨rlo, rhi⟩ := mem_Icc.mp hr
      obtain ⟨tlo, thi⟩ := mem_Icc.mp ht
      by_cases eq : r = 4
      · rw [eq, baseBig, if_neg (by omega)]
        exact padicValRat_large_ratio (smallPrime_bounds t).2 xp yp
      · have hr' : r ∈ Icc 1 3 := mem_Icc.mpr ⟨rlo, by omega⟩
        rw [baseSmall r eq]
        by_cases same : r = t
        · subst r
          rw [if_pos rfl]
          exact padicValRat.self (smallPrime_prime t).one_lt
        · rw [if_neg same, padicValRat.of_nat]
          let _ : Fact (smallPrime r).Prime := ⟨smallPrime_prime r⟩
          have ne : p ≠ smallPrime r := fun he => same (smallPrime_injective hr' ht he.symm)
          rw [padicValNat_primes ne, Nat.cast_zero]
    calc
      c t = ∑ r ∈ Icc 1 n, (if r = t then c t else 0) := by simp [ht']
      _ = ∑ r ∈ Icc 1 n, c r * padicValRat p (f r) := by
        apply sum_congr rfl
        intro r hr
        rw [v r hr]
        split <;> simp_all
      _ = 0 := enforce
  intro r hr
  by_cases hr3 : r ∈ Icc 1 3
  · exact fixed r hr3
  · obtain ⟨rlo, rhi⟩ := mem_Icc.mp hr
    have rfour : r = 4 := by
      by_contra ne
      exact hr3 (mem_Icc.mpr ⟨rlo, by omega⟩)
    have nfour : n = 4 := by omega
    have isolate : ∑ j ∈ Icc 1 n, (c j : ℝ) * Real.log (f j) = (c r : ℝ) * Real.log (f r) := by
      apply sum_eq_single_of_mem r hr
      intro j hj ne
      obtain ⟨jlo, jhi⟩ := mem_Icc.mp hj
      simp [fixed j (mem_Icc.mpr ⟨jlo, by omega⟩)]
    have logNonzero : Real.log (f r) ≠ 0 := by
      rw [rfour, baseBig, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      have logHeight := (rational_log_height xp yp (different nfour)).1
      have positive : (0 : ℝ) < (1 : ℝ) / (max (largePart x) (largePart y) : ℕ) := by positivity
      exact abs_pos.mp (positive.trans_le logHeight)
    exact_mod_cast (mul_eq_zero.mp (isolate.symm.trans rel)).resolve_right logNonzero

private theorem form_height_inputs (s : Finset ℕ) (size : s.card ≤ 4) (lim : ℕ) (big : 5 ≤ lim)
    (num den : ℕ → ℕ) (data : ∀ r ∈ s, 0 < num r ∧ 0 < den r ∧ num r ≤ lim ∧ den r ≤ lim ∧ num r ≠ den r) :
    let A := Real.log lim
    (1 ≤ 20 * A) ∧
    (∀ r ∈ s, Real.exp (-(20 * A)) ≤ |Real.log ((num r : ℝ) / den r)|) ∧
    (∑ r ∈ s, |Real.log ((num r : ℝ) / den r)|) ≤ 20 * A ∧
    (∑ r ∈ s, Real.log (2 * (max (num r) (den r) : ℕ) ^ 3 : ℝ)) ≤ 20 * A := by
  let A := Real.log lim
  have lower5 : (1 : ℝ) / 5 ≤ Real.log 5 := by
    have h := (rational_log_height (x := 5) (y := 1) (by decide) (by decide) (by decide)).1
    simpa [abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5))] using h
  have log5le : Real.log 5 ≤ A := Real.log_le_log (by norm_num) (by exact_mod_cast big)
  have log2le : Real.log 2 ≤ A := Real.log_le_log (by norm_num)
    (by exact_mod_cast (show 2 ≤ lim by omega))
  have Ap : 0 < A := by linarith only [lower5, log5le]
  have smallLog (r : ℕ) (hr : r ∈ s) : |Real.log ((num r : ℝ) / den r)| ≤ A := by
    obtain ⟨np, dp, nl, dl, ne⟩ := data r hr
    have p : (0 : ℝ) < (max (num r) (den r) : ℕ) := by
      exact_mod_cast np.trans_le (le_max_left (num r) (den r))
    exact (rational_log_height np dp ne).2.trans (Real.log_le_log p (by exact_mod_cast max_le nl dl))
  have heightLog (r : ℕ) (hr : r ∈ s) : Real.log (2 * (max (num r) (den r) : ℕ) ^ 3 : ℝ) ≤ 4 * A := by
    obtain ⟨np, dp, nl, dl, ne⟩ := data r hr
    have p : (0 : ℝ) < (max (num r) (den r) : ℕ) := by
      exact_mod_cast np.trans_le (le_max_left (num r) (den r))
    have h := Real.log_le_log p (show (max (num r) (den r) : ℕ) ≤ (lim : ℝ) by exact_mod_cast max_le nl dl)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    change Real.log 2 + (3 : ℝ) * Real.log (max (num r) (den r) : ℕ) ≤ 4 * A
    linarith only [h, log2le]
  refine ⟨by linarith only [lower5, log5le], ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨np, dp, nl, dl, ne⟩ := data r hr
    have p : (0 : ℝ) < (max (num r) (den r) : ℕ) := by
      exact_mod_cast np.trans_le (le_max_left (num r) (den r))
    have h := Real.log_le_log p (show (max (num r) (den r) : ℕ) ≤ (lim : ℝ) by exact_mod_cast max_le nl dl)
    calc
      _ ≤ Real.exp (-Real.log (max (num r) (den r) : ℕ)) := Real.exp_le_exp.mpr (by linarith only [h, Ap])
      _ = (1 : ℝ) / (max (num r) (den r) : ℕ) := by rw [Real.exp_neg, Real.exp_log p, one_div]
      _ ≤ _ := (rational_log_height np dp ne).1
  · have h := sum_le_sum smallLog
    rw [sum_const, nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (size.trans (by decide : (4 : ℕ) ≤ 20))) Ap.le)
  · have h := sum_le_sum heightLog
    rw [sum_const, nsmul_eq_mul] at h
    have hr := mul_le_mul_of_nonneg_right (show (s.card : ℝ) ≤ 4 by exact_mod_cast size) (by positivity : 0 ≤ 4 * A)
    exact h.trans (hr.trans (by linarith only [Ap]))

private def formCoeffs (x y r : ℕ) : ℤ :=
  if r = 4 then 1 else (x.factorization (smallPrime r) : ℤ) - y.factorization (smallPrime r)

private theorem form_sum {x y n : ℕ} (xp : 0 < x) (yp : 0 < y) (shape : n = 3 ∨ n = 4)
    (same : n = 3 → largePart x = largePart y) :
    ∑ r ∈ Icc 1 n, (formCoeffs x y r : ℝ) * Real.log ((formNumer x r : ℝ) / formDenom y r) =
      Real.log ((x : ℝ) / y) := by
  have lx : 0 < largePart x := Nat.pos_of_dvd_of_pos (largePart_dvd x) xp
  have ly : 0 < largePart y := Nat.pos_of_dvd_of_pos (largePart_dvd y) yp
  rw [Real.log_div (by exact_mod_cast xp.ne') (by exact_mod_cast yp.ne'), log_decomposition xp, log_decomposition yp]
  rcases shape with rfl | rfl
  · rw [show Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide, same rfl]
    simp [formCoeffs, formNumer, formDenom, smallPrime, Finset.sum_insert]
    ring1
  · rw [show Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
    simp [formCoeffs, formNumer, formDenom, smallPrime, Finset.sum_insert,
      Real.log_div (show (largePart x : ℝ) ≠ 0 by exact_mod_cast lx.ne')
        (show (largePart y : ℝ) ≠ 0 by exact_mod_cast ly.ne')]
    ring1

private theorem factorization_le_log_height {x p Y : ℕ} (xp : 0 < x) (p2 : 2 ≤ p) (upper : x ≤ Y) :
    (x.factorization p : ℝ) ≤ Real.log Y / Real.log 2 := by
  have h : p ^ x.factorization p ≤ Y := (Nat.le_of_dvd xp (Nat.ordProj_dvd x p)).trans upper
  have ppos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have logPow := Real.log_le_log (pow_pos ppos (x.factorization p))
    (by exact_mod_cast h : (p : ℝ) ^ x.factorization p ≤ (Y : ℝ))
  rw [Real.log_pow] at logPow
  have castP : (2 : ℝ) ≤ p := by exact_mod_cast p2
  have logBase := Real.log_le_log (by norm_num : (0 : ℝ) < 2) castP
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    ((mul_le_mul_of_nonneg_left logBase (Nat.cast_nonneg _)).trans logPow)

private theorem smooth_log_bound_at_size (ranks : ℕ) (shape : ranks = 3 ∨ ranks = 4) :
    ∃ (K : ℝ) (degree : ℕ), 0 < K ∧ 0 < degree ∧ ∀ {u v m n : ℕ},
      Smooth u → Smooth v → 0 < m → 0 < n → m * u ≠ n * v →
      (ranks = 3 → largePart (m * u) = largePart (n * v)) →
      (ranks = 4 → largePart (m * u) ≠ largePart (n * v)) →
      let x := m * u
      let y := n * v
      let A := Real.log (max 5 (m * n) : ℕ)
      let Z := Real.log (max x y : ℕ)
      (-K * A ^ degree * (1 + Real.log (max 1 Z))) ≤
        Real.log (Real.log (((max x y : ℕ) : ℝ) / ((min x y : ℕ) : ℝ))) := by
  obtain ⟨K, degree, Kpos, degreePos, estimate⟩ := lowerBound_nonzero_rational_logs ranks (by omega)
  let J := (2 : ℝ) + 1 / Real.log 2
  have log2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have divLog : 0 < (1 : ℝ) / Real.log 2 := one_div_pos.mpr log2pos
  have Jbig : 1 ≤ J := by dsimp only [J]; linarith
  have Jpos : 0 < J := zero_lt_one.trans_le Jbig
  refine ⟨K * (20 : ℝ) ^ degree * J, degree, by positivity, degreePos, ?_⟩
  intro u v m n us vs mp np unequal same different
  let x := m * u
  let y := n * v
  let lim := max 5 (m * n)
  let A := Real.log lim
  let H := max x y
  let Z := Real.log H
  let B := (2 : ℝ) + Z / Real.log 2
  have xp : 0 < x := Nat.mul_pos mp us.1
  have yp : 0 < y := Nat.mul_pos np vs.1
  have hxp : 0 < largePart x := Nat.pos_of_dvd_of_pos (largePart_dvd x) xp
  have hyp : 0 < largePart y := Nat.pos_of_dvd_of_pos (largePart_dvd y) yp
  have lxb : largePart x ≤ lim := by
    rw [show largePart x = largePart m from largePart_mul_smooth mp us]
    exact (Nat.le_of_dvd mp (largePart_dvd m)).trans ((Nat.le_mul_of_pos_right m np).trans (le_max_right _ _))
  have lyb : largePart y ≤ lim := by
    rw [show largePart y = largePart n from largePart_mul_smooth np vs]
    exact (Nat.le_of_dvd np (largePart_dvd n)).trans ((Nat.le_mul_of_pos_left n mp).trans (le_max_right _ _))
  have Znonneg : 0 ≤ Z := Real.log_nonneg (by exact_mod_cast xp.trans_le (le_max_left x y))
  have Bbig : 2 ≤ B := le_add_of_nonneg_right (div_nonneg Znonneg log2pos.le)
  have Bpos : 0 < B := (by norm_num : (0 : ℝ) < 2).trans_le Bbig
  have card : (Icc 1 ranks).card ≤ 4 := by rw [Nat.card_Icc]; omega
  have bounds (r : ℕ) (hr : r ∈ Icc 1 ranks) :
      0 < formNumer x r ∧ 0 < formDenom y r ∧ formNumer x r ≤ lim ∧ formDenom y r ≤ lim ∧
        formNumer x r ≠ formDenom y r := by
    by_cases eq : r = 4
    · have size := (mem_Icc.mp hr).2
      simp only [eq, formNumer, formDenom, if_true]
      exact ⟨hxp, hyp, lxb, lyb, different (by omega)⟩
    · have small := smallPrime_bounds r
      simp only [formNumer, formDenom, if_neg eq]
      exact ⟨(by omega), by decide, small.2.trans (le_max_left _ _), by dsimp [lim]; omega, by omega⟩
  have bBound (r : ℕ) : |(formCoeffs x y r : ℝ)| ≤ B := by
    by_cases eq : r = 4
    · simpa only [eq, formCoeffs, if_true, Int.cast_one, abs_one] using ((by norm_num : (1 : ℝ) ≤ 2).trans Bbig)
    · have xb := factorization_le_log_height xp (smallPrime_bounds r).1 (le_max_left x y)
      have yb := factorization_le_log_height yp (smallPrime_bounds r).1 (le_max_right x y)
      have bounded : |(x.factorization (smallPrime r) : ℝ) - y.factorization (smallPrime r)| ≤ Z / Real.log 2 := by
        apply abs_le.mpr
        exact ⟨by linarith only [yb, Nat.cast_nonneg (α := ℝ) (x.factorization (smallPrime r))],
          by linarith only [xb, Nat.cast_nonneg (α := ℝ) (y.factorization (smallPrime r))]⟩
      simpa only [formCoeffs, if_neg eq, Int.cast_sub, Int.cast_natCast] using
        bounded.trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2))
  obtain ⟨Mbig, lower, logSum, ht⟩ := form_height_inputs (Icc 1 ranks) card lim (le_max_left _ _)
    (formNumer x) (formDenom y) bounds
  have sum := form_sum xp yp shape same
  have notZero : (∑ r ∈ Icc 1 ranks, (formCoeffs x y r : ℝ) * Real.log ((formNumer x r : ℝ) / formDenom y r)) ≠ 0 := by
    rw [sum]
    have h := (rational_log_height xp yp unequal).1
    have pos : (0 : ℝ) < (1 : ℝ) / (max x y : ℕ) := by positivity
    exact abs_pos.mp (pos.trans_le h)
  have result := estimate (formNumer x) (formDenom y) (formCoeffs x y) (20 * A) B Mbig Bbig
    (fun r hr => ⟨(bounds r hr).1, (bounds r hr).2.1, bBound r⟩)
    (form_independent shape hxp hyp different) lower logSum ht notZero
  rw [sum, nat_log_ratio_abs xp yp] at result
  have major : B ≤ J * max 1 Z := by
    have term := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) Z) divLog.le
    have constant := mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) Z) (by norm_num : 0 ≤ (2 : ℝ))
    dsimp only [B, J]
    simp only [div_eq_mul_inv, one_mul] at term ⊢
    nlinarith only [term, constant]
  have logB := Real.log_le_log Bpos major
  rw [Real.log_mul Jpos.ne' (by positivity)] at logB
  have logMax : 0 ≤ Real.log (max 1 Z) := Real.log_nonneg (le_max_left _ _)
  have logJ : Real.log J ≤ J := (Real.log_le_sub_one_of_pos Jpos).trans (by linarith)
  have packed : Real.log B ≤ J * (1 + Real.log (max 1 Z)) := by
    have scaled := mul_le_mul_of_nonneg_right Jbig logMax
    nlinarith only [logB, logJ, scaled]
  have MB : 0 ≤ 20 * A := zero_le_one.trans Mbig
  have scaled := mul_le_mul_of_nonneg_left packed (mul_nonneg Kpos.le (pow_nonneg MB degree))
  rw [mul_pow] at scaled result
  change -(K * (20 : ℝ) ^ degree * J) * A ^ degree * (1 + Real.log (max 1 Z)) ≤ _
  nlinarith only [scaled, result]

/-- The formalized explicit Baker estimate supplies the remaining input
to the complete recurrence proof. -/
theorem polynomialLogSmoothBound_of_baker : PolynomialLogSmoothBound := by
  obtain ⟨K3, d3, p3, d3p, three⟩ := smooth_log_bound_at_size 3 (Or.inl rfl)
  obtain ⟨K4, d4, p4, d4p, four⟩ := smooth_log_bound_at_size 4 (Or.inr rfl)
  let degree := max d3 d4
  refine ⟨K3 + K4, degree, add_pos p3 p4, d3p.trans_le (le_max_left _ _), ?_⟩
  intro u v m n us vs mp np unequal
  let A := Real.log (max 5 (m * n) : ℕ)
  let Z := Real.log (max (m * u) (n * v) : ℕ)
  have Aone : 1 ≤ A := by
    have bound := Real.log_le_log (by norm_num : (0 : ℝ) < 5)
      (by exact_mod_cast le_max_left 5 (m * n) : (5 : ℝ) ≤ (max 5 (m * n) : ℕ))
    have lower := Real.log_five_gt_d9
    linarith
  have nonneg : 0 ≤ 1 + Real.log (max 1 Z) := by
    linarith [Real.log_nonneg (le_max_left 1 Z)]
  have cost (K : ℝ) (d : ℕ) (Kp : 0 < K) (le : K ≤ K3 + K4) (dle : d ≤ degree) :
      -(K3 + K4) * A ^ degree * (1 + Real.log (max 1 Z)) ≤ -K * A ^ d * (1 + Real.log (max 1 Z)) := by
    have power := pow_le_pow_right₀ Aone dle
    have hs := mul_le_mul_of_nonneg_right
      (mul_le_mul le power (pow_nonneg (zero_le_one.trans Aone) _) (add_nonneg p3.le p4.le)) nonneg
    nlinarith only [hs]
  by_cases same : largePart (m * u) = largePart (n * v)
  · exact (cost K3 d3 p3 (le_add_of_nonneg_right p4.le) (le_max_left _ _)).trans
      (three us vs mp np unequal (fun _ => same) (fun h => False.elim ((by decide : 3 ≠ 4) h)))
  · exact (cost K4 d4 p4 (le_add_of_nonneg_left p3.le) (le_max_right _ _)).trans
      (four us vs mp np unequal (fun h => False.elim ((by decide : 4 ≠ 3) h)) (fun _ => same))

end A117339Separation

end
