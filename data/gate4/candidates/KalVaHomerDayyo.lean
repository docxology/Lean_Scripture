/- gate4
id: kal-va-homer-dayyo
tradition: talmudic
debate: "Kal va-ḥomer and its dayyo limit (R. Tarfon vs. the Sages); Miriam's seven days as the Torah's own a fortiori"
claimed_layer: 3
proposer: hand-written for this log
expected: accepted
anchors:
  - shard: oshb
    ref: Num.12.14
    quote: "וְאָבִיהָ יָרֹק יָרַק בְּפָנֶיהָ הֲלֹא תִכָּלֵם שִׁבְעַת יָמִים"
  - ref: "Mishnah Bava Kamma 2:5; Bavli Bava Kamma 25a"
    note: not in the pinned corpora
-/

namespace Gate4.KalVaHomer

/-- Unrestricted a fortiori by proportion: a penalty `p` known for a case of
severity `lo` is scaled to a case of severity `hi`. -/
def scaled (lo hi p : Nat) : Nat := p * hi / lo

/-- *Dayyo lavo min ha-din lihyot ka-nidon*: what is derived need not exceed its
source.  With `dayyo` the derived penalty is capped at the source penalty. -/
def kvh (dayyo : Bool) (lo hi p : Nat) : Nat :=
  if dayyo then min (scaled lo hi p) p else scaled lo hi p

/-- Miriam: a father's rebuke (severity 1) entails seven days; the divine rebuke
(severity 2) would entail fourteen by proportion, but seven under *dayyo*. -/
theorem miriam : kvh false 1 2 7 = 14 ∧ kvh true 1 2 7 = 7 := by decide

/-- *Dayyo* never exceeds the source. -/
theorem dayyo_bounded (lo hi p : Nat) : kvh true lo hi p ≤ p := by
  simp only [kvh, ite_true]
  exact Nat.min_le_right _ _

/-- *Dayyo* restricts, never extends. -/
theorem dayyo_le_unrestricted (lo hi p : Nat) : kvh true lo hi p ≤ kvh false lo hi p := by
  simp only [kvh, ite_true]
  exact Nat.min_le_left _ _

/-- The inference stays a fortiori: for a case at least as severe, *dayyo* yields
exactly the source penalty — never less. -/
theorem dayyo_exact (lo hi p : Nat) (hlo : 0 < lo) (h : lo ≤ hi) : kvh true lo hi p = p := by
  have hp : p ≤ scaled lo hi p := by
    unfold scaled
    rw [Nat.le_div_iff_mul_le hlo]
    exact Nat.mul_le_mul_left p h
  simp only [kvh, ite_true]
  exact Nat.min_eq_right hp

end Gate4.KalVaHomer
