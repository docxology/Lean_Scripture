/- gate4
id: mishnah-berakhot-1-3-shema-posture
tradition: talmudic
debate: Beit Shammai (recline in the evening, stand in the morning) vs Beit Hillel (everyone recites in his own way) on the posture for reciting the Shema, with R. Tarfon's case
claimed_layer: 3
proposer: language-model subagent (single-shot, unverified)
expected: none
anchors:
- shard: mishnah_berakhot
  ref: Mishnah Berakhot 1:3
  quote: כָּל אָדָם יַטּוּ וְיִקְרְאוּ
-/
import Scripture.Talmudic.Sugya

/-!
# Mishnah Berakhot 1:3 — posture for the Shema

Beit Shammai: in the evening everyone should recline and recite, in the morning
stand, as it says "when you lie down and when you rise" (Deut 6:7).  Beit Hillel:
everyone recites in his own way (*ke-darkan*), as it says "and when you walk on
the way"; "when you lie down and when you rise" fixes the *time* — when people lie
down and when they rise.  R. Tarfon, travelling, reclined to recite according to
Beit Shammai and was endangered by bandits; the Sages told him he deserved to
forfeit his life, for he transgressed the words of Beit Hillel.

**Model.**

* The houses differ in how they read the verse (`Reading.posture` vs
  `Reading.time`); validity of a recitation follows from the reading.
* Beit Hillel's rule is strictly more lenient (`shammai_implies_hillel`,
  `hillel_strictly_more_lenient`), and Beit Shammai fixes a unique posture for
  each occasion (`shammai_fixes_posture`).
* R. Tarfon's recitation is valid on *both* views (`tarfon_recitation_valid`); his
  fault is separate — he changed posture to satisfy a requirement only the
  rejected view imposes (`tarfon_acted_on_shammai`).
* That the halakha follows Beit Hillel is modelled with `Sugya`/`Argumentation`:
  the bare disagreement is an even loop with two stable resolutions ("these and
  these are the words of the living God", Eruvin 13b); the heavenly voice's ruling
  removes Beit Shammai's attack, leaving exactly one resolution, Beit Hillel's
  (`halakha_follows_hillel`).
-/

namespace Gate4.LLM.MishnahBerakhot13ShemaPosture

open Scripture.Core.Logic.Argumentation
open Scripture.Talmudic.Sugya

inductive Occasion | evening | morning
  deriving DecidableEq, Repr

inductive Posture | reclining | standing | sitting | walking
  deriving DecidableEq, Repr

inductive House | shammai | hillel
  deriving DecidableEq, Repr

/-- What "be-shokhbekha u-ve-kumekha" (Deut 6:7) specifies. -/
inductive Reading
  /-- the posture of the reciter (Beit Shammai) -/
  | posture
  /-- the time of recitation (Beit Hillel) -/
  | time
  deriving DecidableEq, Repr

def readingOf : House → Reading
  | .shammai => .posture
  | .hillel => .time

/-- Whether a posture is acceptable on an occasion under a reading of the verse. -/
def postureOk : Reading → Occasion → Posture → Bool
  | .posture, .evening, p => p == .reclining
  | .posture, .morning, p => p == .standing
  | .time, _, _ => true

/-- Validity of a recitation according to a house. -/
def valid (h : House) (o : Occasion) (p : Posture) : Bool := postureOk (readingOf h) o p

/-- Whatever Beit Shammai validates, Beit Hillel validates. -/
theorem shammai_implies_hillel (o : Occasion) (p : Posture) :
    valid .shammai o p = true → valid .hillel o p = true := by
  cases o <;> cases p <;> decide

/-- …but not conversely: walking in the evening, sitting in the morning. -/
theorem hillel_strictly_more_lenient :
    valid .hillel .evening .walking = true ∧ valid .shammai .evening .walking = false ∧
    valid .hillel .morning .sitting = true ∧ valid .shammai .morning .sitting = false := by
  decide

/-- Beit Shammai fixes exactly one posture for each occasion. -/
theorem shammai_fixes_posture (o : Occasion) :
    ∃ p, valid .shammai o p = true ∧ ∀ q, valid .shammai o q = true → q = p := by
  cases o
  · refine ⟨.reclining, rfl, fun q hq => ?_⟩
    cases q <;> first | rfl | exact absurd hq (by decide)
  · refine ⟨.standing, rfl, fun q hq => ?_⟩
    cases q <;> first | rfl | exact absurd hq (by decide)

/-! ## R. Tarfon on the road -/

/-- A recitation: the occasion, the posture adopted, and the posture the reciter was
already in. -/
structure Recitation where
  occasion : Occasion
  posture : Posture
  prior : Posture

/-- Changing posture in order to meet a requirement that only Beit Shammai imposes:
the new posture is Beit Shammai's, while the prior posture already satisfied Beit Hillel. -/
def actsOnShammai (r : Recitation) : Bool :=
  r.posture != r.prior && valid .shammai r.occasion r.posture && valid .hillel r.occasion r.prior

/-- R. Tarfon, walking on the road in the evening, reclined to recite. -/
def tarfon : Recitation := ⟨.evening, .reclining, .walking⟩

/-- His recitation discharged the obligation on both views… -/
theorem tarfon_recitation_valid :
    valid .shammai tarfon.occasion tarfon.posture = true ∧
    valid .hillel tarfon.occasion tarfon.posture = true := by
  decide

/-- …yet he went out of his way to satisfy Beit Shammai where Beit Hillel required nothing. -/
theorem tarfon_acted_on_shammai : actsOnShammai tarfon = true := by decide

/-! ## Why the halakha follows Beit Hillel -/

/-- Positions: 0 = Beit Shammai, 1 = Beit Hillel.  Mutual disagreement is the even loop
of `Sugya`, with both one-sided resolutions stable. -/
theorem elu_va_elu :
    stableB evenLoop (ext2 true false) = true ∧ stableB evenLoop (ext2 false true) = true := by
  decide

/-- After the heavenly voice (Eruvin 13b) only Beit Hillel's attack on Beit Shammai stands. -/
def withBatKol : AF 2 := fun a b => a.val == 1 && b.val == 0

/-- **Unique resolution**: exactly Beit Hillel's position is upheld. -/
theorem halakha_follows_hillel (S : Ext 2) :
    Stable withBatKol S ↔ (S 0 = false ∧ S 1 = true) := by
  constructor
  · intro hS
    have hB := stableB_complete hS
    rw [ext2_eta S] at hB
    revert hB
    generalize S 0 = x
    generalize S 1 = y
    revert x y
    decide
  · rintro ⟨h0, h1⟩
    apply stableB_sound
    rw [ext2_eta S, h0, h1]
    decide

/-- R. Tarfon acted on the position that every resolution rejects — the ground of the
Sages' rebuke, distinct from the validity of his recitation. -/
theorem tarfon_acted_on_rejected_view :
    actsOnShammai tarfon = true ∧ ∀ S : Ext 2, Stable withBatKol S → S 0 = false :=
  ⟨tarfon_acted_on_shammai, fun S hS => ((halakha_follows_hillel S).mp hS).1⟩

end Gate4.LLM.MishnahBerakhot13ShemaPosture
