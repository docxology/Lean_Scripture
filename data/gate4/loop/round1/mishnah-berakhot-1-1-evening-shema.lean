/- gate4
id: mishnah-berakhot-1-1-evening-shema
tradition: talmudic
debate: Latest time for the evening Shema — R. Eliezer (end of the first watch), the Sages (midnight), Rabban Gamliel (dawn); the Sages' midnight as a fence around a dawn deadline
claimed_layer: 3
proposer: language-model subagent (single-shot, unverified)
expected: none
anchors:
- shard: mishnah_berakhot
  ref: Mishnah Berakhot 1:1
  quote: מֵאֵימָתַי קוֹרִין אֶת שְׁמַע בְּעַרְבִין
-/
import Scripture.Talmudic.Sugya

/-!
# Mishnah Berakhot 1:1 — until when is the evening Shema recited?

From the hour the priests enter to eat their *terumah* (nightfall):

* R. Eliezer: until the end of the first watch;
* the Sages: until midnight;
* Rabban Gamliel: until the dawn column rises.

Rabban Gamliel's sons came back from a wedding feast after midnight; he told
them that if dawn had not risen they were still obliged to recite.  He adds that
wherever the Sages said "until midnight" the commandment runs until dawn; they
said midnight "to keep a person far from transgression".

**Model.** Time is counted in seasonal hours after nightfall, twelve to a night:
midnight is hour 6 and dawn hour 12.  The Gemara (Bavli Berakhot 3a) asks
whether R. Eliezer counts three watches or four, so the end of the first watch is
a parameter (hour 4 or hour 3).  The Sages' position is read through Rabban
Gamliel's report as a two-level deadline indexed by `Sugya.Level`: dawn at the
Torah level, midnight at the rabbinic level.  The fence is then a strict
inner bound whose margin absorbs any delay of up to six hours
(`fence_absorbs_delay`), while aiming at dawn itself leaves no margin
(`no_margin_without_fence`).  The doubt rules of `Sugya` apply level by level:
doubt about dawn is resolved stringently, doubt about midnight leniently.
-/

namespace Gate4.LLM.MishnahBerakhot11EveningShema

open Scripture.Talmudic.Sugya

/-- How many watches the night has (Bavli Berakhot 3a weighs three against four). -/
inductive Watches | three | four
  deriving DecidableEq, Repr

/-- The three opinions of the mishnah. -/
inductive Authority | eliezer | sages | gamliel
  deriving DecidableEq, Repr

/-- Seasonal hours after nightfall: midnight. -/
def midnight : Nat := 6

/-- Seasonal hours after nightfall: the rise of the dawn column. -/
def dawn : Nat := 12

/-- The end of the first watch: a third or a quarter of the twelve-hour night. -/
def endFirstWatch : Watches → Nat
  | .three => 4
  | .four => 3

/-- The latest hour (exclusive) for the evening Shema according to each authority. -/
def deadline (w : Watches) : Authority → Nat
  | .eliezer => endFirstWatch w
  | .sages => midnight
  | .gamliel => dawn

/-- Reciting at hour `t` after nightfall is in time according to authority `a`. -/
def InTime (w : Watches) (a : Authority) (t : Nat) : Prop := t < deadline w a

instance (w : Watches) (a : Authority) (t : Nat) : Decidable (InTime w a t) :=
  inferInstanceAs (Decidable (t < deadline w a))

/-! ## The three opinions -/

/-- The deadlines are strictly ordered, on either count of the watches. -/
theorem deadlines_ordered (w : Watches) :
    deadline w .eliezer < deadline w .sages ∧ deadline w .sages < deadline w .gamliel := by
  cases w <;> decide

/-- Stringency nests: in time for R. Eliezer implies in time for the Sages, which
implies in time for Rabban Gamliel. -/
theorem windows_nested (w : Watches) (t : Nat) :
    (InTime w .eliezer t → InTime w .sages t) ∧ (InTime w .sages t → InTime w .gamliel t) := by
  unfold InTime
  have h := deadlines_ordered w
  exact ⟨fun ht => Nat.lt_trans ht h.1, fun ht => Nat.lt_trans ht h.2⟩

/-- Both disputes are real: there is an hour on which each adjacent pair disagrees. -/
theorem disputes_real (w : Watches) :
    (InTime w .sages 5 ∧ ¬ InTime w .eliezer 5) ∧ (InTime w .gamliel 9 ∧ ¬ InTime w .sages 9) := by
  cases w <;> decide

/-! ## The Sages' fence (Rabban Gamliel's report) -/

/-- The Sages' deadline by level: the commandment runs until dawn; midnight is rabbinic. -/
def sagesDeadline : Level → Nat
  | .deoraita => dawn
  | .derabbanan => midnight

/-- On this reading the Sages and Rabban Gamliel agree on the law: Rabban Gamliel's
deadline is the Sages' Torah-level deadline, and the Sages' stated deadline is their fence. -/
theorem sages_and_gamliel_share_the_law (w : Watches) :
    deadline w .gamliel = sagesDeadline .deoraita ∧ deadline w .sages = sagesDeadline .derabbanan :=
  ⟨rfl, rfl⟩

/-- The fence lies inside the law: whoever keeps the fence keeps the commandment. -/
theorem fence_inside_law (t : Nat) (h : t < sagesDeadline .derabbanan) :
    t < sagesDeadline .deoraita := by
  have h' : t < 6 := h
  show t < 12
  omega

/-- The margin is exactly the second half of the night: after midnight and before dawn
one is past the fence but still within the commandment. -/
theorem fence_margin (t : Nat) :
    (midnight ≤ t ∧ t < dawn) ↔ (¬ t < sagesDeadline .derabbanan ∧ t < sagesDeadline .deoraita) := by
  show (6 ≤ t ∧ t < 12) ↔ (¬ t < 6 ∧ t < 12)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

/-- Rabban Gamliel's sons: back after midnight, before dawn, they are still obliged. -/
theorem sons_still_obliged (t : Nat) (hpast : midnight ≤ t) (hdawn : t < dawn) :
    ¬ t < sagesDeadline .derabbanan ∧ t < sagesDeadline .deoraita :=
  (fence_margin t).mp ⟨hpast, hdawn⟩

/-- **"To keep a person far from transgression."**  Whoever plans to recite before the
fence and is then delayed by at most the margin (dawn − midnight) still recites before
dawn. -/
theorem fence_absorbs_delay (t δ : Nat) (hplan : t < sagesDeadline .derabbanan)
    (hδ : δ ≤ dawn - midnight) : t + δ < sagesDeadline .deoraita := by
  have h1 : t < 6 := hplan
  have h2 : δ ≤ 12 - 6 := hδ
  show t + δ < 12
  omega

/-- Without the fence there is no margin: a plan that is in time for dawn can be
pushed past it by a delay of one hour. -/
theorem no_margin_without_fence :
    ∃ t δ : Nat, t < sagesDeadline .deoraita ∧ 0 < δ ∧ ¬ t + δ < sagesDeadline .deoraita :=
  ⟨11, 1, by decide, by decide, by decide⟩

/-! ## Doubt, level by level (`Sugya.permittedUnderDoubt`) -/

/-- Omitting the recitation is allowed only once the Torah-level time has passed. -/
def omissionAllowed (t : Nat) : Bool := decide (dawn ≤ t)

/-- Reciting at hour `t` keeps the rabbinic fence iff it is before midnight. -/
def withinFence (t : Nat) : Bool := decide (t < midnight)

/-- Unsure whether dawn (hour 12) has risen or it is still hour 11: the doubt is
Torah-level, resolved stringently, so omitting the recitation is not allowed. -/
theorem doubt_about_dawn_is_stringent :
    permittedUnderDoubt .deoraita omissionAllowed [11, 12] = false := by decide

/-- Unsure whether midnight has passed: the doubt concerns the rabbinic fence and is
resolved leniently. -/
theorem doubt_about_midnight_is_lenient :
    permittedUnderDoubt .derabbanan withinFence [5, 6] = true := by decide

end Gate4.LLM.MishnahBerakhot11EveningShema
