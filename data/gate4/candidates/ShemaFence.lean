/- gate4
id: shema-fence
tradition: talmudic
debate: "Deadline of the evening Shema: R. Eliezer (end of the first watch), the Sages (midnight), Rabban Gamliel (dawn); the Sages' midnight as a fence"
claimed_layer: 3
proposer: hand-written for this log
expected: accepted
anchors:
  - shard: mishnah_berakhot
    ref: "Mishnah Berakhot 1:1"
    quote: "וַחֲכָמִים אוֹמְרִים, עַד חֲצוֹת"
  - shard: mishnah_berakhot
    ref: "Mishnah Berakhot 1:1"
    quote: "כָּל מַה שֶּׁאָמְרוּ חֲכָמִים עַד חֲצוֹת, מִצְוָתָן עַד שֶׁיַּעֲלֶה עַמּוּד הַשָּׁחַר"
  - shard: mishnah_berakhot
    ref: "Mishnah Berakhot 1:1"
    quote: "כְּדֵי לְהַרְחִיק אֶת הָאָדָם מִן הָעֲבֵרָה"
-/

namespace Gate4.ShemaFence

/-- Moments of the night, in order. -/
inductive Moment | nightfall | endFirstWatch | midnight | dawn
  deriving DecidableEq, Repr

def Moment.rank : Moment → Nat
  | .nightfall => 0 | .endFirstWatch => 1 | .midnight => 2 | .dawn => 3

inductive Authority | rEliezer | sages | rabbanGamliel | torahLevel
  deriving DecidableEq, Repr

/-- The (exclusive) deadline each position sets. -/
def deadline : Authority → Moment
  | .rEliezer => .endFirstWatch
  | .sages => .midnight
  | .rabbanGamliel => .dawn
  | .torahLevel => .dawn

def valid (a : Authority) (m : Moment) : Bool := m.rank < (deadline a).rank

/-- The fence is conservative: whatever the Sages' deadline allows, the Torah-level rule allows. -/
theorem fence_conservative (m : Moment) : valid .sages m = true → valid .torahLevel m = true := by
  cases m <;> decide

/-- ... and strictly stricter: at midnight the obligation still runs until dawn. -/
theorem fence_strict : valid .sages .midnight = false ∧ valid .torahLevel .midnight = true := by decide

/-- The three tannaitic positions are linearly ordered by stringency. -/
theorem stringency :
    (deadline .rEliezer).rank < (deadline .sages).rank ∧
    (deadline .sages).rank < (deadline .rabbanGamliel).rank := by decide

end Gate4.ShemaFence
