/- gate4
id: leviticus-25-8-jubilee-calendar
tradition: biblical
debate: Leviticus 25:8 counts seven weeks of years as forty-nine years and 25:10 sanctifies the fiftieth as jubilee — the seven-year sabbatical recurrence closes at forty-nine, the jubilee year is not itself a sabbatical year, and the two cycles recur with periods 7 and 50, so the calendar is the interleaving of two recurrences rather than one fifty-year sabbatical cycle
claimed_layer: 4
proposer: language-model (ninth iterated round; the proposer sees rounds 1-8's verdicts — round 1's rejection was a quote absent from the pinned shard, so every anchor here is copied from the shard unit itself)
expected: accepted
anchors:
- shard: oshb
  ref: Lev.25.8
  quote: וְהָי֣וּ לְךָ֗ יְמֵי֙ שֶׁ֚בַע שַׁבְּתֹ֣ת הַשָּׁנִ֔ים תֵּ֥שַׁע וְאַרְבָּעִ֖ים שָׁנָֽה
- shard: oshb
  ref: Lev.25.10
  quote: וְקִדַּשְׁתֶּ֗ם אֵ֣ת שְׁנַ֤ת הַחֲמִשִּׁים֙ שָׁנָ֔ה
-/
/-!
# Leviticus 25:8–10 — the sabbatical weeks and the jubilee

The calendar of the seventh year and the fiftieth.  *וְהָי֣וּ לְךָ֗ יְמֵי֙
שֶׁ֚בַע שַׁבְּתֹ֣ת הַשָּׁנִ֔ים תֵּ֥שַׁע וְאַרְבָּעִ֖ים שָׁנָֽה* — the days of the
seven weeks of years shall be forty-nine years (25:8).  Then *וְקִדַּשְׁתֶּ֗ם
אֵ֣ת שְׁנַ֤ת הַחֲמִשִּׁים֙ שָׁנָ֔ה* — you shall sanctify the fiftieth year (25:10).

**Model.** The module keeps the arithmetic shape of the passage and no more.
`Sabbatical y` is `y % 7 = 0`: every seventh year is a year of rest.
`Jubilee y` is `y % 50 = 0`: the fiftieth year.  `weekOfYears n` is the length of
`n` weeks of years, `sabbaticals n` counts the sabbatical years in the first
`n` years, and `jubilees n` counts the jubilees.

1. **Seven weeks of years.**  `seven_weeks_of_years` is 25:8's own count:
   `7 * 7 = 49`.
2. **The count ends sabbatical.**  `forty_ninth_is_sabbatical`: the forty-ninth
   year is a multiple of seven.
3. **Seven sabbatical years inside the forty-nine.**  `sabbaticals_in_week_of_weeks`
   and, in general, `sabbaticals_in_weeks`: `n` complete weeks of years contain
   exactly `n` sabbatical years.
4. **The fiftieth is not sabbatical.**  `jubilee_not_sabbatical`: 50 is one year
   past the forty-ninth, so the jubilee interrupts the seven-year count instead
   of closing it; `sabbaticals_per_jubilee` records the count of seven inside
   the fifty.
5. **Both cycles recur.**  `sabbatical_recurrence` (period 7) and
   `jubilee_recurrence` (period 50) are the two recurrences whose interleaving
   is the calendar; `jubilees_in_cycles` counts jubilees over whole cycles.

Nothing here asserts that any historical year was sabbatical or jubilee, nor
that the two cycles are synchronised at a particular starting year: the module
proves the passage's arithmetic identities under the definitions above.  A
single 50-year sabbatical cycle would make the fifty-year identity and the
seven-year identity coincide, which `jubilee_not_sabbatical` rules out.
-/

namespace Gate4.LLM.Leviticus258JubileeCalendar

/-- A year of the counted cycle. -/
abbrev Year := Nat

/-- The sabbatical year: every seventh year is a year of rest, so a year is
sabbatical exactly when it is a multiple of seven. -/
def Sabbatical (y : Year) : Prop := y % 7 = 0

/-- The jubilee year: the fiftieth year, sanctified after the seven weeks of
years. -/
def Jubilee (y : Year) : Prop := y % 50 = 0

/-- `weekOfYears n` — the length in years of `n` weeks of years. -/
def weekOfYears (n : Nat) : Year := 7 * n

/-- `sabbaticals n` — how many sabbatical years fall in the first `n` years. -/
def sabbaticals (n : Nat) : Nat := n / 7

/-- `jubilees n` — how many jubilee years fall in the first `n` years. -/
def jubilees (n : Nat) : Nat := n / 50

/-- **Seven weeks of years.**  *שֶׁבַע שַׁבְּתֹת שָׁנִים* — seven weeks of years
are forty-nine years, as 25:8 counts them. -/
theorem seven_weeks_of_years : weekOfYears 7 = 49 := by decide

/-- **The forty-ninth year is sabbatical.**  The count of the seven weeks of
years ends on a sabbatical year. -/
theorem forty_ninth_is_sabbatical : Sabbatical 49 := by
  unfold Sabbatical
  decide

/-- **Seven sabbatical years in the week of weeks.**  Forty-nine years contain
exactly seven sabbatical years. -/
theorem sabbaticals_in_week_of_weeks : sabbaticals 49 = 7 := by decide

/-- **The fiftieth year follows the count immediately.**  The jubilee is the year
after the forty-ninth. -/
theorem jubilee_follows_count : weekOfYears 7 + 1 = 50 := by decide

/-- **The fiftieth year is not sabbatical.**  The jubilee interrupts the
seven-year count rather than closing it: 50 is one year past the forty-ninth and
is not a multiple of seven. -/
theorem jubilee_not_sabbatical : ¬ Sabbatical 50 := by
  unfold Sabbatical
  decide

/-- **The sabbatical recurrence.**  A year is sabbatical exactly when the year
seven years before it was — the seven-year cycle. -/
theorem sabbatical_recurrence (y : Year) : Sabbatical (y + 7) ↔ Sabbatical y := by
  unfold Sabbatical
  rw [Nat.add_mod]
  simp

/-- **The jubilee recurrence.**  A year is jubilee exactly when the year fifty
years before it was — the fifty-year cycle. -/
theorem jubilee_recurrence (y : Year) : Jubilee (y + 50) ↔ Jubilee y := by
  unfold Jubilee
  rw [Nat.add_mod]
  simp

/-- **Seven sabbaticals per jubilee year.**  Fifty years contain seven sabbatical
years — the jubilee year itself is not one of them. -/
theorem sabbaticals_per_jubilee : sabbaticals 50 = 7 := by decide

/-- **Counting sabbaticals in whole weeks.**  Over `n` complete weeks of years
there are exactly `n` sabbatical years. -/
theorem sabbaticals_in_weeks (n : Nat) : sabbaticals (7 * n) = n := by
  simp [sabbaticals]

/-- **Counting jubilees in whole cycles.**  Over `n` complete jubilee cycles
there are exactly `n` jubilees. -/
theorem jubilees_in_cycles (n : Nat) : jubilees (50 * n) = n := by
  simp [jubilees]

end Gate4.LLM.Leviticus258JubileeCalendar
