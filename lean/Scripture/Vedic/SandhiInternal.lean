import Scripture.Vedic.Panini

/-!
# Layer 1 — Word-internal (*samānapada*) sandhi: internal coalescence and retroflexion

`Scripture.Vedic.Panini` mechanizes **external** vowel sandhi: two words are joined and
the first word's final vowel meets the second word's initial vowel at a junction `x + y`
decided by one of five sūtras, consulted in Pāṇini's exception-before-rule (*apavāda*)
priority.  This module mechanizes **word-internal** sandhi in the same representation — a
rule is a sūtra identifier with a partial junction rewrite `apply : Ph → Ph → Option (List Ph)`
— but the stream is now a single word, so every junction is a *samānapada* (same-word)
junction: a compound-member (*dvandva*-internal) or stem-internal juncture.

| rule | sūtra | effect at a junction `x + y` |
|---|---|---|
| internal dīrgha | 6.1.101 *akaḥ savarṇe dīrghaḥ* | homorganic simple vowels fuse long (`kavi + indra → kavīndra`) |
| internal vṛddhi | 6.1.88 *vṛddhir eci* | `a/ā + e/ai/o/au → ai/au` (`eka + ekādaśa → ekaikādaśa`) |
| internal guṇa | 6.1.87 *ād guṇaḥ* | `a/ā + i/u/ṛ → e/o/ar` (`rāja + indra → rājendra`) |
| internal yaṇ | 6.1.77 *iko yaṇ aci* | `i/u/ṛ + dissimilar vowel → y/v/r + vowel` (`prati + eka → pratyeka`) |
| internal ayādi | 6.1.78 *eco 'yavāyāvaḥ* | `e/ai/o/au + vowel → ay/āy/av/āv + vowel` |
| ṣatva | 8.3.59 *ādeśapratyayayoḥ* | a dental `s` after *iṇ* (`i u ṛ`, 8.3.57) or a velar (*ku*) → `ṣ` (`agni + su → agniṣu`, `vāk + su → vākṣu`) |
| ṇatva (ratva) | 8.4.1 *raṣābhyāṃ no ṇaḥ samānapade* | a dental `n` after `r` or `ṣ` → `ṇ`, with the vārttika *ṛvarṇāc ca* for `ṛ ṝ` (`pūr + na → pūrṇa`, `nir + naya → nirṇaya`) |

The five coalescence sūtras are exactly those of `Scripture.Vedic.Panini`, reused here
for the word-internal case; only the two retroflexion rules are new, expressed in the
same sūtra representation and applied by a left-to-right pass — the rule-pattern style
of `Scripture.Vedic.Tripadi`.

Main results:

* `satva_agnisu`, `satva_vaksu`, `satva_gurusu`, `natva_purna`, `natva_nirnaya`,
  `guna_rajendra`, `dirgha_kavindra`, `yan_pratyeka`, `vrddhi_ekaikadasa` — decided
  regression derivations at internal junctions;
* `satva_fires`, `natva_fires` — the retroflexion rules fire with the recorded output;
* `satva_untriggered`, `retroflex_no_trigger` — the rules are inert off their condition;
* `retroflex_length` — retroflexion substitutes segment for segment.

**Scope and skips.**

* Every junction here is word-internal; word-boundary (*saṃhitā*) sandhi is
  `Scripture.Vedic.Panini`.
* The retroflexion rules recognize only an **adjacent** trigger.  The intervening-condition
  sūtras 8.3.58 (*numvisarjanīyaśarvyavāye'pi*) and 8.4.2 (*aṭkupvāṅnumvyavāye'pi*) cannot
  be expressed by a two-segment pair rewrite, so non-adjacent ṇatva (`rāmena → rāmeṇa`,
  `pattrāni → pattrāṇi`) is skipped here and left to the intervener-aware 8.4.1–2 scan of
  `Scripture.Vedic.Tripadi`.
* The *ādeśa*/*pratyaya* condition of 8.3.59 (which `s` belongs to a substitute or an
  affix) is lexical and taken as given: the rule fires at a dental `s` in the sanctioned
  trigger class.  The *apadānta* (non-word-final) condition of 8.3.55/8.3.59 is likewise
  invisible to a two-segment `apply`; the intermediate sūtras 8.3.60–63 are not modelled.
* Lexical ṇatva (8.4.4 ff.), accent, and the *samāsa* formation that would create the
  junctions are, as in the earlier modules, out of scope: the input is the pre-sandhi
  stream of one word.

Layer: **L1**.
-/

namespace Scripture.Vedic.SandhiInternal

open Scripture.Vedic.Panini

/-! ## Retroflexion — ṣatva (8.3.57–59) and ṇatva (8.4.1) -/

/-- The trigger *iṇ* of 8.3.57 — the vowels other than `a` (the *i*/*u*/*ṛ* classes) —
or a velar (*ku*: `k`, `g`, `ṅ`; `kh`/`gh` are read as `k`/`g` plus `h`). -/
def isIn (p : Ph) : Bool :=
  match p with
  | .i | .ii | .u | .uu | .r_ | .rr_ => true
  | .c 'k' | .c 'g' | .c 'ṅ' => true
  | _ => false

/-- The trigger of 8.4.1 *raṣābhyām* — `r` or `ṣ` — extended by the vārttika
*ṛvarṇāc ca* to the vowels `ṛ`/`ṝ`. -/
def isRatva (p : Ph) : Bool :=
  match p with
  | .ra | .r_ | .rr_ | .c 'ṣ' => true
  | _ => false

/-- 8.3.59 *ādeśapratyayayoḥ*: a dental `s` after *iṇ* or *ku* becomes retroflex `ṣ`. -/
def satva : Sutra := ⟨"8.3.59", fun x y =>
  if y == Ph.c 's' && isIn x then some [x, Ph.c 'ṣ'] else none⟩

/-- 8.4.1 *raṣābhyāṃ no ṇaḥ samānapade* (with the vārttika *ṛvarṇāc ca*): a dental `n`
after `r`, `ṣ`, `ṛ` or `ṝ` becomes retroflex `ṇ`. -/
def natva : Sutra := ⟨"8.4.1", fun x y =>
  if y == Ph.c 'n' && isRatva x then some [x, Ph.c 'ṇ'] else none⟩

/-- The two retroflexion rules, in sūtra order. -/
def retroRules : List Sutra := [satva, natva]

/-! ## Left-to-right application (the `Tripadi` rule-pattern style) -/

/-- One segment of the scan: with previous segment `p`, a dental `s`/`n` in the trigger
class becomes its retroflex counterpart, else `x` is unchanged. -/
def retroStep (p x : Ph) : Ph :=
  match applyFirst retroRules p x with
  | some (_, [_, y]) => y
  | _ => x

/-- One left-to-right pass of the retroflexion rules. -/
def retroAux : Option Ph → List Ph → List Ph
  | _, [] => []
  | none, x :: xs => x :: retroAux (some x) xs
  | some p, x :: xs => retroStep p x :: retroAux (some (retroStep p x)) xs

/-- 8.3.59 and 8.4.1 over a word's stream. -/
def retroflex (l : List Ph) : List Ph := retroAux none l

/-! ## Word-internal pipeline -/

/-- Word-internal sandhi of one word: coalesce its vowels (6.1.101/88/87/77/78, the rules
of `Scripture.Vedic.Panini`), then apply the retroflexion rules (8.3.59, 8.4.1). -/
def sandhiInternal (w : String) : List Ph := retroflex (derive (iast w))

/-- Word-internal sandhi of a compound from its members; a *dvandva*-internal junction is
the junction between consecutive members. -/
def sandhiMembers (ws : List String) : List Ph := retroflex (derive (ws.flatMap iast))

/-- Render the internal sandhi of a word as IAST. -/
def runInternal (w : String) : String := render (sandhiInternal w)

/-- The modelled sūtras, in order of application. -/
def sutras : List String :=
  ["6.1.101", "6.1.88", "6.1.87", "6.1.77", "6.1.78", "8.3.57", "8.3.59", "8.4.1"]

/-! ## Retroflexion: structure -/

/-- Retroflexion substitutes segment for segment: no insertion or deletion. -/
theorem retroAux_length : ∀ (prev : Option Ph) (l : List Ph),
    (retroAux prev l).length = l.length
  | _, [] => rfl
  | none, x :: xs => by
      simp only [retroAux, List.length_cons, retroAux_length (some x) xs]
  | some p, x :: xs => by
      simp only [retroAux, List.length_cons, retroAux_length (some (retroStep p x)) xs]

theorem retroflex_length (l : List Ph) : (retroflex l).length = l.length :=
  retroAux_length none l

/-! ## Behaviour of the rule definitions -/

/-- The ṣatva rule fires at `i + s`, output `ṣ`. -/
theorem satva_fires : satva.apply .i (.c 's') = some [.i, .c 'ṣ'] := by decide

/-- The ṇatva rule fires at `r + n`, output `ṇ`. -/
theorem natva_fires : natva.apply .ra (.c 'n') = some [.ra, .c 'ṇ'] := by decide

/-- Without a trigger the retroflexion rules are inert. -/
theorem retroflex_no_trigger : retroflex (iast "kamala") = iast "kamala" := by decide

/-! ## Regression derivations (kernel-checked by `decide`) -/

/-- ṣatva 8.3.59 after *iṇ* (`i`): `agni + su → agniṣu`. -/
theorem satva_agnisu : sandhiMembers ["agni", "su"] = iast "agniṣu" := by decide

/-- ṣatva 8.3.59 after *ku* (a velar): `vāk + su → vākṣu`. -/
theorem satva_vaksu : sandhiMembers ["vāk", "su"] = iast "vākṣu" := by decide

/-- ṣatva 8.3.59 after `u`: `guru + su → guruṣu`. -/
theorem satva_gurusu : sandhiMembers ["guru", "su"] = iast "guruṣu" := by decide

/-- ṣatva is inert after `a`: `rāmasya` is unchanged. -/
theorem satva_untriggered : sandhiInternal "rāmasya" = iast "rāmasya" := by decide

/-- ṇatva 8.4.1 after `r`: `pūr + na → pūrṇa`. -/
theorem natva_purna : sandhiInternal "pūrna" = iast "pūrṇa" := by decide

/-- ṇatva 8.4.1 after `r`: `nir + naya → nirṇaya`. -/
theorem natva_nirnaya : sandhiMembers ["nir", "naya"] = iast "nirṇaya" := by decide

/-- Internal guṇa 6.1.87 (`a + i → e`) at a *dvandva*-internal junction:
`rāja + indra → rājendra`. -/
theorem guna_rajendra : sandhiMembers ["rāja", "indra"] = iast "rājendra" := by decide

/-- Internal dīrgha 6.1.101 (`i + i → ī`): `kavi + indra → kavīndra`. -/
theorem dirgha_kavindra : sandhiMembers ["kavi", "indra"] = iast "kavīndra" := by decide

/-- Internal yaṇ 6.1.77 (`i + e → y + e`): `prati + eka → pratyeka`. -/
theorem yan_pratyeka : sandhiMembers ["prati", "eka"] = iast "pratyeka" := by decide

/-- Internal vṛddhi 6.1.88 (`a + e → ai`): `eka + ekādaśa → ekaikādaśa`. -/
theorem vrddhi_ekaikadasa : sandhiMembers ["eka", "ekādaśa"] = iast "ekaikādaśa" := by decide

/-- The eight modelled sūtras. -/
theorem sutras_count : sutras.length = 8 := rfl

end Scripture.Vedic.SandhiInternal
