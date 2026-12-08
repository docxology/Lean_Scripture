import Scripture.Vedic.Tripadi2

/-!
# Layer 1 — The *tripādī*, third extension: the vārttika on 8.4.45, conditional rules, 8.4.59

`Scripture.Vedic.Tripadi2` leaves five items open (`TODO.md`, Pāṇini).  This module
mechanizes four of them on the same phoneme stream, rules still applying strictly in
sūtra order (8.2.1 *pūrvatrāsiddham*);  `Tripadi` and `Tripadi2` are untouched.

| item | status | effect | kind |
|---|---|---|---|
| vārttika on 8.4.45 | modelled | before a nasal suffix (input flag) and at a 45 site, `promote45` turns the optional 8.4.45 slot into an obligatory rule **at the same position** | obligatory under the vārttika |
| 8.2.36 ff. | modelled (family) | palatals (`ś`, *cu*) of roots selected by an input flag move to the retroflex place, between 8.2.30 and 8.2.39 | conditional (input flag) |
| 8.4.4 ff. | modelled (family) | in a word flagged as lexically exceptional, `n` → `ṇ` without a trigger, after 8.4.1–3 | conditional (input flag) |
| 8.4.59 | modelled | anusvāra before a segment with a place becomes the homorganic nasal, between 8.4.56 and 8.4.63 | obligatory |
| 8.2.66 ff. | **skipped** | the recorded effect (`s` → *ru* → visarga) requires inserting segments, and its endpoint is already carried by the inputs; the substitution abstraction cannot express it | — |
| 8.4.62 | **skipped** | only the environment is recorded (`h` after a stop), not the operation itself; inventing an effect would exceed the sanctioned rule content | — |

Lexical conditioning (which roots 8.2.36 ff. pick out, which words 8.4.4 ff. except)
is input data, exactly as saṃjñā-hood is for 8.4.3: the modules compute rule structure,
not the lexicon.  The vārttika condition (*yaro 'nunāsike pratyaye bhāṣāyāṃ nityam*,
as recorded in `Tripadi2`) is evaluated on the input form.

Main results:

* `promote45_off`, `promote45_status_flip` — promotion changes 8.4.45's status and
  nothing else;
* `promote45_sutras`, `rulesV_sutraIds`, `order_8445_slot` — promotion preserves rule
  order: 8.4.45 keeps slot 10, ahead of 8.4.55, 8.4.56, 8.4.59, 8.4.63;
* `anunasika45_agrees_with_alt` — the forced map offers exactly Tripadi2's alternative
  at each site; `obligatory_45_unique` — an obligatory 8.4.45 has a single outcome;
* `varttika_makes_8445_obligatory` — kernel-checked: under the vārttika the non-nasal
  derivation of *etat murāriḥ* disappears (`["etad murāriḥ", "etan murāriḥ"]` collapses
  to `["etan murāriḥ"]`) and the trace records 8.4.45;
* `retro836_off`, `natvaLex_off`, `homorganic_no_anusvara`, `anunasika45_no_site` —
  each new rule is inert outside its conditioned context;
* `anusvara823_feeds_8459` — 8.3.23's output feeds 8.4.59 (*rāmam tanūte → rāman
  tanūte*), an instance of pūrvatrāsiddham letting the later rule see the earlier one;
* `agrees_with_tripadi2` — with all flags off and the vārttika inactive, the extended
  pipeline reproduces Tripadi2's outputs and traces on the whole regression list.

**What is not modelled here.**  Only the items above.  8.4.59 is restricted to
following segments that have a place (stops, nasals, sibilants): an anusvāra before
vowels, `h`, the semivowels, or at stream end is left untouched (nasalization is not
part of the alphabet).  The two flagged rules model the *structure* of 8.2.36 ff. and
8.4.4 ff. — conditional retroflexion — not their individual sūtra texts or lexical
lists.  Also unmodelled, as before: accent placement, saṃjñā-hood as anything but a
flag, and internal sandhi beyond book 8.

Layer: **L1**.
-/

namespace Scripture.Vedic.Tripadi3

open Scripture.Vedic.Tripadi Scripture.Vedic.Tripadi2
open Place Ph

/-! ## Conditional rules: input flags -/

/-- Move a palatal (`ś`, *cu*) to the retroflex place, keeping voice and aspiration. -/
def Ph.retroPalatal : Ph → Ph
  | sib talu => sib murdha
  | stop talu vd asp => stop murdha vd asp
  | nasal talu => nasal murdha
  | x => x

/-- 8.2.36 ff. (family): with the root flag on, palatals move retroflex.  Which roots
are flagged is input data, as saṃjñā-hood is for 8.4.3. -/
def retro836 (f : Bool) : List Ph → List Ph
  | [] => []
  | x :: xs => (if f then Ph.retroPalatal x else x) :: retro836 f xs

/-- 8.4.4 ff. (family): in a word flagged as lexically exceptional, a non-pada-final
`n` becomes `ṇ` without a trigger. -/
def natvaLex (f : Bool) : List Ph → List Ph
  | [] => []
  | x :: xs =>
    (if f && x == nasal danta && !padaEnd xs then nasal murdha else x) :: natvaLex f xs

/-- Without the root flag, 8.2.36 ff. changes nothing. -/
theorem retro836_off : ∀ (l : List Ph), retro836 false l = l := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih => simp [retro836, ih]

/-- With the flag on, the rule is the pointwise palatal-to-retroflex move. -/
theorem retro836_on_map : ∀ (l : List Ph), retro836 true l = l.map Ph.retroPalatal := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih => simp [retro836, ih]

/-- Without the lexical flag, 8.4.4 ff. changes nothing. -/
theorem natvaLex_off : ∀ (l : List Ph), natvaLex false l = l := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih => simp [natvaLex, ih]

/-- 8.4.37-style: `natvaLex` never rewrites the final phoneme. -/
theorem natvaLex_padanta : ∀ (f : Bool) (l : List Ph) (x : Ph),
    ∃ l', natvaLex f (l ++ [x]) = l' ++ [x]
  | f, [], x => ⟨[], by simp [natvaLex, padaEnd]⟩
  | f, y :: ys, x => by
    obtain ⟨l', h⟩ := natvaLex_padanta f ys x
    exact ⟨(if f && y == nasal danta && !padaEnd (ys ++ [x]) then nasal murdha else y) :: l',
      by simp only [List.cons_append, natvaLex, h]⟩

/-! ## 8.4.59: homorganic anusvāra -/

/-- The place of a segment that can host a homorganic nasal counterpart. -/
def Ph.placeOpt : Ph → Option Place
  | stop p _ _ => some p
  | nasal p => some p
  | sib q => some q
  | _ => none

/-- 8.4.59: an anusvāra before a segment with a place becomes the homorganic nasal.
An anusvāra before vowels, `h`, the semivowels, or at stream end is left untouched. -/
def homorganic : List Ph → List Ph
  | [] => []
  | x :: xs =>
    (if x == anusvara then
      match nextSeg xs with
      | some y => match Ph.placeOpt y with
        | some p => nasal p
        | none => x
      | none => x
    else x) :: homorganic xs

/-- Without an anusvāra, 8.4.59 changes nothing. -/
theorem homorganic_no_anusvara : ∀ (l : List Ph), (∀ x ∈ l, x ≠ anusvara) → homorganic l = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    have hx : x ≠ anusvara := h x (List.mem_cons_self ..)
    have ihx := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hb : (x == anusvara) = false := by simpa using hx
    simp [homorganic, hb, ihx]

/-! ## The vārttika on 8.4.45 -/

/-- A 45 site: a pada-final stop before a nasal (the context of Tripadi2's
`anunasikaAlt`). -/
def site45 (x : Ph) (xs : List Ph) : Bool :=
  match x with
  | stop _ _ _ => padaEnd xs && nextIs isNasal xs
  | _ => false

/-- Does the stream contain a 45 site? -/
def hasSite45 : List Ph → Bool
  | [] => false
  | x :: xs => site45 x xs || hasSite45 xs

/-- The vārttika (*yaro 'nunāsike pratyaye bhāṣāyāṃ nityam*): with the nasal-suffix
flag on and a 45 site present, 8.4.45 becomes obligatory.  The condition is evaluated
on the input form. -/
def varttikaOn (nsfx : Bool) (l : List Ph) : Bool := nsfx && hasSite45 l

/-- The nasal a stop receives at a 45 site. -/
def stop45Nasal (x : Ph) : Option Ph :=
  match x with
  | stop p _ _ => some (nasal p)
  | _ => none

/-- Obligatory 8.4.45: the alternative of Tripadi2's `anunasikaAlt`, applied at every
site in one pass. -/
def anunasika45 : List Ph → List Ph
  | [] => []
  | x :: xs => (if site45 x xs then (stop45Nasal x).getD x else x) :: anunasika45 xs

/-- The sūtra id of a rule. -/
def Rule.sutraId : Rule → String
  | .ob id _ => id
  | .opt id _ => id

/-- Promote the optional 8.4.45 slot to an obligatory rule when `v` holds.  The rule
list keeps its order; only the status of that one slot changes. -/
def promote45 (v : Bool) : List Rule → List Rule
  | [] => []
  | .opt id a :: rs =>
    (if v && id == "8.4.45" then .ob id anunasika45 else .opt id a) :: promote45 v rs
  | r :: rs => r :: promote45 v rs

/-- A Boolean split helper: neither disjunct of `(a || b) = false` can hold alone. -/
theorem or_false_split : ∀ (a b : Bool), (a || b) = false → a = false ∧ b = false := by
  intro a b hab
  cases a with
  | false =>
    cases b with
    | false => exact ⟨rfl, rfl⟩
    | true =>
      exfalso
      have hc : true = false := hab
      cases hc
  | true =>
    exfalso
    have hc : true = false := hab
    cases hc

/-- If no site begins a cons cell, neither component holds. -/
theorem hasSite45_cons_false : ∀ (x : Ph) (xs : List Ph),
    hasSite45 (x :: xs) = false → site45 x xs = false ∧ hasSite45 xs = false :=
  fun x xs h => or_false_split (site45 x xs) (hasSite45 xs)
    (by simpa [hasSite45] using h)

/-- Promotion with `false` is the identity on rule lists. -/
theorem promote45_off : ∀ (rs : List Rule), promote45 false rs = rs := by
  intro rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | ob id f => simp [promote45, ih]
    | opt id a => simp [promote45, ih]

/-- Under the vārttika the 8.4.45 slot becomes obligatory; without it, it stays
optional. -/
theorem promote45_status_flip :
    promote45 true [.opt "8.4.45" anunasikaAlt] = [.ob "8.4.45" anunasika45] ∧
    promote45 false [.opt "8.4.45" anunasikaAlt] = [.opt "8.4.45" anunasikaAlt] := by
  simp [promote45]

/-- **Rule-order theorem**: promotion preserves rule order — the sūtra ids are
unchanged, position by position. -/
theorem promote45_sutras : ∀ (v : Bool) (rs : List Rule),
    (promote45 v rs).map Rule.sutraId = rs.map Rule.sutraId := by
  intro v rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | ob id f => simp [promote45, Rule.sutraId, ih]
    | opt id a => simp only [promote45, List.map_cons, ih]; split <;> rfl

/-- The vārttika firing implies a 45 site is present. -/
theorem varttika_on_implies_site : ∀ (nsfx : Bool) (l : List Ph),
    varttikaOn nsfx l = true → hasSite45 l = true := by
  intro nsfx l h
  simp only [varttikaOn, Bool.and_eq_true] at h
  exact h.2

/-- Without a site, the obligatory scan is the identity. -/
theorem anunasika45_no_site : ∀ (l : List Ph), hasSite45 l = false → anunasika45 l = l
  | [], _ => rfl
  | x :: xs, h => by
    have hc := hasSite45_cons_false x xs h
    have hstep : anunasika45 (x :: xs) = x :: anunasika45 xs := by
      simp [anunasika45, hc.1]
    rw [hstep, anunasika45_no_site xs hc.2]

/-- The obligatory scan substitutes segment for segment. -/
theorem anunasika45_length : ∀ (l : List Ph), (anunasika45 l).length = l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih => simp [anunasika45, ih]

/-- At a 45 site, the forced map offers exactly Tripadi2's alternative. -/
theorem anunasika45_agrees_with_alt : ∀ (p : Place) (vd asp : Bool) (xs : List Ph),
    anunasikaAlt none (stop p vd asp) xs = some (nasal p) ↔
    site45 (stop p vd asp) xs = true := by
  intro p vd asp xs
  have key : ∀ (g : Bool),
      (if g then some (nasal p) else none) = some (nasal p) ↔ g = true := by
    intro g
    cases g <;> simp
  simp only [anunasikaAlt, site45]
  exact key (padaEnd xs && nextIs isNasal xs)

/-- An obligatory 8.4.45 has a single outcome. -/
theorem obligatory_45_unique : ∀ (l : List Ph),
    derive [.ob "8.4.45" anunasika45] l = [anunasika45 l] := by
  intro l
  simp [derive, Rule.apply]

/-! ## Extended rule list, derivations, traces -/

/-- The extended pipeline's rules in sūtra order: `Tripadi2`'s list with 8.2.36 ff.
and 8.4.4 ff. inserted (inert while their flags are off) and 8.4.59 added. -/
def baseRules (root lex samjn : Bool) : List Rule :=
  [.ob "8.2.30" kutva, .ob "8.2.36 ff." (retro836 root), .ob "8.2.39" jastva,
   .ob "8.3.23" anusvara823, .ob "8.3.34" visarga2, .opt "8.3.36-37" visargaAlt,
   .ob "8.4.1-3" (natvaC samjn), .ob "8.4.4 ff." (natvaLex lex), .ob "8.4.40" scutva,
   .ob "8.4.41" stutva2, .opt "8.4.45" anunasikaAlt, .ob "8.4.55" cartva,
   .opt "8.4.56" avasanaAlt, .ob "8.4.59" homorganic, .opt "8.4.63" chatvaAlt]

/-- The full pipeline: `baseRules` with the 8.4.45 slot promoted when the vārttika
holds of the input `l`. -/
def rulesV (root lex nsfx samjn : Bool) (l : List Ph) : List Rule :=
  promote45 (varttikaOn nsfx l) (baseRules root lex samjn)

/-- Derive the obligatory form of an IAST string. -/
def run3 (root lex nsfx samjn : Bool) (s : String) : String :=
  render (obligatory (rulesV root lex nsfx samjn (iast s)) (iast s))

/-- The obligatory rules that changed the form, in order. -/
def fired3 (root lex nsfx samjn : Bool) (s : String) : List String :=
  traceOb (rulesV root lex nsfx samjn (iast s)) (iast s)

/-- All derived forms, rendered, without repetitions. -/
def outputs3 (root lex nsfx samjn : Bool) (s : String) : List String :=
  ((derive (rulesV root lex nsfx samjn (iast s)) (iast s)).map render).eraseDups

/-! ## Rule order and the sūtra census -/

/-- The sūtra ids of the extended pipeline, in application order. -/
def ruleIds : List String :=
  ["8.2.30", "8.2.36 ff.", "8.2.39", "8.3.23", "8.3.34", "8.3.36-37", "8.4.1-3",
   "8.4.4 ff.", "8.4.40", "8.4.41", "8.4.45", "8.4.55", "8.4.56", "8.4.59", "8.4.63"]

theorem base_sutraIds : ∀ (root lex samjn : Bool),
    (baseRules root lex samjn).map Rule.sutraId = ruleIds := by
  intro root lex samjn
  rfl

/-- The id layout survives promotion, for every instantiation. -/
theorem rulesV_sutraIds : ∀ (root lex nsfx samjn : Bool) (l : List Ph),
    (rulesV root lex nsfx samjn l).map Rule.sutraId = ruleIds := by
  intro root lex nsfx samjn l
  simp only [rulesV]
  rw [promote45_sutras]
  exact base_sutraIds root lex samjn

/-- **8.4.45 holds slot 10** in every instantiation; the rules after it are exactly
8.4.55, 8.4.56, 8.4.59, 8.4.63.  The vārttika changes 8.4.45's modality, never its
place in the order. -/
theorem order_8445_slot :
    ruleIds.take 10 = ["8.2.30", "8.2.36 ff.", "8.2.39", "8.3.23", "8.3.34", "8.3.36-37",
      "8.4.1-3", "8.4.4 ff.", "8.4.40", "8.4.41"] ∧
    ruleIds.drop 10 = ["8.4.45", "8.4.55", "8.4.56", "8.4.59", "8.4.63"] := by decide

/-! ## Regression derivations (kernel-checked) -/

theorem varttika_condition : varttikaOn true (iast "etat murāriḥ") = true ∧
    varttikaOn false (iast "etat murāriḥ") = false ∧
    hasSite45 (iast "rāmam tanūte") = false := by decide

/-- Vārttika inactive: 8.4.45 stays optional and both derivations survive (as in
`Tripadi2.etan_murarih`). -/
theorem varttika_off_keeps_option :
    outputs3 false false false false "etat murāriḥ" = ["etad murāriḥ", "etan murāriḥ"] ∧
    fired3 false false false false "etat murāriḥ" = ["8.2.39"] := by decide

/-- **The vārttika**: with the nasal-suffix flag on, the non-nasal derivation of *etat
murāriḥ* disappears — 8.4.45 applies, and the trace records it. -/
theorem varttika_makes_8445_obligatory :
    outputs3 false false true false "etat murāriḥ" = ["etan murāriḥ"] ∧
    fired3 false false true false "etat murāriḥ" = ["8.2.39", "8.4.45"] := by decide

/-- Promotion fired in the pipeline but kept the order. -/
theorem varttika_promotion_keeps_order :
    (rulesV false false true false (iast "etat murāriḥ")).map Rule.sutraId = ruleIds := by
  decide

/-- 8.2.36 ff. under the root flag (synthetic flag data). -/
theorem retro836_flagged : render (retro836 true (iast "aci")) = "aṭi" ∧
    render (retro836 true (iast "aśva")) = "aṣva" := by decide

/-- Without the flag, 8.2.36 ff. round-trips the input. -/
theorem retro836_unflagged : render (retro836 false (iast "aci")) = "aci" := by decide

/-- 8.4.4 ff. under the lexical flag, standalone and through the pipeline. -/
theorem natvaLex_flagged : render (natvaLex true (iast "tanava")) = "taṇava" ∧
    outputs3 false true false false "tanava" = ["taṇava"] := by decide

/-- 8.4.59 standalone: anusvāra before a velar stop becomes `ṅ`. -/
theorem homorganic_before_velar : homorganic (iast "saṃgaccha") = iast "saṅgaccha" := by
  decide

/-- 8.3.23 feeds 8.4.59: the anusvāra it creates becomes the homorganic nasal
(pūrvatrāsiddham: the later rule sees the earlier rule's output). -/
theorem anusvara823_feeds_8459 : run3 false false false false "rāmam tanūte" = "rāman tanūte" ∧
    fired3 false false false false "rāmam tanūte" = ["8.3.23", "8.4.59"] := by decide

/-- With every flag off and the vārttika inactive, the extended pipeline reproduces
Tripadi2's outputs and traces on the whole regression list. -/
theorem agrees_with_tripadi2 :
    List.all ["rāmāyana", "brāhmana", "brahman", "brahmanā", "pitṝnām", "arcanā",
      "darśana", "rathena", "tat ca", "rāmaḥ ca", "yajna", "praśna", "tat-ṭīkā", "iṣta",
      "vāc", "sat-cit", "sat-kāra", "rāmam vande", "rāmaḥ śete", "rāmaḥ karoti",
      "rāmaḥ paṭhati", "vāsaḥ kṣaumam", "śūrpa-nakhā", "ṛc-ayana", "madhuliṭ tarati",
      "ṣaṭ-nām", "bhavān ṣaṇḍe", "tat ṣaṣṭham", "tat śivaḥ", "vacti", "vāc-īśa"]
      (fun s => outputs3 false false false false s == Scripture.Vedic.Tripadi2.outputs false s ∧
        fired3 false false false false s == Scripture.Vedic.Tripadi2.fired2 false s) = true := by
  decide

/-! ## Sūtra census -/

/-- The sūtra numbers newly covered here (family labels for the ranges; the vārttika
on 8.4.45 carries no new number, and the skipped items are excluded). -/
def addedSutras : List String := ["8.2.36", "8.4.4", "8.4.59"]

/-- Every sūtra of `Tripadi` and `Tripadi2`, plus the new ones. -/
def sutras : List String := Scripture.Vedic.Tripadi2.sutras ++ addedSutras

theorem extends_base : Scripture.Vedic.Tripadi2.sutras.all (sutras.contains ·) = true := by
  decide

theorem addedSutras_count : addedSutras.length = 3 := rfl

theorem sutras_count : sutras.length = 25 := rfl

end Scripture.Vedic.Tripadi3