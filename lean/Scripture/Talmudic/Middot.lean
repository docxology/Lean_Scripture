/-!
# Layer 3 — Rabbi Ishmael's hermeneutical rules as inference schemes

The *baraita* of Rabbi Ishmael lists thirteen rules (*middot*) by which the Torah
is interpreted.  This module formalizes five of them as inference schemes over
explicit data, so that what each rule licenses — and what it does not — is a
theorem rather than a gloss.

* **Kal va-ḥomer** (a fortiori) with the **dayyo** cap ("it suffices that what is
  derived be like its source").  A penalty `p` known for a case of severity `lo`
  is projected to a case of severity `hi ≥ lo`.  Without *dayyo* the projection
  scales with severity; with *dayyo* it is capped at the source penalty.
  `dayyo_exact`: for any stricter case the capped inference returns *exactly*
  the source penalty; `no_dayyo_exceeds`: the uncapped one can exceed it.  The
  Miriam case (Num 12:14, as analysed in the Talmud) is the instance: a father's
  rebuke carries seven days' shame, so the uncapped inference from the weightier
  divine rebuke gives fourteen, and *dayyo* restores seven (`miriam_uncapped`,
  `miriam_dayyo`).
* **Gezerah shavah** (transfer by a shared term).  For a fixed term, "both verses
  contain the term" is a partial equivalence relation, and transfer of a law is a
  congruence for it (`transfer_congr`).  Across distinct terms the relation is not
  transitive (`sharesSome_not_transitive`): two links through different words do
  not compose into one.
* **Binyan av** (a paradigm generalised).  A law stated for a paradigm extends to
  every case that has the paradigm's relevant features.  The extension is
  conservative (`binyan_extends`), antitone in the set of relevant features
  (`binyan_antitone`), and empty when the paradigm itself lacks the law
  (`binyan_needs_paradigm`).
* **Kelal u-ferat** (a general term followed by a particular: only the
  particular) and **perat u-khelal** (a particular followed by a general: the
  general adds).  The two orders give the same extension exactly when the
  particular already exhausts the general (`orders_coincide_iff`).  The standard
  examples: Lev 1:2 ("from the animals — from the herd and from the flock")
  excludes the wild animal (`lev_1_2`), while Exod 22:9 in Hebrew numbering ("a
  donkey or an ox or a sheep — or any animal") includes it (`exod_22_9`).

Not modelled: the other eight rules (among them *klal she-hu tzarikh li-ferat*,
*davar ha-lamed me-inyano*, and the rule for two contradicting verses), the
restriction that a *gezerah shavah* must be received from one's teacher, and the
Talmudic debates over which severities count as "weightier".

Layer: **L3**.
-/

namespace Scripture.Talmudic.Middot

/-! ## Kal va-ḥomer and dayyo -/

/-- Proportional a fortiori: the penalty `p` known at severity `lo` projected to
severity `hi`. -/
def scaled (lo hi p : Nat) : Nat := p * hi / lo

/-- *Kal va-ḥomer*, optionally capped by *dayyo*. -/
def kvh : Bool → Nat → Nat → Nat → Nat
  | true, lo, hi, p => min (scaled lo hi p) p
  | false, lo, hi, p => scaled lo hi p

/-- *Dayyo* is a cap: the derived penalty never exceeds the source's. -/
theorem dayyo_cap (lo hi p : Nat) : kvh true lo hi p ≤ p :=
  Nat.min_le_right _ _

/-- The a fortiori never weakens: from a lighter case to a weightier one the
uncapped projection is at least the source penalty. -/
theorem kvh_ge_source {lo hi p : Nat} (hlo : 0 < lo) (h : lo ≤ hi) : p ≤ kvh false lo hi p := by
  show p ≤ p * hi / lo
  rw [Nat.le_div_iff_mul_le hlo]
  exact Nat.mul_le_mul_left p h

/-- The uncapped projection is monotone in the severity of the derived case. -/
theorem kvh_mono {lo hi hi' p : Nat} (h : hi ≤ hi') : kvh false lo hi p ≤ kvh false lo hi' p :=
  Nat.div_le_div_right (Nat.mul_le_mul_left p h)

/-- **Dayyo is exact**: for any weightier case, the capped inference yields
precisely the source penalty — "it suffices that the derived be like its source". -/
theorem dayyo_exact {lo hi p : Nat} (hlo : 0 < lo) (h : lo ≤ hi) : kvh true lo hi p = p :=
  Nat.min_eq_right (kvh_ge_source (p := p) hlo h)

/-- Without *dayyo* the derived penalty can exceed the source's. -/
theorem no_dayyo_exceeds : ∃ lo hi p, kvh false lo hi p > p :=
  ⟨1, 2, 7, by decide⟩

/-- Num 12:14: a father's rebuke would bring seven days' shame; the divine rebuke
is weightier (modelled as twice the severity), so the uncapped inference gives
fourteen days. -/
theorem miriam_uncapped : kvh false 1 2 7 = 14 := by decide

/-- …and *dayyo* restores the seven days the verse in fact prescribes. -/
theorem miriam_dayyo : kvh true 1 2 7 = 7 := by decide

/-! ## Gezerah shavah -/

section GezerahShavah

variable {n m : Nat} (occurs : Fin n → Fin m → Bool)

/-- Verses `a` and `b` both contain the term `t`. -/
def Shares (t : Fin m) (a b : Fin n) : Prop := occurs a t = true ∧ occurs b t = true

instance (t : Fin m) (a b : Fin n) : Decidable (Shares occurs t a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem shares_symm {t : Fin m} {a b : Fin n} (h : Shares occurs t a b) : Shares occurs t b a :=
  ⟨h.2, h.1⟩

theorem shares_trans {t : Fin m} {a b c : Fin n} (h₁ : Shares occurs t a b) (h₂ : Shares occurs t b c) :
    Shares occurs t a c :=
  ⟨h₁.1, h₂.2⟩

/-- Transfer of a law through the term `t`: a verse containing `t` receives the
law if any verse containing `t` has it. -/
def transfer (t : Fin m) (law : Fin n → Bool) (b : Fin n) : Bool :=
  law b || (occurs b t && (List.finRange n).any fun a => occurs a t && law a)

/-- The transfer is a congruence for the shared-term relation: verses linked by
`t` end up with the same law. -/
theorem transfer_congr {t : Fin m} {a b : Fin n} (law : Fin n → Bool) (h : Shares occurs t a b) :
    transfer occurs t law a = transfer occurs t law b := by
  have key : ∀ c, occurs c t = true →
      transfer occurs t law c = (List.finRange n).any fun a => occurs a t && law a := by
    intro c hc
    unfold transfer
    rw [hc, Bool.true_and]
    cases hlaw : law c
    · simp
    · simp only [Bool.true_or]
      symm
      rw [List.any_eq_true]
      exact ⟨c, List.mem_finRange c, by simp [hc, hlaw]⟩
  rw [key a h.1, key b h.2]

/-- Transfer never removes a law. -/
theorem transfer_extends (t : Fin m) (law : Fin n → Bool) (b : Fin n) (h : law b = true) :
    transfer occurs t law b = true := by
  simp [transfer, h]

/-- The two verses share *some* term. -/
def SharesSome (a b : Fin n) : Prop := ∃ t, Shares occurs t a b

end GezerahShavah

/-- Three verses and two terms: verse 0 has term 0, verse 1 has both, verse 2 has
term 1. -/
def chainOccurs : Fin 3 → Fin 2 → Bool
  | ⟨0, _⟩, ⟨0, _⟩ => true
  | ⟨1, _⟩, _ => true
  | ⟨2, _⟩, ⟨1, _⟩ => true
  | _, _ => false

/-- Across distinct terms, "shares a term with" is not transitive: two *gezerot
shavot* through different words do not compose into one. -/
theorem sharesSome_not_transitive :
    ¬ ∀ a b c : Fin 3, SharesSome chainOccurs a b → SharesSome chainOccurs b c →
        SharesSome chainOccurs a c := by
  intro h
  have h01 : SharesSome chainOccurs 0 1 := ⟨0, by decide, by decide⟩
  have h12 : SharesSome chainOccurs 1 2 := ⟨1, by decide, by decide⟩
  obtain ⟨t, ht⟩ := h 0 1 2 h01 h12
  revert ht
  revert t
  decide

/-! ## Binyan av -/

section BinyanAv

variable {C F : Type} (has : C → F → Prop)

/-- Case `c` has every relevant feature in `S`. -/
def Matches (S : F → Prop) (c : C) : Prop := ∀ f, S f → has c f

/-- *Binyan av*: the law of the paradigm `p` extends to every case matching its
relevant features. -/
def binyanAv (S : F → Prop) (p : C) (law : C → Prop) (c : C) : Prop :=
  law c ∨ (Matches has S c ∧ law p)

theorem binyan_extends {S : F → Prop} {p : C} {law : C → Prop} {c : C} (h : law c) :
    binyanAv has S p law c :=
  Or.inl h

/-- More relevant features, fewer extensions: the rule is antitone in `S`. -/
theorem binyan_antitone {S S' : F → Prop} (hS : ∀ f, S f → S' f) {p : C} {law : C → Prop} {c : C}
    (h : binyanAv has S' p law c) : binyanAv has S p law c := by
  rcases h with h | ⟨hm, hp⟩
  · exact Or.inl h
  · exact Or.inr ⟨fun f hf => hm f (hS f hf), hp⟩

/-- Without the law at the paradigm, the rule adds nothing. -/
theorem binyan_needs_paradigm {S : F → Prop} {p : C} {law : C → Prop} (hp : ¬ law p) (c : C) :
    binyanAv has S p law c ↔ law c := by
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact h
    · exact absurd h hp
  · exact Or.inl

/-- The paradigm's own features always match it, so it keeps its law. -/
theorem binyan_paradigm {S : F → Prop} {p : C} {law : C → Prop} (hS : Matches has S p) (h : law p) :
    binyanAv has S p law p :=
  Or.inr ⟨hS, h⟩

end BinyanAv

/-! ## Kelal u-ferat and perat u-khelal -/

section KelalPerat

variable {U : Type}

/-- General then particular: only what is in the particular (and the general). -/
def kelalUferat (G P : U → Bool) (x : U) : Bool := G x && P x

/-- Particular then general: the general adds to the particular. -/
def peratUkhelal (G P : U → Bool) (x : U) : Bool := P x || G x

/-- The two orders agree everywhere exactly when general and particular coincide,
that is, when the particular already exhausts the general. -/
theorem orders_coincide_iff (G P : U → Bool) :
    (∀ x, kelalUferat G P x = peratUkhelal G P x) ↔ ∀ x, G x = P x := by
  constructor
  · intro h x
    have := h x
    unfold kelalUferat peratUkhelal at this
    cases hg : G x <;> cases hp : P x <;> simp_all
  · intro h x
    unfold kelalUferat peratUkhelal
    rw [h x]
    cases P x <;> rfl

/-- *Kelal u-ferat* never exceeds the particular; *perat u-khelal* never falls
short of the general. -/
theorem kelal_le_perat (G P : U → Bool) (x : U) (h : kelalUferat G P x = true) :
    peratUkhelal G P x = true := by
  unfold kelalUferat at h
  unfold peratUkhelal
  simp only [Bool.and_eq_true] at h
  simp [h.2]

end KelalPerat

/-- Animals for the two standard examples. -/
inductive Animal | ox | sheep | goat | donkey | deer
  deriving DecidableEq, Repr

/-- *Behemah* read broadly ("any animal"), including the wild *ḥayyah*. -/
def anyAnimal : Animal → Bool := fun _ => true

/-- Lev 1:2: "from the herd and from the flock". -/
def herdOrFlock : Animal → Bool
  | .ox | .sheep | .goat => true
  | _ => false

/-- Exod 22:9 (Hebrew numbering): "a donkey or an ox or a sheep". -/
def listedChattels : Animal → Bool
  | .donkey | .ox | .sheep => true
  | _ => false

/-- Lev 1:2 is *kelal u-ferat*: the wild animal is excluded from the offering. -/
theorem lev_1_2 : kelalUferat anyAnimal herdOrFlock .deer = false ∧
    kelalUferat anyAnimal herdOrFlock .goat = true := by decide

/-- Exod 22:9 is *perat u-khelal*: "any animal" extends the list to the deer. -/
theorem exod_22_9 : peratUkhelal anyAnimal listedChattels .deer = true := by decide

/-- On these examples the two orders genuinely differ. -/
theorem orders_differ : kelalUferat anyAnimal herdOrFlock .deer ≠ peratUkhelal anyAnimal herdOrFlock .deer := by
  decide

end Scripture.Talmudic.Middot
