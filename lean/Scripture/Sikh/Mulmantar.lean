/-!
# Layer 4 — The Mūl Mantar and the opening of the Japji Sahib

The first unit of the committed `japji` shard (Guru Granth Sahib, aṅg 1) is the
Mūl Mantar:

> ੴ ਸਤਿ ਨਾਮੁ ਕਰਤਾ ਪੁਰਖੁ ਨਿਰਭਉ ਨਿਰਵੈਰੁ ਅਕਾਲ ਮੂਰਤਿ ਅਜੂਨੀ ਸੈਭੰ ਗੁਰ ਪ੍ਰਸਾਦਿ ॥

followed by the opening *slok*: ਆਦਿ ਸਚੁ ਜੁਗਾਦਿ ਸਚੁ ॥ ਹੈ ਭੀ ਸਚੁ ਨਾਨਕ ਹੋਸੀ ਭੀ ਸਚੁ ॥
("True in the beginning, true through the ages; true now, Nanak, and true
hereafter"), and pauṛī 1: ਸੋਚੈ ਸੋਚਿ ਨ ਹੋਵਈ ਜੇ ਸੋਚੀ ਲਖ ਵਾਰ ("by thinking it is not
reached, though one think a hundred thousand times").

What is formalised, and what is not:

* **Ik (੧) as a premise, not an axiom.** "One" is read as *exactly one*
  (`Ik`: existence and uniqueness of the creator, ਕਰਤਾ ਪੁਰਖੁ).  It is a hypothesis
  of every theorem that uses it.  `ik_satisfiable` gives a model, and
  `ik_not_valid` gives models with no creator and with two, so the premise is
  substantive.  Under it, any two creators coincide (`ik_unique`) and an
  attribute of the creator holds of whatever is the creator (`ik_transfer`).
* **The opening slok is a claim of eternity.** Truth at the four named times is
  truth at every time (`slok_iff_always`), and *akāl* (timeless) read as
  invariance under change of time turns truth *now* into truth *always*, for any
  type of times (`akal_now_always`, `always_akal`).
* **Pauṛī 1's argument form.** A method that preserves an invariant excluding
  the goal fails however often it is repeated (`repetition_never_reaches`,
  general); "a hundred thousand times" is an instance (`lakh_var`).  This is a
  reading of the pauṛī's logical form, not of its theology of *hukam*.
* The nine attributes are recorded in textual order, three of them privative
  (*nir-*, *a-*: without fear, without enmity, unborn).

Not modelled: the theology of *nām* and *hukam*, the pauṛīs after the first, and
any claim about the meaning of ੴ beyond the numeral ੧.

Layer: **L4** (doctrinal kernel; the premise is a hypothesis, no custom axioms).
-/

namespace Scripture.Sikh.Mulmantar

/-! ## The nine attributes, in textual order -/

inductive Attr
  | ikOankar     -- ੴ  one, Oaṅkār
  | satNam       -- ਸਤਿ ਨਾਮੁ  truth is the name
  | kartaPurakh  -- ਕਰਤਾ ਪੁਰਖੁ  creator-being
  | nirbhau      -- ਨਿਰਭਉ  without fear
  | nirvair      -- ਨਿਰਵੈਰੁ  without enmity
  | akalMurat    -- ਅਕਾਲ ਮੂਰਤਿ  timeless form
  | ajuni        -- ਅਜੂਨੀ  unborn
  | saibhang     -- ਸੈਭੰ  self-existent
  | gurPrasad    -- ਗੁਰ ਪ੍ਰਸਾਦਿ  by the Guru's grace
  deriving DecidableEq, Repr

def mulMantar : List Attr :=
  [.ikOankar, .satNam, .kartaPurakh, .nirbhau, .nirvair, .akalMurat, .ajuni, .saibhang, .gurPrasad]

/-- Privative attributes: formed with *nir-* or *a-*. -/
def Attr.privative : Attr → Bool
  | .nirbhau | .nirvair | .ajuni => true
  | _ => false

theorem mul_mantar_shape :
    mulMantar.length = 9 ∧ (mulMantar.filter Attr.privative).length = 3 ∧
    mulMantar.head? = some .ikOankar ∧ mulMantar.Nodup := by decide

/-! ## Ik: exactly one creator, as a premise -/

/-- **Ik (੧)**: there is exactly one creator. -/
def Ik {B : Type} (karta : B → Prop) : Prop := ∃ b, karta b ∧ ∀ b', karta b' → b' = b

theorem ik_unique {B : Type} {karta : B → Prop} (h : Ik karta) {x y : B}
    (hx : karta x) (hy : karta y) : x = y := by
  obtain ⟨b, _, hu⟩ := h
  rw [hu x hx, hu y hy]

/-- An attribute of the creator is an attribute of whatever is the creator. -/
theorem ik_transfer {B : Type} {karta A : B → Prop} (h : Ik karta) {x : B} (hx : karta x)
    (hA : A x) : ∀ y, karta y → A y := by
  intro y hy
  rw [ik_unique h hy hx]
  exact hA

/-- Privative attributes as absent relations: *nirvair* is enmity toward none. -/
def Nirvair {B : Type} (enmity : B → B → Prop) (x : B) : Prop := ∀ y, ¬ enmity x y

theorem nirvair_transfer {B : Type} {karta : B → Prop} {enmity : B → B → Prop} (h : Ik karta)
    {x : B} (hx : karta x) (hn : Nirvair enmity x) : ∀ y, karta y → Nirvair enmity y :=
  ik_transfer (A := Nirvair enmity) h hx hn

/-- The premise has a model. -/
theorem ik_satisfiable : Ik (fun _ : Unit => True) := ⟨(), trivial, fun _ _ => rfl⟩

/-- The premise is not a logical truth: it fails with no creator and with two. -/
theorem ik_not_valid : ¬ Ik (fun _ : Unit => False) ∧ ¬ Ik (fun _ : Bool => True) := by
  refine ⟨fun ⟨_, h, _⟩ => h, fun ⟨b, _, hu⟩ => ?_⟩
  have h1 := hu true trivial
  have h2 := hu false trivial
  rw [← h2] at h1
  cases h1

/-! ## The opening slok: true at every time -/

/-- The four times named in the slok: ਆਦਿ, ਜੁਗਾਦਿ, ਹੈ, ਹੋਸੀ. -/
inductive Era | adi | jugadi | hai | hosi
  deriving DecidableEq, Repr

theorem slok_iff_always (sach : Era → Prop) :
    (sach .adi ∧ sach .jugadi ∧ sach .hai ∧ sach .hosi) ↔ ∀ e, sach e := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ e; cases e <;> assumption
  · intro h; exact ⟨h _, h _, h _, h _⟩

/-- *Akāl*: invariance under any change of time. -/
def Akal {T : Type} (P : T → Prop) : Prop := ∀ t t', P t ↔ P t'

/-- Timeless and true now, hence true always — for any type of times. -/
theorem akal_now_always {T : Type} (P : T → Prop) (now : T) (h : Akal P) (hn : P now) :
    ∀ t, P t := fun t => (h now t).mp hn

theorem always_akal {T : Type} (P : T → Prop) (h : ∀ t, P t) : Akal P :=
  fun t t' => ⟨fun _ => h t', fun _ => h t⟩

/-- The slok follows from timelessness plus truth now (ਹੈ ਭੀ ਸਚੁ). -/
theorem slok_from_akal (sach : Era → Prop) (h : Akal sach) (hn : sach .hai) :
    sach .adi ∧ sach .jugadi ∧ sach .hai ∧ sach .hosi :=
  (slok_iff_always sach).mpr (akal_now_always sach .hai h hn)

/-! ## Pauṛī 1: repetition does not reach -/

/-- A method preserving an invariant that excludes the goal never reaches it,
however many times it is applied. -/
theorem repetition_never_reaches {S : Type} (step : S → S) (Inv Goal : S → Prop)
    (hstep : ∀ s, Inv s → Inv (step s)) (hexcl : ∀ s, Inv s → ¬ Goal s) (s₀ : S) (h₀ : Inv s₀) :
    ∀ n, ¬ Goal (Nat.repeat step n s₀) := by
  intro n
  apply hexcl
  induction n with
  | zero => exact h₀
  | succ n ih => exact hstep _ ih

/-- ਲਖ (*lakh*): a hundred thousand. -/
def lakh : Nat := 100000

/-- ਜੇ ਸੋਚੀ ਲਖ ਵਾਰ: thought repeated a hundred thousand times. -/
theorem lakh_var {S : Type} (soch : S → S) (Inv Goal : S → Prop)
    (hstep : ∀ s, Inv s → Inv (soch s)) (hexcl : ∀ s, Inv s → ¬ Goal s) (s₀ : S) (h₀ : Inv s₀) :
    ¬ Goal (Nat.repeat soch lakh s₀) :=
  repetition_never_reaches soch Inv Goal hstep hexcl s₀ h₀ lakh

/-! ## The traditional outline of the Japji Sahib -/

/-- Mūl Mantar, opening slok, the thirty-eight pauṛīs, closing slok.  The
committed shard addresses lines by aṅg, so this outline is recorded as the
traditional structure, not checked against the shard. -/
inductive Part | mulMantar | openingSlok | pauri (n : Nat) | closingSlok
  deriving DecidableEq, Repr

def japjiOutline : List Part :=
  [.mulMantar, .openingSlok] ++ (List.range 38).map (fun k => .pauri (k + 1)) ++ [.closingSlok]

theorem japji_outline_shape :
    japjiOutline.length = 41 ∧ japjiOutline.head? = some .mulMantar ∧
    japjiOutline.getLast? = some .closingSlok ∧ japjiOutline.Nodup := by decide

end Scripture.Sikh.Mulmantar
