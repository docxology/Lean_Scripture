import Scripture.Core.Logic.Deontic

/-!
# Layer 3 — Mīmāṃsā deontics: the *śyena* controversy and specificity

**The *śyena*.** The Veda enjoins the *śyena* sacrifice on one who desires to
harm an enemy, and it also prohibits harm: *na hiṃsyāt sarvā bhūtāni* ("one
should not harm any living being").  Read in Standard Deontic Logic with
factual detachment, the two commands are inconsistent (`sdl_syena_collapse`).
The Mīmāṃsā analysis — the injunction states what is to be done *given* the
desire, the prohibition remains in force, and the performer incurs sin — is
consistent in preference-based dyadic semantics (`syena_consistent`), where
the conditioned obligation does not detach (`no_factual_detachment`) and the
performer's world is a violation of the prohibition (`syena_performer_violates`).

**Specificity.** The *agnīṣomīya* animal sacrifice is a *duty* (a fixed part of
the ritual), and a specific duty restricts the general prohibition within its
own domain; the *śyena* is *kāmya* (optional, desire-based) and restricts
nothing.  `violations` encodes this distinction and the kernel checks both
verdicts.

References: Ciabattoni, Freschi, Genco & Lellmann (TABLEAUX 2015) introduce the
logic bMDL; van Berkel, Ciabattoni, Freschi, Gulisano & Olszewski (JLLI 2023)
treat the deontic paradoxes; Ciabattoni, Dik & Freschi (JPL 2025) treat
"better-not" permissions.  This module is a semantic reconstruction in their
spirit, not a port of their sequent calculi.

Layer: **L3**.
-/

namespace Scripture.Vedic.Mimamsa

open Scripture.Core.Logic.Deontic

/-! ## SDL collapse -/

/-- With factual detachment, SDL makes the two Vedic commands jointly inconsistent. -/
theorem sdl_syena_collapse {W : Type} (F : SDLFrame W)
    (desire syena harm : W → Prop) (w : W)
    (hDesire : desire w)
    (hInj : desire w → O F syena w)             -- injunction, detached
    (hMeans : ∀ v, syena v → harm v)            -- the rite is a means of harming
    (hProh : O F (fun v => ¬ harm v) w) :       -- na hiṃsyāt
    False :=
  sdl_D F harm w ⟨sdl_mono F hMeans (hInj hDesire), hProh⟩

/-! ## Preference-based resolution -/

/-- Worlds: 0 = no desire, no rite, no harm; 1 = desire, rite, harm; 2 = desire, no rite, no harm. -/
def desire : Prop' 3 := fun w => w.val ≠ 0
def syena : Prop' 3 := fun w => w.val = 1
def harm : Prop' 3 := fun w => w.val = 1

/-- Ranking: the harmless, desireless world is best; given the desire, the rite
is the most *efficacious* course (the injunction ranks means to the end). -/
def M : PrefModel 3 := ⟨fun w => w.val⟩

/-- The rite necessarily harms. -/
theorem syena_harms : ∀ w, syena w = true → harm w = true := by decide

/-- **Consistency.** Both commands hold together, and there is no obligation of the absurd. -/
theorem syena_consistent :
    Obl M syena desire = true ∧ Obl M (neg harm) top = true ∧ Obl M bot top = false := by
  decide

/-- **No factual detachment.** In the desiring, performing world the unconditional
obligation to perform the rite does not follow. -/
theorem no_factual_detachment : desire 1 = true ∧ Obl M syena top = false := by decide

/-- **The performer sins.** The world in which the rite is performed violates the
standing prohibition. -/
theorem syena_performer_violates : syena 1 = true ∧ neg harm 1 = false ∧
    Obl M (neg harm) top = true := by decide

/-- Abstaining despite desire is a *better-not* situation for the rite: it remains
open, but the best world overall does not realize it. -/
theorem syena_better_not : betterNot M syena top = true := by decide

/-! ## Specificity: duties restrict prohibitions, desires do not -/

inductive Kind | nitya | kamya   -- obligatory duty vs. optional, desire-based rite
  deriving DecidableEq, Repr

/-- A conditional norm over worlds `Fin k`. -/
structure Norm (k : Nat) where
  name : String
  cond : Prop' k
  content : Prop' k
  kind : Kind

/-- A general prohibition is *excepted* at `w` when some *duty* applies at `w`
whose content falsifies the prohibition's content (lex specialis). -/
def excepted {k : Nat} (ns : List (Norm k)) (n : Norm k) (w : Fin k) : Bool :=
  ns.any fun m => m.kind == .nitya && m.cond w && m.content w && !n.content w

/-- Norms violated at `w` (condition holds, content fails, not excepted). -/
def violations {k : Nat} (ns : List (Norm k)) (w : Fin k) : List String :=
  (ns.filter fun n => n.cond w && !n.content w && !excepted ns n w).map (·.name)

/-- Worlds: 0 = ordinary life; 1 = agnīṣomīya rite with animal killing;
2 = śyena rite with harm to the enemy. -/
def inAgnisomiya : Prop' 3 := fun w => w.val = 1
def wantsHarm : Prop' 3 := fun w => w.val = 2
def killsOrHarms : Prop' 3 := fun w => w.val = 1 ∨ w.val = 2

def norms : List (Norm 3) :=
  [⟨"na hiṃsyāt (do not harm)", top, neg killsOrHarms, .nitya⟩,
   ⟨"agnīṣomīya: immolate the animal", inAgnisomiya, killsOrHarms, .nitya⟩,
   ⟨"śyena: one desiring harm should perform it", wantsHarm, killsOrHarms, .kamya⟩]

/-- In the *agnīṣomīya* the specific duty restricts the prohibition: no violation. -/
theorem agnisomiya_no_violation : violations norms 1 = [] := by decide

/-- In the *śyena* the optional rite restricts nothing: the prohibition is violated. -/
theorem syena_violation : violations norms 2 = ["na hiṃsyāt (do not harm)"] := by decide

/-- Ordinary life violates nothing. -/
theorem ordinary_no_violation : violations norms 0 = [] := by decide

end Scripture.Vedic.Mimamsa
