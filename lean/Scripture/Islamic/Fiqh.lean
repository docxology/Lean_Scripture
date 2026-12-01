import Scripture.Core.Logic.Horn

/-!
# Layer 3 — Executable fiqh: Horn chapters, the purity automaton, *al-sabr wa al-taqsīm*

Three engines, all decidable and all checked by the kernel:

1. **Prayer validity as a Horn chapter.** The four obligatory acts of *wuḍūʾ*
   named in Q 5:6 (wash the face, wash the arms to the elbows, wipe the head,
   wash the feet to the ankles) yield *wuḍūʾ*; *wuḍūʾ*, facing the *qibla*, the
   entry of the prayer time, covering the *ʿawra* and intention (*niyya*) yield
   validity.  By `Horn.close_add_comm` the verdict does not depend on the order
   in which these facts are established, and by `Horn.toDFA` the chapter is a
   finite automaton.
2. **The ritual-purity automaton.** States *ṭāhir* / minor impurity (*ḥadath
   aṣghar*) / major impurity (*janāba*); events *wuḍūʾ*, *ghusl*, minor and major
   nullifiers.  Whether *ghusl* also lifts minor impurity is an explicit madhhab
   parameter.  Invariant: after a major nullifier, no amount of *wuḍūʾ* alone
   permits prayer.
3. ***Al-sabr wa al-taqsīm* (probing and division).** Candidate ratios legis
   (*ʿilal*) are enumerated and eliminated against attested cases; the classic
   wine example leaves exactly intoxication (*iskār*) — on the majority view
   that intoxicating date-wine (*nabīdh*) is prohibited.

Layer: **L3**.
-/

namespace Scripture.Islamic.Fiqh

open Scripture.Core.Logic.Horn

/-! ## 1. Prayer validity -/

/-- Atom indices. -/
def washedFace : Fin 10 := 0
def washedArms : Fin 10 := 1
def wipedHead : Fin 10 := 2
def washedFeet : Fin 10 := 3
def wudu : Fin 10 := 4
def qibla : Fin 10 := 5
def timeEntered : Fin 10 := 6
def awraCovered : Fin 10 := 7
def niyya : Fin 10 := 8
def prayerValid : Fin 10 := 9

def prayerChapter : List (Clause 10) :=
  [⟨[washedFace, washedArms, wipedHead, washedFeet], wudu⟩,
   ⟨[wudu, qibla, timeEntered, awraCovered, niyya], prayerValid⟩]

/-- Facts from a list. -/
def factsOf (l : List (Fin 10)) : Facts 10 := fun a => l.contains a

/-- All conditions met: the prayer is valid. -/
theorem valid_when_all_conditions :
    close prayerChapter (factsOf [washedFace, washedArms, wipedHead, washedFeet, qibla,
      timeEntered, awraCovered, niyya]) prayerValid = true := by decide

/-- Omitting the wiping of the head (one of the four Qurʾānic *farāʾiḍ*) voids *wuḍūʾ*
and hence the prayer. -/
theorem invalid_without_wiping_head :
    close prayerChapter (factsOf [washedFace, washedArms, washedFeet, qibla,
      timeEntered, awraCovered, niyya]) prayerValid = false := by decide

/-- The chapter as an automaton reading established facts in any order. -/
def prayerDFA := toDFA prayerChapter prayerValid

example : prayerDFA.accept (prayerDFA.run [niyya, washedFeet, qibla, washedFace, awraCovered,
    wipedHead, timeEntered, washedArms]) = true := by decide

/-- Order independence, instantiated: establishing facts in either order agrees. -/
theorem prayer_order_independent (s : Facts 10) (a b : Fin 10) :
    close prayerChapter (add (close prayerChapter (add s a)) b) =
    close prayerChapter (add (close prayerChapter (add s b)) a) :=
  close_add_comm prayerChapter s a b

/-! ## 2. Ritual-purity automaton -/

inductive PState | tahir | minor | major
  deriving DecidableEq, Repr

inductive PEvent | doWudu | doGhusl | minorNullifier | majorNullifier
  deriving DecidableEq, Repr

/-- Transition function; `ghuslLiftsMinor` is the madhhab parameter. -/
def ptrans (ghuslLiftsMinor : Bool) : PState → PEvent → PState
  | _, .majorNullifier => .major
  | .tahir, .minorNullifier => .minor
  | s, .minorNullifier => s
  | .minor, .doWudu => .tahir
  | s, .doWudu => s
  | .major, .doGhusl => if ghuslLiftsMinor then .tahir else .minor
  | .minor, .doGhusl => if ghuslLiftsMinor then .tahir else .minor
  | .tahir, .doGhusl => .tahir

def prayerPermitted : PState → Bool | .tahir => true | _ => false

def prun (g : Bool) (s : PState) (es : List PEvent) : PState := es.foldl (ptrans g) s

/-- **Invariant.** From major impurity, any sequence of *wuḍūʾ* and minor
nullifiers alone leaves one in major impurity: prayer stays impermissible. -/
theorem wudu_never_lifts_janaba (g : Bool) :
    ∀ es : List PEvent, (∀ e ∈ es, e = .doWudu ∨ e = .minorNullifier) →
      prun g .major es = .major
  | [], _ => rfl
  | e :: es, h => by
    have he := h e (List.mem_cons_self ..)
    have hes : ∀ e ∈ es, e = .doWudu ∨ e = .minorNullifier :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases he with rfl | rfl <;> exact wudu_never_lifts_janaba g es hes

/-- *Ghusl* followed by *wuḍūʾ* restores purity under either madhhab setting. -/
theorem ghusl_then_wudu_restores (g : Bool) :
    prayerPermitted (prun g .major [.doGhusl, .doWudu]) = true := by
  cases g <;> decide

/-- The madhhab parameter is load-bearing: with it off, *ghusl* alone does not suffice. -/
theorem ghusl_alone_depends_on_madhhab :
    prayerPermitted (prun true .major [.doGhusl]) = true ∧
    prayerPermitted (prun false .major [.doGhusl]) = false := by decide

/-! ## 3. *Al-sabr wa al-taqsīm* -/

/-- Candidate properties in the wine example. -/
inductive Prop' | liquid | fromGrapes | intoxicating
  deriving DecidableEq, Repr

/-- An attested case: which properties it has and whether it is prohibited. -/
structure Case where
  name : String
  has : List Prop'
  prohibited : Bool

/-- A candidate survives if it is present in every prohibited case and absent from
every permitted case (*ṭard* and *ʿaks*: co-presence and co-absence). -/
def survives (cases : List Case) (c : Prop') : Bool :=
  cases.all fun k => (k.has.contains c) == k.prohibited

def sabrTaqsim (cands : List Prop') (cases : List Case) : List Prop' :=
  cands.filter (survives cases)

def wineCases : List Case :=
  [⟨"grape wine (khamr)", [.liquid, .fromGrapes, .intoxicating], true⟩,
   ⟨"fresh grape juice", [.liquid, .fromGrapes], false⟩,
   ⟨"intoxicating date-wine (nabīdh), majority view", [.liquid, .intoxicating], true⟩,
   ⟨"water", [.liquid], false⟩]

/-- Probing and division leaves exactly intoxication as the *ʿilla*. -/
theorem illa_is_intoxication :
    sabrTaqsim [.liquid, .fromGrapes, .intoxicating] wineCases = [.intoxicating] := by decide

/-- With only *khamr* and water on record, the method cannot separate grape-origin
from intoxication: the inference is only as strong as the case base.  Either the
fresh-juice case (grapes without prohibition) or the date-wine case (prohibition
without grapes) suffices to eliminate grape-origin. -/
theorem underdetermined_with_two_cases :
    sabrTaqsim [.liquid, .fromGrapes, .intoxicating]
      [⟨"grape wine (khamr)", [.liquid, .fromGrapes, .intoxicating], true⟩,
       ⟨"water", [.liquid], false⟩] = [.fromGrapes, .intoxicating] := by
  decide

end Scripture.Islamic.Fiqh
