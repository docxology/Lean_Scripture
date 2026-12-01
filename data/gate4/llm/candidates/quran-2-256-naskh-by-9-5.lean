/- gate4
id: quran-2-256-naskh-by-9-5
tradition: islamic
debate: Is Q 2:256 ("no compulsion in religion") abrogated by the later sword verse Q 9:5? Abrogation by chronology under total, restricted and disjoint readings
claimed_layer: 3
proposer: language-model subagent (single-shot, unverified)
expected: none
anchors:
- shard: quran
  ref: Q 2:256
  quote: لَا إِكْرَاهَ فِي الدِّينِ
-/
import Scripture.Talmudic.Sugya

/-!
# Q 2:256 and Q 9:5 — *naskh* by chronology

*Lā ikrāha fī al-dīn* (Q 2:256) forbids compulsion in religion.  Q 9:5, the
"sword verse" (*āyat al-sayf*), commands fighting the polytheists, "and if they
repent, establish prayer and give zakāt, let them go their way".  Three positions:

* **total** — 2:256 is abrogated by the command to fight (a view reported from
  some early authorities, e.g. Ibn Zayd);
* **restricted** — 2:256 concerns the People of the Book, who may pay *jizya*
  (Q 9:29); compulsion applies to the Arabian polytheists only;
* **disjoint** — 9:5 is a rule of war against treaty-breakers, not a rule about
  belief, so nothing is abrogated.

**Model.** A ruling has a date (the sūra's place in the standard Egyptian
chronological order — al-Baqara 87, al-Tawba 113 — as a proxy for the verse's
date), an act, the groups it addresses and a status.  *Naskh* is a later ruling on
the same act, for overlapping addressees, with the contrary status; the ruling in
force for an act and a group is the latest applicable one.  The reading of 9:5 is a
parameter, and the kernel checks what follows under each:

* abrogation runs only forward in time (`no_backward_naskh`);
* 2:256 is abrogated iff 9:5 is read as a ruling about belief (`abrogated_iff`),
  and totally abrogated iff it is read as addressing everyone (`totally_abrogated_iff`);
* "no compulsion" stays in force for every group iff it is not abrogated
  (`no_compulsion_universal_iff`);
* the chronology is load-bearing (`chronology_load_bearing`);
* at the level of the two verses, chronological override is the temporal stamping
  of `Scripture.Talmudic.Sugya`, so each reading has exactly one resolution.
-/

namespace Gate4.LLM.Quran2256NaskhBy95

open Scripture.Core.Logic.Argumentation
open Scripture.Talmudic.Sugya

/-- Readings of the relation of Q 9:5 to Q 2:256. -/
inductive Reading
  /-- 9:5 commands, for everyone, what 2:256 forbids. -/
  | total
  /-- 9:5 commands compulsion of the polytheists only; 2:256 stays for the People of the Book. -/
  | restricted
  /-- 9:5 is a rule of war against treaty-breakers, not a rule about belief. -/
  | disjoint
  deriving DecidableEq, Repr

inductive Group | ahlAlKitab | mushrikun
  deriving DecidableEq, Repr

inductive Act | compelFaith | fightTreatyBreakers
  deriving DecidableEq, Repr

inductive Status | prohibited | commanded
  deriving DecidableEq, Repr

structure Ruling where
  /-- Chronological rank of revelation (sūra order, Egyptian standard edition). -/
  order : Nat
  act : Act
  covers : Group → Bool
  status : Status

def groups : List Group := [.ahlAlKitab, .mushrikun]

/-- Q 2:256: compulsion in religion is forbidden, for everyone. -/
def q2_256 : Ruling := ⟨87, .compelFaith, fun _ => true, .prohibited⟩

/-- Q 9:5 under each reading. -/
def q9_5 : Reading → Ruling
  | .total => ⟨113, .compelFaith, fun _ => true, .commanded⟩
  | .restricted => ⟨113, .compelFaith, fun g => g == .mushrikun, .commanded⟩
  | .disjoint => ⟨113, .fightTreatyBreakers, fun g => g == .mushrikun, .commanded⟩

def overlaps (a b : Ruling) : Bool := groups.any fun g => a.covers g && b.covers g

/-- `later` abrogates `earlier` (at least in part). -/
def abrogates (later earlier : Ruling) : Bool :=
  decide (earlier.order < later.order) && later.act == earlier.act && overlaps later earlier &&
    later.status != earlier.status

/-- Total abrogation: every addressee of the earlier ruling is covered by the later one. -/
def abrogatesTotally (later earlier : Ruling) : Bool :=
  abrogates later earlier && groups.all fun g => !earlier.covers g || later.covers g

def applies (r : Ruling) (a : Act) (g : Group) : Bool := r.act == a && r.covers g

/-- The status in force for act `a` and group `g`: that of the latest applicable ruling. -/
def inForce (rs : List Ruling) (a : Act) (g : Group) : Option Status :=
  (rs.foldl (fun (acc : Option Ruling) (r : Ruling) =>
      if applies r a g then
        match acc with
        | none => some r
        | some r' => if r'.order ≤ r.order then some r else some r'
      else acc) none).map (fun r => r.status)

def corpus (rd : Reading) : List Ruling := [q2_256, q9_5 rd]

/-! ## Chronology and abrogation -/

/-- Al-Tawba is revealed after al-Baqara on every reading. -/
theorem chronology (rd : Reading) : q2_256.order < (q9_5 rd).order := by
  cases rd <;> decide

/-- Abrogation runs only forward: 2:256 cannot abrogate 9:5. -/
theorem no_backward_naskh (rd : Reading) : abrogates q2_256 (q9_5 rd) = false := by
  cases rd <;> decide

/-- **Whether 2:256 is abrogated is exactly whether 9:5 is read as a ruling about belief.** -/
theorem abrogated_iff (rd : Reading) : abrogates (q9_5 rd) q2_256 = true ↔ rd ≠ .disjoint := by
  cases rd <;> decide

theorem totally_abrogated_iff (rd : Reading) :
    abrogatesTotally (q9_5 rd) q2_256 = true ↔ rd = .total := by
  cases rd <;> decide

/-! ## What follows under each reading -/

/-- If 2:256 is (totally) abrogated, compulsion is commanded for every group. -/
theorem total_consequence :
    inForce (corpus .total) .compelFaith .ahlAlKitab = some .commanded ∧
    inForce (corpus .total) .compelFaith .mushrikun = some .commanded := by
  decide

/-- If it is abrogated only for the polytheists, it stays in force for the People of the Book. -/
theorem restricted_consequence :
    inForce (corpus .restricted) .compelFaith .ahlAlKitab = some .prohibited ∧
    inForce (corpus .restricted) .compelFaith .mushrikun = some .commanded := by
  decide

/-- If it is not abrogated, it governs belief for everyone, while 9:5 governs war. -/
theorem disjoint_consequence :
    inForce (corpus .disjoint) .compelFaith .ahlAlKitab = some .prohibited ∧
    inForce (corpus .disjoint) .compelFaith .mushrikun = some .prohibited ∧
    inForce (corpus .disjoint) .fightTreatyBreakers .mushrikun = some .commanded := by
  decide

/-- **"No compulsion" holds for everyone exactly when 2:256 is not abrogated.** -/
theorem no_compulsion_universal_iff (rd : Reading) :
    (inForce (corpus rd) .compelFaith .ahlAlKitab = some .prohibited ∧
     inForce (corpus rd) .compelFaith .mushrikun = some .prohibited) ↔
    abrogates (q9_5 rd) q2_256 = false := by
  cases rd <;> decide

/-- The chronology is load-bearing: were 2:256 dated after 9:5, it would govern even on
the total reading. -/
def q2_256_late : Ruling := { q2_256 with order := 114 }

theorem chronology_load_bearing :
    inForce [q2_256_late, q9_5 .total] .compelFaith .mushrikun = some .prohibited ∧
    abrogates (q9_5 .total) q2_256_late = false := by
  decide

/-! ## Chronological override as temporal stamping -/

/-- Arguments: 0 = Q 2:256, 1 = Q 9:5; they attack each other when the reading makes
them conflict. -/
def clash (rd : Reading) : AF 2 := fun a b => a != b && abrogates (q9_5 rd) q2_256

def revealedAt : Fin 2 → Nat := fun i => if i.val = 0 then 87 else 113

/-- On the total reading only 9:5's attack on the earlier verse survives stamping, and
9:5 alone is upheld. -/
theorem stamped_total : stableB (stamp (clash .total) revealedAt) (ext2 false true) = true := by
  decide

/-- On the disjoint reading nothing conflicts and both verses are upheld. -/
theorem stamped_disjoint :
    stableB (stamp (clash .disjoint) revealedAt) (ext2 true true) = true := by
  decide

/-- The resolution on the total reading is unique. -/
theorem stamped_total_unique (T : Ext 2) (hT : Stable (stamp (clash .total) revealedAt) T) :
    T = ext2 false true := by
  obtain ⟨S, _, hu⟩ := stamped_unique (clash .total) revealedAt
  have hS : Stable (stamp (clash .total) revealedAt) (ext2 false true) :=
    stableB_sound stamped_total
  exact (hu T hT).trans (hu _ hS).symm

/-- The resolution on the disjoint reading is unique. -/
theorem stamped_disjoint_unique (T : Ext 2) (hT : Stable (stamp (clash .disjoint) revealedAt) T) :
    T = ext2 true true := by
  obtain ⟨S, _, hu⟩ := stamped_unique (clash .disjoint) revealedAt
  have hS : Stable (stamp (clash .disjoint) revealedAt) (ext2 true true) :=
    stableB_sound stamped_disjoint
  exact (hu T hT).trans (hu _ hS).symm

end Gate4.LLM.Quran2256NaskhBy95
