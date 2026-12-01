import Scripture.Core.Provenance.Graph
import Scripture.Core.Provenance.Corroboration

/-!
# Layer 2 — Isnād certification: continuity, defects, corroboration

Three checks from *ʿilm al-ḥadīth*, each decidable:

1. **Continuity (*ittiṣāl*).** A teacher→student link is *certified* when the
   teacher's death year is at least the student's birth year plus a minimum
   hearing age; *refuted* when the dates are known and fail; *undetermined*
   when a date is unknown.  The minimum age is a parameter (5 lunar years is
   the conventional floor, after the report of Maḥmūd b. al-Rabīʿ).
2. **Typed defects.**  A link absent from the biographical registry is located
   and classified: *taṣḥīf* when replacing one narrator by a registered one
   repairs both adjacent links; *idrāj* (splicing) when a single unattested
   junction joins two attested segments.
3. **Corroboration.**  The ḥadīth of intentions (*innamā al-aʿmālu
   bi-l-niyyāt*, al-Bukhārī no. 1) is the textbook case of a report that is
   *gharīb* in its first four generations and spreads only afterwards; every
   chain passes through Yaḥyā b. Saʿīd al-Anṣārī, so `bottleneck` caps its
   certified corroboration at 1 regardless of the number of chains counted.

Dates are AH (Hijrī) years as integers (negative = before the Hijra) and follow
the standard biographical dictionaries; they are data, revisable in one place.
The fan-out below Yaḥyā is illustrative (generic transmitter ids), not a
claim about specific students.

Layer: **L2**.
-/

namespace Scripture.Islamic.Isnad

open Scripture.Core.Provenance Scripture.Core.Provenance.Corroboration

structure Narrator where
  id : Nat
  name : String
  birth : Option Int
  death : Option Int
  deriving DecidableEq, Repr

inductive Verdict | certified | refuted | undetermined
  deriving DecidableEq, Repr

/-- Continuity of one teacher→student link with minimum hearing age `minAge`. -/
def linkVerdict (minAge : Int) (teacher student : Narrator) : Verdict :=
  match teacher.death, student.birth with
  | some d, some b => if b + minAge ≤ d then .certified else .refuted
  | _, _ => .undetermined

/-- Chain verdict: refuted if any link is refuted, certified if all are, else undetermined. -/
def chainVerdict (minAge : Int) : List Narrator → Verdict
  | t :: s :: rest =>
    match linkVerdict minAge t s, chainVerdict minAge (s :: rest) with
    | .refuted, _ => .refuted
    | _, .refuted => .refuted
    | .certified, .certified => .certified
    | _, _ => .undetermined
  | _ => .certified

/-- A refuted link makes the whole chain refuted (*munqaṭiʿ*), whatever follows. -/
theorem refuted_link_refutes (m : Int) (t s : Narrator) (rest : List Narrator)
    (h : linkVerdict m t s = .refuted) : chainVerdict m (t :: s :: rest) = .refuted := by
  simp [chainVerdict, h]

/-! ## The golden chain (*silsilat al-dhahab*) and its continuation -/

def ibnUmar : Narrator := ⟨1, "ʿAbd Allāh b. ʿUmar", some (-10), some 73⟩
def nafi : Narrator := ⟨2, "Nāfiʿ mawlā Ibn ʿUmar", none, some 117⟩
def malik : Narrator := ⟨3, "Mālik b. Anas", some 93, some 179⟩
def shafii : Narrator := ⟨4, "Muḥammad b. Idrīs al-Shāfiʿī", some 150, some 204⟩
def ahmad : Narrator := ⟨5, "Aḥmad b. Ḥanbal", some 164, some 241⟩

/-- Mālik → al-Shāfiʿī → Aḥmad is certified at minimum age 5. -/
theorem malik_shafii_ahmad_certified : chainVerdict 5 [malik, shafii, ahmad] = .certified := by
  decide

/-- Ibn ʿUmar → Nāfiʿ → Mālik is *undetermined*: Nāfiʿ's birth year is unknown,
and the checker refuses to certify what the data do not establish. -/
theorem golden_chain_undetermined : chainVerdict 5 [ibnUmar, nafi, malik] = .undetermined := by
  decide

/-- A forged direct link Nāfiʿ → al-Shāfiʿī (d. 117 vs b. 150) is refuted. -/
theorem forged_link_refuted : chainVerdict 5 [nafi, shafii, ahmad] = .refuted := by decide

/-! ## Typed defect location -/

/-- Registry of attested teacher→student edges (by narrator id). -/
abbrev Registry := List (Nat × Nat)

def attested (R : Registry) (a b : Nat) : Bool := (a, b) ∈ R

/-- Positions `i` such that link `(c[i], c[i+1])` is unattested. -/
def badLinks (R : Registry) (c : List Nat) : List Nat :=
  ((List.range (c.length - 1)).filter fun i =>
    !attested R (c.getD i 0) (c.getD (i+1) 0))

/-- *Taṣḥīf* witness: interior position `i` and a registered narrator `n`
that, substituted at `i`, makes both adjacent links attested. -/
def tasheefRepair (R : Registry) (pool : List Nat) (c : List Nat) : Option (Nat × Nat) :=
  match badLinks R c with
  | [i, j] =>
    if j = i + 1 then
      (pool.find? fun n => attested R (c.getD i 0) n && attested R n (c.getD (j+1) 0)).map
        fun n => (j, n)
    else none
  | _ => none

/-- Defect classification of a chain against a registry. -/
def classify (R : Registry) (pool : List Nat) (c : List Nat) : List DefectType :=
  match badLinks R c with
  | [] => []
  | [_] => [.idraj]
  | _ => if (tasheefRepair R pool c).isSome then [.tasheef] else [.substitution]

/-- Example registry: chain 10 → 11 → 12 → 13 → 14 and a second chain 20 → 21 → 22. -/
def demoRegistry : Registry := [(10, 11), (11, 12), (12, 13), (13, 14), (20, 21), (21, 22)]
def demoPool : List Nat := [10, 11, 12, 13, 14, 20, 21, 22]

/-- An intact chain has no defect. -/
example : classify demoRegistry demoPool [10, 11, 12, 13, 14] = [] := by decide
/-- Narrator 12 replaced by a look-alike 99: two adjacent bad links, repaired by 12 → *taṣḥīf*. -/
example : classify demoRegistry demoPool [10, 11, 99, 13, 14] = [.tasheef] := by decide
example : tasheefRepair demoRegistry demoPool [10, 11, 99, 13, 14] = some (2, 12) := by decide
/-- Splicing the head of one chain onto the tail of another: one bad junction → *idrāj*. -/
example : classify demoRegistry demoPool [10, 11, 21, 22] = [.idraj] := by decide

/-! ## The ḥadīth of intentions: many chains, one corroboration -/

/-- Ids: 0 the Prophet ﷺ, 1 ʿUmar b. al-Khaṭṭāb, 2 ʿAlqama b. Waqqāṣ al-Laythī,
3 Muḥammad b. Ibrāhīm al-Taymī, 4 Yaḥyā b. Saʿīd al-Anṣārī; 5–9 illustrative
transmitters from Yaḥyā; 10 the collector. -/
def intentionsChains : List Chain :=
  [[0, 1, 2, 3, 4, 5, 10], [0, 1, 2, 3, 4, 6, 10], [0, 1, 2, 3, 4, 7, 10],
   [0, 1, 2, 3, 4, 8, 10], [0, 1, 2, 3, 4, 9, 10]]

/-- Five chains are counted… -/
theorem intentions_raw_count : intentionsChains.length = 5 := by decide

/-- …but all pass through Yaḥyā (id 4), so any interior-disjoint subfamily has at most one. -/
theorem intentions_corroboration_le_one (fam : List Chain) (hsub : ∀ c ∈ fam, c ∈ intentionsChains)
    (hd : DisjointFamily fam) : fam.length ≤ 1 := by
  apply bottleneck fam 4 hd
  intro c hc
  have := hsub c hc
  simp [intentionsChains] at this
  rcases this with h | h | h | h | h <;> subst h <;> decide

/-- With any *tawātur* threshold ≥ 2 the report grades *gharīb* at its narrowest point. -/
theorem intentions_gharib (t : Nat) (ht : 2 ≤ t) : grade t 1 = .gharib := by
  unfold grade
  split <;> simp_all <;> omega

end Scripture.Islamic.Isnad
