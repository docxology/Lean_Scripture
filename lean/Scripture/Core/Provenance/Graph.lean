import Scripture.Core.Corpus.Locus

/-!
# Layer 2 — Transmission graphs with acyclicity certificates

One provenance algebra serves Western textual criticism (manuscript copying,
correction, citation) and ḥadīth science (narrator-to-narrator hearing).
A transmission graph is acyclic because transmission is causal and temporal.
Acyclicity is not merely asserted: a graph carries a *rank certificate* (an
assignment of natural numbers that strictly increases along every edge), which
the kernel checks, and from which `no_cycle` follows for every node.

Layer: **L2**.
-/

namespace Scripture.Core.Provenance

open Scripture.Core.Corpus

/-- Narrator reliability grades (*jarḥ wa-taʿdīl*), coarsened. -/
inductive Reliability
  | thiqa | saduq | daif | matruk | unknown
  deriving DecidableEq, Repr

/-- Manuscript hand: first hand, a numbered corrector, or a later corrector. -/
inductive Hand
  | first | corrector (n : Nat) | later
  deriving DecidableEq, Repr

/-- A node in a transmission graph. -/
inductive ProvenanceNode
  | msWitness (siglum : String) (hand : Option Hand) (century : Nat)
  | narrator (id : Nat) (lifespan : Option (Int × Int)) (grading : Reliability)
  | oralLine (lineageId : Nat) (generation : Nat)
  deriving DecidableEq, Repr

inductive EdgeKind
  | copy | correction | directHearing (sama : Bool) | citation | editorialChoice
  deriving DecidableEq, Repr

/-- Typed transmission defects (textual and isnād). -/
inductive DefectType
  | omission | substitution | addition | transposition
  | tasheef  -- *taṣḥīf*: narrator-name substitution in an isnād
  | idraj    -- *idrāj*: chain splicing or gloss insertion
  | inqita   -- *inqiṭāʿ*: a temporally impossible link
  deriving DecidableEq, Repr

structure TransmissionEdge where
  src : ProvenanceNode
  dst : ProvenanceNode
  relation : EdgeKind
  defect : Option DefectType
  deriving DecidableEq, Repr

/-! ## Reachability and rank certificates (generic node type) -/

section Generic

variable {α : Type}

/-- Reachability along a list of directed edges (Prop-valued). -/
inductive Reach (E : List (α × α)) : α → α → Prop
  | edge {a b : α} : (a, b) ∈ E → Reach E a b
  | trans {a b c : α} : (a, b) ∈ E → Reach E b c → Reach E a c

/-- A rank certificate: strictly increasing along every edge. -/
def RankCert (E : List (α × α)) (rank : α → Nat) : Prop :=
  ∀ e ∈ E, rank e.1 < rank e.2

/-- Decidable checker for rank certificates. -/
def checkRank (E : List (α × α)) (rank : α → Nat) : Bool :=
  E.all fun e => decide (rank e.1 < rank e.2)

theorem checkRank_sound {E : List (α × α)} {rank : α → Nat}
    (h : checkRank E rank = true) : RankCert E rank := by
  intro e he
  simp only [checkRank, List.all_eq_true, decide_eq_true_eq] at h
  exact h e he

/-- Rank strictly increases along every path. -/
theorem RankCert.reach_lt {E : List (α × α)} {rank : α → Nat} (hc : RankCert E rank)
    {a b : α} (h : Reach E a b) : rank a < rank b := by
  induction h with
  | edge he => exact hc _ he
  | trans he _ ih => exact Nat.lt_trans (hc _ he) ih

/-- **Acyclicity.** A graph with a rank certificate has no cycle through any node. -/
theorem RankCert.no_cycle {E : List (α × α)} {rank : α → Nat} (hc : RankCert E rank)
    (a : α) : ¬ Reach E a a := fun h => Nat.lt_irrefl _ (hc.reach_lt h)

/-- The acyclicity predicate carried by every critical graph. -/
def IsAcyclic (E : List (α × α)) : Prop := ∃ rank : α → Nat, RankCert E rank

theorem IsAcyclic.no_cycle {E : List (α × α)} (h : IsAcyclic E) (a : α) : ¬ Reach E a a := by
  obtain ⟨rank, hc⟩ := h
  exact hc.no_cycle a

end Generic

/-- A critical graph over a locus of tradition `T`. -/
structure CriticalGraph (T : Tradition) where
  locus : Locus T
  nodes : List ProvenanceNode
  edges : List TransmissionEdge
  acyclic : IsAcyclic (edges.map fun e => (e.src, e.dst))

/-- No witness transmits to itself, however indirectly. -/
theorem CriticalGraph.no_self_transmission {T : Tradition} (g : CriticalGraph T)
    (n : ProvenanceNode) : ¬ Reach (g.edges.map fun e => (e.src, e.dst)) n n :=
  g.acyclic.no_cycle n

/-- Defects recorded on a graph's edges. -/
def CriticalGraph.defects {T : Tradition} (g : CriticalGraph T) : List DefectType :=
  g.edges.filterMap (·.defect)

end Scripture.Core.Provenance
