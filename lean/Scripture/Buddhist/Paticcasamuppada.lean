/-!
# Layer 4 — Dependent origination (*paṭiccasamuppāda*)

The twelve links, from ignorance to ageing-and-death: *avijjā*, *saṅkhārā*,
*viññāṇa*, *nāmarūpa*, *saḷāyatana*, *phassa*, *vedanā*, *taṇhā*, *upādāna*,
*bhava*, *jāti*, *jarāmaraṇa*.  Udāna 1.1–1.3 (all three suttas are in the
committed `udana` shard) give them in the forward order (*anuloma*, arising), the
reverse order (*paṭiloma*, cessation) and both, framed by the specific
conditionality formula (*idappaccayatā*):

> *imasmiṃ sati idaṃ hoti, imassuppādā idaṃ uppajjati;*
> *imasmiṃ asati idaṃ na hoti, imassa nirodhā idaṃ nirujjhati.*
> When this is, that is; from the arising of this, that arises.
> When this is not, that is not; from the cessation of this, that ceases.

Results (for a chain of any length, over `Nat`-indexed presence predicates):

* `cessation_forward`: if each link **requires** its condition (*paccayā*), the
  cessation of one link stops every later link — the *paṭiloma* order is the
  contrapositive of dependence (`asati_iff_requires`);
* `idappaccayata_iff`: the formula holding on every edge of a **linear** chain is
  exactly the pair (global arising, global cessation);
* `requires_reach`: on an arbitrary conditionality graph where every result
  requires **all** its conditions, cessation propagates along every path;
* `disjunctive_branch`: with a result that arises from **any** of two conditions,
  the cessation of one condition does not stop it — so the linear (or conjunctive)
  premise in the doctrine is load-bearing, and is now explicit.

Not modelled: the three-lives interpretation, the twenty modes, momentariness.

Layer: **L4** (doctrinal kernel; premises are hypotheses, no custom axioms).
-/

namespace Scripture.Buddhist.Paticcasamuppada

/-- The twelve links (*nidāna*). -/
inductive Link
  | avijja | sankhara | vinnana | namarupa | salayatana | phassa
  | vedana | tanha | upadana | bhava | jati | jaramarana
  deriving DecidableEq, Repr

def Link.idx : Link → Nat
  | .avijja => 0 | .sankhara => 1 | .vinnana => 2 | .namarupa => 3 | .salayatana => 4
  | .phassa => 5 | .vedana => 6 | .tanha => 7 | .upadana => 8 | .bhava => 9 | .jati => 10
  | .jaramarana => 11

def links : List Link :=
  [.avijja, .sankhara, .vinnana, .namarupa, .salayatana, .phassa, .vedana, .tanha, .upadana,
   .bhava, .jati, .jaramarana]

theorem twelve : links.length = 12 ∧ links.map Link.idx = List.range 12 := by decide

/-! ## Linear chains -/

/-- *X-paccayā Y*: each link requires its condition. -/
def Requires (n : Nat) (P : Nat → Prop) : Prop := ∀ k, k < n → P (k + 1) → P k

/-- *imasmiṃ sati idaṃ hoti*: each condition brings its result. -/
def Gives (n : Nat) (P : Nat → Prop) : Prop := ∀ k, k < n → P k → P (k + 1)

/-- The full formula on every edge: present with its condition, absent with it. -/
def Idappaccayata (n : Nat) (P : Nat → Prop) : Prop :=
  ∀ k, k < n → (P k → P (k + 1)) ∧ (¬ P k → ¬ P (k + 1))

/-- The *asati* clause is the contrapositive of dependence. -/
theorem asati_iff_requires {n : Nat} {P : Nat → Prop} :
    (∀ k, k < n → ¬ P k → ¬ P (k + 1)) ↔ Requires n P := by
  constructor
  · intro h k hk hk1
    exact Classical.byContradiction fun hk0 => h k hk hk0 hk1
  · intro h k hk hk0 hk1
    exact hk0 (h k hk hk1)

theorem requires_back {n : Nat} {P : Nat → Prop} (h : Requires n P) :
    ∀ i j, i ≤ j → j ≤ n → P j → P i := by
  intro i j hij hjn hj
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact hj
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact ih (by omega) (by omega) (h j (by omega) hj)
    · have : i = j + 1 := by omega
      subst this; exact hj

theorem gives_forward {n : Nat} {P : Nat → Prop} (h : Gives n P) :
    ∀ i j, i ≤ j → j ≤ n → P i → P j := by
  intro i j hij hjn hi
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact hi
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact h j (by omega) (ih (by omega) (by omega))
    · have : i = j + 1 := by omega
      subst this; exact hi

/-- **Cessation propagates forward**: when a link ceases, every later link ceases. -/
theorem cessation_forward {n : Nat} {P : Nat → Prop} (h : Requires n P) :
    ∀ i j, i ≤ j → j ≤ n → ¬ P i → ¬ P j :=
  fun i j hij hjn hi hj => hi (requires_back h i j hij hjn hj)

/-- **The formula on a linear chain is exactly global arising plus global cessation.** -/
theorem idappaccayata_iff {n : Nat} {P : Nat → Prop} :
    Idappaccayata n P ↔
      (∀ i j, i ≤ j → j ≤ n → P i → P j) ∧ (∀ i j, i ≤ j → j ≤ n → ¬ P i → ¬ P j) := by
  constructor
  · intro h
    have hg : Gives n P := fun k hk => (h k hk).1
    have hr : Requires n P := asati_iff_requires.mp fun k hk => (h k hk).2
    exact ⟨gives_forward hg, cessation_forward hr⟩
  · rintro ⟨ha, hc⟩ k hk
    exact ⟨ha k (k + 1) (by omega) (by omega), hc k (k + 1) (by omega) (by omega)⟩

/-- Udāna 1.2: with the cessation of ignorance, ageing-and-death ceases. -/
theorem avijja_nirodha (P : Nat → Prop) (h : Requires Link.jaramarana.idx P)
    (h0 : ¬ P Link.avijja.idx) : ¬ P Link.jaramarana.idx :=
  cessation_forward h 0 11 (by decide) (Nat.le_refl 11) h0

/-- Udāna 1.1: with ignorance and the formula on every edge, the whole mass arises. -/
theorem avijja_samudaya (P : Nat → Prop) (h : Idappaccayata Link.jaramarana.idx P)
    (h0 : P Link.avijja.idx) : ∀ l : Link, P l.idx := by
  intro l
  exact (idappaccayata_iff.mp h).1 0 l.idx (Nat.zero_le _) (by cases l <;> decide) h0

/-! ## Conditionality graphs -/

/-- Paths along conditionality edges `(condition, result)`. -/
inductive Reach (E : List (Nat × Nat)) : Nat → Nat → Prop
  | refl (a : Nat) : Reach E a a
  | step {a b c : Nat} : (a, b) ∈ E → Reach E b c → Reach E a c

/-- Every result requires each of its conditions (conjunctive conditionality). -/
def RequiresAll (E : List (Nat × Nat)) (P : Nat → Prop) : Prop := ∀ c r, (c, r) ∈ E → P r → P c

/-- **On any graph of conjunctive conditions, cessation propagates along every path.** -/
theorem requires_reach {E : List (Nat × Nat)} {P : Nat → Prop} (h : RequiresAll E P) :
    ∀ {a b : Nat}, Reach E a b → ¬ P a → ¬ P b := by
  intro a b hab
  induction hab with
  | refl => exact id
  | step hedge _ ih => exact fun ha => ih fun hb => ha (h _ _ hedge hb)

/-- A branching graph: result `2` with two conditions `0` and `1`. -/
def branch : List (Nat × Nat) := [(0, 2), (1, 2)]

/-- **The linearity premise is load-bearing.** If the result arises from *either*
condition, condition `0` can cease while the result, reachable from it, persists. -/
theorem disjunctive_branch :
    Reach branch 0 2 ∧
    ∃ P : Nat → Prop, (P 2 ↔ (P 0 ∨ P 1)) ∧ ¬ P 0 ∧ P 2 := by
  refine ⟨Reach.step (by decide) (Reach.refl 2), fun k => k ≠ 0, ?_, by simp, by simp⟩
  simp

end Scripture.Buddhist.Paticcasamuppada
