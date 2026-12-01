/-!
# Layer 4 — The Daxue's eight steps and the rectification of names

**Daxue (大學).** The text states the eight steps (八條目) twice:

* **regressively**: 古之欲明明德於天下者，先治其國；欲治其國者，先齊其家；…
  欲誠其意者，先致其知；致知在格物 — whoever would bring order to the world must
  *first* order the state, …, must first extend knowledge, which lies in the
  investigation of things.  Each step **presupposes** the one before it.
* **progressively**: 物格而後知至，知至而後意誠，…，國治而後天下平 — things
  investigated, *then* knowledge extended, …, the state ordered, *then* the world
  at peace.  Each step **brings** the next.

The steps, root to branch: 格物 *gewu*, 致知 *zhizhi*, 誠意 *chengyi*, 正心
*zhengxin*, 修身 *xiushen*, 齊家 *qijia*, 治國 *zhiguo*, 平天下 *pingtianxia*.

Results, for chains of any length (`Regressive`, `Progressive` over `Nat`):

* `progressive_reach` / `regressive_reach`: the root suffices for every branch,
  and every branch requires the root;
* `root_disorder`: under the regressive chain, a root in disorder leaves no
  branch in order — 其本亂而末治者否矣;
* `both_equiv`: **together** the two chains make all steps equivalent;
* `regressive_alone`, `progressive_alone`: **neither chain alone does**
  (kernel-checked countermodels), so the Daxue needs both statements.

**Lunyu 13.3 (正名).** 名不正，則言不順；言不順，則事不成；事不成，則禮樂不興；
禮樂不興，則刑罰不中；刑罰不中，則民無所措手足.  A sorites of negated links over
six stages: names correct, speech in accord, affairs accomplished, rites and
music flourishing, punishments apt, the people knowing where to put hand and
foot.  `sorites` proves the chain valid by transitivity; `negChain_iff` shows it
is exactly the contrapositive (regressive) chain; `rectification_not_sufficient`
shows correct names alone do not secure the end (a countermodel), so the
passage states a necessary, not a sufficient, condition.

The Chinese text of both passages is in the committed `daxue` and `lunyu`
shards; this module encodes their logical form, not their wording.

Layer: **L4** (doctrinal kernel; premises are hypotheses, no custom axioms).
-/

namespace Scripture.Chinese.Daxue

/-! ## Chains of any length -/

/-- Each stage brings the next (而後). -/
def Progressive (n : Nat) (P : Nat → Prop) : Prop := ∀ k, k < n → P k → P (k + 1)

/-- Each stage presupposes the one before (欲 … 先 …). -/
def Regressive (n : Nat) (P : Nat → Prop) : Prop := ∀ k, k < n → P (k + 1) → P k

theorem progressive_reach {n : Nat} {P : Nat → Prop} (h : Progressive n P) :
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

theorem regressive_reach {n : Nat} {P : Nat → Prop} (h : Regressive n P) :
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

/-- 其本亂而末治者否矣: if the root is in disorder, no branch is in order. -/
theorem root_disorder {n : Nat} {P : Nat → Prop} (h : Regressive n P) (h0 : ¬ P 0) :
    ∀ k, k ≤ n → ¬ P k :=
  fun k hk hPk => h0 (regressive_reach h 0 k (Nat.zero_le k) hk hPk)

/-- **Both chains together**: all stages stand or fall together. -/
theorem both_equiv {n : Nat} {P : Nat → Prop} (hp : Progressive n P) (hr : Regressive n P) :
    ∀ i j, i ≤ n → j ≤ n → (P i ↔ P j) := by
  intro i j hi hj
  rcases Nat.le_total i j with hij | hji
  · exact ⟨progressive_reach hp i j hij hj, regressive_reach hr i j hij hj⟩
  · exact ⟨regressive_reach hr j i hji hi, progressive_reach hp j i hji hi⟩

/-- Decidable versions over Boolean models, for kernel-checked countermodels. -/
def progB (n : Nat) (P : Nat → Bool) : Bool := (List.range n).all fun k => !P k || P (k + 1)
def regB (n : Nat) (P : Nat → Bool) : Bool := (List.range n).all fun k => !P (k + 1) || P k
def allEquivB (n : Nat) (P : Nat → Bool) : Bool :=
  (List.range (n + 1)).all fun i => (List.range (n + 1)).all fun j => P i == P j

theorem progB_sound {n : Nat} {P : Nat → Bool} (h : progB n P = true) : Progressive n (P · = true) := by
  intro k hk hPk
  have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with h' | h'
  · rw [hPk] at h'; cases h'
  · exact h'

theorem regB_sound {n : Nat} {P : Nat → Bool} (h : regB n P = true) : Regressive n (P · = true) := by
  intro k hk hPk
  have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with h' | h'
  · rw [hPk] at h'; cases h'
  · exact h'

/-! ## The eight steps -/

/-- The eight steps (八條目), root to branch. -/
inductive Step
  | gewu | zhizhi | chengyi | zhengxin | xiushen | qijia | zhiguo | pingtianxia
  deriving DecidableEq, Repr

def Step.idx : Step → Nat
  | .gewu => 0 | .zhizhi => 1 | .chengyi => 2 | .zhengxin => 3
  | .xiushen => 4 | .qijia => 5 | .zhiguo => 6 | .pingtianxia => 7

def steps : List Step := [.gewu, .zhizhi, .chengyi, .zhengxin, .xiushen, .qijia, .zhiguo, .pingtianxia]

theorem eight_steps : steps.length = 8 ∧ steps.map Step.idx = List.range 8 := by decide

/-- The last index of the Daxue chain (平天下). -/
def last : Nat := 7

/-- **The Daxue's two statements together.** Investigating things suffices for,
and is required by, peace in the world — and so for every step between. -/
theorem daxue_equiv (P : Nat → Prop) (hp : Progressive last P) (hr : Regressive last P) (s t : Step) :
    P s.idx ↔ P t.idx :=
  both_equiv hp hr s.idx t.idx (by cases s <;> decide) (by cases t <;> decide)

/-- Only investigation of things achieved: satisfies the regressive chain, yet the steps
are not equivalent. -/
def onlyRoot : Nat → Bool := fun k => k == 0

/-- Only peace in the world achieved: satisfies the progressive chain, yet the steps
are not equivalent. -/
def onlyBranch : Nat → Bool := fun k => k == last

/-- **The regressive statement alone does not make the steps equivalent.** -/
theorem regressive_alone : regB last onlyRoot = true ∧ allEquivB last onlyRoot = false := by decide

/-- **The progressive statement alone does not make the steps equivalent.** -/
theorem progressive_alone : progB last onlyBranch = true ∧ allEquivB last onlyBranch = false := by
  decide

/-! ## Lunyu 13.3: the rectification of names -/

/-- The six stages of Lunyu 13.3. -/
inductive Stage
  | namesCorrect | speechAccords | affairsAccomplished | ritesMusicFlourish | punishmentsApt
  | peopleAtEase
  deriving DecidableEq, Repr

def Stage.idx : Stage → Nat
  | .namesCorrect => 0 | .speechAccords => 1 | .affairsAccomplished => 2
  | .ritesMusicFlourish => 3 | .punishmentsApt => 4 | .peopleAtEase => 5

/-- The passage's form: each failure brings the next (名不正，則言不順 …). -/
def NegChain (n : Nat) (P : Nat → Prop) : Prop := ∀ k, k < n → ¬ P k → ¬ P (k + 1)

/-- **The sorites is valid** by transitivity: names not correct, people not at ease. -/
theorem sorites {n : Nat} {P : Nat → Prop} (h : NegChain n P) : ¬ P 0 → ¬ P n := by
  have hp : Progressive n (fun k => ¬ P k) := fun k hk hk' => h k hk hk'
  exact progressive_reach hp 0 n (Nat.zero_le n) (Nat.le_refl n)

/-- **The negated chain is exactly the regressive chain**: each good presupposes the
one before (the contrapositive reading). -/
theorem negChain_iff {n : Nat} {P : Nat → Prop} : NegChain n P ↔ Regressive n P := by
  constructor
  · intro h k hk hk1
    exact Classical.byContradiction fun hk0 => h k hk hk0 hk1
  · intro h k hk hk0 hk1
    exact hk0 (h k hk hk1)

/-- Contrapositive conclusion: where the people are at ease, the names are correct. -/
theorem people_at_ease_needs_names {P : Nat → Prop} (h : NegChain Stage.peopleAtEase.idx P) :
    P Stage.peopleAtEase.idx → P Stage.namesCorrect.idx :=
  fun he => regressive_reach (negChain_iff.mp h) 0 5 (by decide) (Nat.le_refl 5) he

/-- Decidable form of the negated chain. -/
def negChainB (n : Nat) (P : Nat → Bool) : Bool := (List.range n).all fun k => P k || !P (k + 1)

/-- **Correct names are necessary, not sufficient**: only the names are correct, the chain
holds, and the people are still not at ease. -/
theorem rectification_not_sufficient :
    negChainB 5 onlyRoot = true ∧ onlyRoot 0 = true ∧ onlyRoot 5 = false := by decide

end Scripture.Chinese.Daxue
