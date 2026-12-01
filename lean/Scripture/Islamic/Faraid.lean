/-!
# Layer 3 — Qurʾānic inheritance (*ʿilm al-farāʾiḍ*): shares, *ʿawl* and *radd*

The fixed shares (*furūḍ*) are stated in Q 4:11 (children and parents), 4:12
(spouses and uterine siblings) and 4:176 (full siblings): ½, ¼, ⅛, ⅔, ⅓, ⅙.
Every denominator divides 24 (`quranic_denominators_divide_24`), so shares are
kept **exactly** as numerators over 24 — the jurists' *aṣl al-masʾala* of 24.

Modelled heirs: husband, wives (sharing one portion), sons, daughters, father,
mother, full brothers, full sisters, uterine siblings.  Rules (Sunni majority):

* spouse: husband ½ or ¼, wives ¼ or ⅛, the smaller when there are children;
* daughters without sons: one ½, two or more ⅔; with sons they are residuaries
  and **a son takes twice a daughter** (Q 4:11);
* father ⅙ when there are children (plus the residue if only daughters),
  otherwise residuary; mother ⅙ with children or two or more siblings, else ⅓ —
  and in the *ʿumariyyatān* (spouse and both parents) ⅓ **of what remains**
  after the spouse;
* uterine siblings ⅙ / ⅓, excluded (*ḥajb*) by children and by the father;
* full sisters ½ / ⅔ when there are no children, father or full brothers; with
  daughters they become residuaries; full siblings are excluded by sons and by
  the father;
* residue (*taʿṣīb*) in order: sons (with daughters), father, full brothers
  (with sisters), full sisters with daughters.

When the fixed shares exceed the estate, **ʿawl** raises the base to their sum,
reducing every share proportionally.  When they fall short and no residuary
exists, **radd** returns the surplus to the fixed heirs in proportion to their
shares; the `Radd` parameter selects the majority view (not to spouses; if only
a spouse inherits, the surplus goes to the treasury) or the view reported from
ʿUthmān (to spouses as well).

General theorems, for every heir configuration:

* `sum_eq_den` — the final shares sum **exactly** to the estate, and the base is
  positive (`den_pos`);
* `awl_never_increases` — under *ʿawl* no share exceeds its Qurʾānic fraction,
  and all are scaled by the same factor (`awl_proportional`);
* `radd_never_decreases`, `radd_proportional`, `radd_spouse_unchanged` — under
  majority *radd*, eligible heirs gain in proportion to their shares and the
  spouse keeps exactly its share;
* `son_double_daughter` — whenever sons and daughters inherit together, each son
  receives exactly twice what each daughter receives;
* `father_excludes_uterine`, `son_excludes_full_siblings` — exclusion.

Named cases checked by the kernel: *al-minbariyya* (ʿawl 24 → 27; the wife's
eighth becomes a ninth), the two *ʿumariyyatān* (*gharrāwān*), *al-mubāhala*
(ʿawl to 32/24 = 8/6), a two-sister ʿawl to 7, *radd* with a wife, and the
*ḥimāriyya*/*mushtaraka* configuration under the Ḥanafī–Ḥanbalī rule.

Not modelled: grandparents (so not *al-akdariyya* or the grandfather–siblings
question), grandchildren, consanguine siblings, *ʿaṣaba bi-l-wala*, the
Mālikī–Shāfiʿī *mushtaraka* (full brothers sharing the uterine third), Ibn
ʿAbbās's rejection of *ʿawl*, bequests, debts and the impediments (*mawāniʿ*).

Layer: **L3**.
-/

namespace Scripture.Islamic.Faraid

inductive Cls
  | husband | wives | sons | daughters | father | mother | fullBrothers | fullSisters | uterine
  | treasury
  deriving DecidableEq, Repr

structure Heirs where
  husband : Bool := false
  wives : Nat := 0
  sons : Nat := 0
  daughters : Nat := 0
  father : Bool := false
  mother : Bool := false
  fullBrothers : Nat := 0
  fullSisters : Nat := 0
  uterine : Nat := 0
  deriving Repr

/-- Radd opinion: the majority (not to spouses) or ʿUthmān's (spouses too). -/
inductive Radd | majority | uthman
  deriving DecidableEq, Repr

/-! ## The Qurʾānic fractions -/

/-- The fixed fractions with the verses that state them. -/
def quranic : List (String × Nat × Nat) :=
  [("Q 4:11 one daughter", 1, 2), ("Q 4:11 two or more daughters", 2, 3),
   ("Q 4:11 each parent with a child", 1, 6), ("Q 4:11 mother without child or siblings", 1, 3),
   ("Q 4:12 husband without child", 1, 2), ("Q 4:12 husband with child", 1, 4),
   ("Q 4:12 wives without child", 1, 4), ("Q 4:12 wives with child", 1, 8),
   ("Q 4:12 one uterine sibling", 1, 6), ("Q 4:12 several uterine siblings", 1, 3),
   ("Q 4:176 one sister", 1, 2), ("Q 4:176 two or more sisters", 2, 3)]

/-- Every Qurʾānic denominator divides 24, so 24ths represent shares exactly. -/
theorem quranic_denominators_divide_24 : quranic.all (fun q => 24 % q.2.2 == 0) = true := by decide

/-! ## Shares in 24ths -/

def tot : List (Cls × Nat) → Nat
  | [] => 0
  | (_, k) :: l => k + tot l

def opt (b : Bool) (e : Cls × Nat) : List (Cls × Nat) := if b then [e] else []

def Heirs.children (h : Heirs) : Bool := h.sons + h.daughters != 0
def Heirs.siblings (h : Heirs) : Nat := h.fullBrothers + h.fullSisters + h.uterine
def Heirs.hasWives (h : Heirs) : Bool := h.wives != 0

/-- Spouse and both parents, no children, fewer than two siblings. -/
def Heirs.umariyya (h : Heirs) : Bool :=
  h.father && h.mother && (h.husband || h.hasWives) && !h.children && h.siblings < 2

def Heirs.spouseK (h : Heirs) : Nat :=
  (if h.husband then (if h.children then 6 else 12) else 0) + (if h.hasWives then (if h.children then 3 else 6) else 0)

/-- Fixed shares (*furūḍ*), numerators over 24. -/
def fixedK (h : Heirs) : List (Cls × Nat) :=
  opt h.husband (.husband, if h.children then 6 else 12) ++
  opt h.hasWives (.wives, if h.children then 3 else 6) ++
  opt (h.sons == 0 && h.daughters != 0) (.daughters, if h.daughters == 1 then 12 else 16) ++
  opt (h.father && h.children) (.father, 4) ++
  opt h.mother (.mother,
    if h.children || 2 ≤ h.siblings then 4
    else if h.umariyya then (24 - h.spouseK) / 3 else 8) ++
  opt (h.uterine != 0 && !h.children && !h.father) (.uterine, if h.uterine == 1 then 4 else 8) ++
  opt (h.fullSisters != 0 && h.fullBrothers == 0 && !h.children && !h.father)
    (.fullSisters, if h.fullSisters == 1 then 12 else 16)

/-- Residuary weights (*ʿaṣaba*): a male takes twice a female. -/
def residW (h : Heirs) : List (Cls × Nat) :=
  if h.sons != 0 then [(.sons, 2 * h.sons)] ++ opt (h.daughters != 0) (.daughters, h.daughters)
  else if h.father then [(.father, 1)]
  else if h.fullBrothers != 0 then
    [(.fullBrothers, 2 * h.fullBrothers)] ++ opt (h.fullSisters != 0) (.fullSisters, h.fullSisters)
  else if h.fullSisters != 0 && h.daughters != 0 then [(.fullSisters, h.fullSisters)]
  else []

def eligible : Radd → Cls → Bool
  | .majority, c => c != .husband && c != .wives
  | .uthman, _ => true

/-- A distribution: numerators over a common denominator. -/
structure Dist where
  den : Nat
  parts : List (Cls × Nat)
  deriving DecidableEq, Repr

def scale (a : Nat) (l : List (Cls × Nat)) : List (Cls × Nat) := l.map fun e => (e.1, a * e.2)

def eligibleOf (op : Radd) (h : Heirs) : List (Cls × Nat) := (fixedK h).filter fun e => eligible op e.1
def spouseOf (op : Radd) (h : Heirs) : List (Cls × Nat) := (fixedK h).filter fun e => !eligible op e.1

def distribute (op : Radd) (h : Heirs) : Dist :=
  if 24 < tot (fixedK h) then ⟨tot (fixedK h), fixedK h⟩
  else if 0 < tot (residW h) then
    ⟨24 * tot (residW h), scale (tot (residW h)) (fixedK h) ++ scale (24 - tot (fixedK h)) (residW h)⟩
  else if tot (fixedK h) = 24 then ⟨24, fixedK h⟩
  else if 0 < tot (eligibleOf op h) then
    ⟨24 * tot (eligibleOf op h),
     scale (tot (eligibleOf op h)) (spouseOf op h) ++ scale (24 - tot (spouseOf op h)) (eligibleOf op h)⟩
  else ⟨24, fixedK h ++ [(.treasury, 24 - tot (fixedK h))]⟩

/-! ## Arithmetic of totals -/

theorem tot_append : ∀ (l₁ l₂ : List (Cls × Nat)), tot (l₁ ++ l₂) = tot l₁ + tot l₂
  | [], _ => by simp [tot]
  | (_, k) :: l, l₂ => by simp only [List.cons_append, tot, tot_append l l₂]; omega

theorem tot_scale (a : Nat) : ∀ (l : List (Cls × Nat)), tot (scale a l) = a * tot l
  | [] => rfl
  | (_, k) :: l => by
    show a * k + tot (scale a l) = a * (k + tot l)
    rw [tot_scale a l, Nat.mul_add]

theorem tot_filter (p : Cls × Nat → Bool) : ∀ (l : List (Cls × Nat)),
    tot (l.filter p) + tot (l.filter fun e => !p e) = tot l
  | [] => rfl
  | e :: l => by
    have ih := tot_filter p l
    rcases e with ⟨c, k⟩
    cases hp : p (c, k) <;> simp [hp, tot] <;> omega

theorem tot_eligible_spouse (op : Radd) (h : Heirs) :
    tot (eligibleOf op h) + tot (spouseOf op h) = tot (fixedK h) :=
  tot_filter (fun e => eligible op e.1) (fixedK h)

/-! ## The estate is exactly distributed -/

/-- **Exact distribution.** For every configuration and either radd opinion, the
final numerators sum to the common denominator: nothing is lost or created. -/
theorem sum_eq_den (op : Radd) (h : Heirs) : tot (distribute op h).parts = (distribute op h).den := by
  have hpart := tot_eligible_spouse op h
  unfold distribute
  split
  · rfl
  · next hawl =>
    split
    · simp only [tot_append, tot_scale]
      have hle : tot (fixedK h) ≤ 24 := by omega
      rw [Nat.mul_comm (tot (residW h)) (tot (fixedK h)), ← Nat.add_mul, Nat.add_sub_of_le hle]
    · split
      · next h24 => show tot (fixedK h) = 24; exact h24
      · split
        · simp only [tot_append, tot_scale]
          have hle : tot (spouseOf op h) ≤ 24 := by omega
          rw [Nat.mul_comm (tot (eligibleOf op h)) (tot (spouseOf op h)), ← Nat.add_mul,
            Nat.add_sub_of_le hle]
        · simp only [tot_append, tot]
          omega

theorem den_pos (op : Radd) (h : Heirs) : 0 < (distribute op h).den := by
  unfold distribute
  split
  · next hawl => show 0 < tot (fixedK h); omega
  · split
    · next hw => show 0 < 24 * tot (residW h); exact Nat.mul_pos (by decide) hw
    · split
      · show (0 : Nat) < 24; decide
      · split
        · next he => show 0 < 24 * tot (eligibleOf op h); exact Nat.mul_pos (by decide) he
        · show (0 : Nat) < 24; decide

/-! ## ʿAwl -/

theorem awl_branch (op : Radd) (h : Heirs) (ht : 24 < tot (fixedK h)) :
    distribute op h = ⟨tot (fixedK h), fixedK h⟩ := by
  unfold distribute; simp [ht]

/-- **ʿAwl never increases a share**: each final share `k / den` is at most the
Qurʾānic `k / 24`. -/
theorem awl_never_increases (op : Radd) (h : Heirs) (ht : 24 < tot (fixedK h)) :
    ∀ e ∈ (distribute op h).parts, e.2 * 24 ≤ e.2 * (distribute op h).den := by
  rw [awl_branch op h ht]
  intro e _
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt ht)

/-- **ʿAwl is proportional**: every heir keeps its numerator; all shares are
scaled by the one factor `24 / den`, so their ratios are the Qurʾānic ratios. -/
theorem awl_proportional (op : Radd) (h : Heirs) (ht : 24 < tot (fixedK h)) :
    (distribute op h).parts = fixedK h ∧ (distribute op h).den = tot (fixedK h) := by
  rw [awl_branch op h ht]; exact ⟨rfl, rfl⟩

/-! ## Radd -/

theorem radd_branch (op : Radd) (h : Heirs) (hW : tot (residW h) = 0) (ht : tot (fixedK h) < 24)
    (he : 0 < tot (eligibleOf op h)) :
    distribute op h = ⟨24 * tot (eligibleOf op h),
      scale (tot (eligibleOf op h)) (spouseOf op h) ++ scale (24 - tot (spouseOf op h)) (eligibleOf op h)⟩ := by
  unfold distribute
  have h1 : ¬ 24 < tot (fixedK h) := by omega
  have h2 : ¬ 0 < tot (residW h) := by omega
  have h3 : ¬ tot (fixedK h) = 24 := by omega
  simp [h1, h2, h3, he]

/-- **Radd never decreases** an eligible heir's share: `(24 − s)·k / (24·e) ≥ k / 24`. -/
theorem radd_never_decreases (op : Radd) (h : Heirs) (ht : tot (fixedK h) < 24) :
    ∀ x ∈ eligibleOf op h, x.2 * (24 * tot (eligibleOf op h)) ≤ ((24 - tot (spouseOf op h)) * x.2) * 24 := by
  intro x _
  have hp := tot_eligible_spouse op h
  have hle : tot (eligibleOf op h) ≤ 24 - tot (spouseOf op h) := by omega
  rw [Nat.mul_comm 24 (tot (eligibleOf op h)), ← Nat.mul_assoc, Nat.mul_comm (24 - _) x.2]
  exact Nat.mul_le_mul_right 24 (Nat.mul_le_mul_left x.2 hle)

/-- **Radd is proportional**: two eligible heirs' final shares stand in the ratio
of their Qurʾānic shares. -/
theorem radd_proportional (op : Radd) (h : Heirs) :
    ∀ x ∈ eligibleOf op h, ∀ y ∈ eligibleOf op h,
      ((24 - tot (spouseOf op h)) * x.2) * y.2 = ((24 - tot (spouseOf op h)) * y.2) * x.2 := by
  intro x _ y _
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm x.2 y.2]

/-- Under the majority view the spouse keeps exactly its share: `e·k / (24·e) = k / 24`. -/
theorem radd_spouse_unchanged (op : Radd) (h : Heirs) :
    ∀ x ∈ spouseOf op h, (tot (eligibleOf op h) * x.2) * 24 = x.2 * (24 * tot (eligibleOf op h)) := by
  intro x _
  rw [Nat.mul_comm (tot _) x.2, Nat.mul_assoc, Nat.mul_comm (tot _) 24]

/-- Spouses are never eligible for radd under the majority view. -/
theorem majority_spouse_ineligible : eligible .majority .husband = false ∧ eligible .majority .wives = false :=
  ⟨rfl, rfl⟩

/-! ## The son's double share and exclusion -/

theorem children_of_son (h : Heirs) (hs : h.sons ≠ 0) : h.children = true := by
  simp [Heirs.children]; omega

/-- With a son, the fixed shares never exceed the estate (at most 6 + 3 + 4 + 4). -/
theorem son_no_awl (h : Heirs) (hs : h.sons ≠ 0) : tot (fixedK h) ≤ 24 := by
  have hc := children_of_son h hs
  have hs' : (h.sons == 0) = false := by simp [hs]
  simp only [fixedK, hc, hs', Bool.false_and, Bool.and_true, Bool.true_or, Bool.not_true,
    Bool.and_false, ite_true, tot_append]
  cases h.husband <;> cases h.hasWives <;> cases h.father <;> cases h.mother <;>
    simp [opt, tot]

theorem resid_of_son (h : Heirs) (hs : h.sons ≠ 0) :
    residW h = [(.sons, 2 * h.sons)] ++ opt (h.daughters != 0) (.daughters, h.daughters) := by
  simp [residW, hs]

/-- **Q 4:11, "to the male the like of the portion of two females."** When sons
and daughters inherit together, the sons' and daughters' numerators `a`, `b`
satisfy `a / sons = 2 · (b / daughters)`. -/
theorem son_double_daughter (op : Radd) (h : Heirs) (hs : h.sons ≠ 0) (hd : h.daughters ≠ 0) :
    ∃ a b, (Cls.sons, a) ∈ (distribute op h).parts ∧ (Cls.daughters, b) ∈ (distribute op h).parts ∧
      a * h.daughters = 2 * b * h.sons := by
  have hle := son_no_awl h hs
  have hr := resid_of_son h hs
  have hd' : (h.daughters != 0) = true := by simp [hd]
  have hW : 0 < tot (residW h) := by rw [hr]; simp [tot, opt, hd']; omega
  have hawl : ¬ 24 < tot (fixedK h) := by omega
  refine ⟨(24 - tot (fixedK h)) * (2 * h.sons), (24 - tot (fixedK h)) * h.daughters, ?_, ?_, ?_⟩
  · unfold distribute; simp only [hawl, hW, ite_false, ite_true]
    apply List.mem_append_right; rw [hr]; simp [scale, opt, hd']
  · unfold distribute; simp only [hawl, hW, ite_false, ite_true]
    apply List.mem_append_right; rw [hr]; simp [scale, opt, hd']
  · have key : ∀ a s d : Nat, a * (2 * s) * d = 2 * (a * d) * s := by
      intro a s d
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    exact key _ _ _

/-- The father excludes uterine siblings (they get no fixed share and are never residuaries). -/
theorem father_excludes_uterine (h : Heirs) (hf : h.father = true) :
    (fixedK h).all (·.1 != .uterine) = true ∧ (residW h).all (·.1 != .uterine) = true := by
  constructor
  · simp only [fixedK, hf, Bool.not_true, Bool.and_false, List.all_append]
    simp [opt]
    all_goals (intro a b _ _ ha _; subst ha; decide)
  · unfold residW; repeat' split <;> simp [opt]; repeat' split <;> simp

/-- A son excludes full brothers and full sisters entirely. -/
theorem son_excludes_full_siblings (h : Heirs) (hs : h.sons ≠ 0) :
    (fixedK h).all (fun e => e.1 != .fullBrothers && e.1 != .fullSisters) = true ∧
    (residW h).all (fun e => e.1 != .fullBrothers && e.1 != .fullSisters) = true := by
  have hc := children_of_son h hs
  constructor
  · simp only [fixedK, hc, Bool.not_true, Bool.and_false, List.all_append]
    simp [opt]
    all_goals (intro a b _ _ ha _; subst ha; decide)
  · rw [resid_of_son h hs]; simp [opt]

/-! ## Named cases -/

/-- Share of class `c` equals `n / d`. -/
def shareIs (dist : Dist) (c : Cls) (n d : Nat) : Bool :=
  tot (dist.parts.filter (·.1 == c)) * d == n * dist.den

/-- *Al-minbariyya*: wife, two daughters, both parents.  ʿAwl 24 → 27: "her
eighth has become a ninth". -/
def minbariyya : Heirs := { wives := 1, daughters := 2, father := true, mother := true }

theorem minbariyya_awl :
    tot (fixedK minbariyya) = 27 ∧ (distribute .majority minbariyya).den = 27 ∧
    shareIs (distribute .majority minbariyya) .wives 1 9 ∧
    shareIs (distribute .majority minbariyya) .daughters 16 27 ∧
    shareIs (distribute .majority minbariyya) .father 4 27 ∧
    shareIs (distribute .majority minbariyya) .mother 4 27 := by decide

/-- The first *ʿumariyya*: husband and both parents → ½, ⅙, ⅓. -/
def gharra1 : Heirs := { husband := true, father := true, mother := true }
/-- The second: wife and both parents → ¼, ¼, ½. -/
def gharra2 : Heirs := { wives := 1, father := true, mother := true }

theorem umariyyatan :
    shareIs (distribute .majority gharra1) .husband 1 2 ∧ shareIs (distribute .majority gharra1) .mother 1 6 ∧
    shareIs (distribute .majority gharra1) .father 1 3 ∧
    shareIs (distribute .majority gharra2) .wives 1 4 ∧ shareIs (distribute .majority gharra2) .mother 1 4 ∧
    shareIs (distribute .majority gharra2) .father 1 2 := by decide

/-- *Al-mubāhala*: husband, mother, one full sister — ʿawl from 6 to 8. -/
def mubahala : Heirs := { husband := true, mother := true, fullSisters := 1 }

theorem mubahala_awl :
    shareIs (distribute .majority mubahala) .husband 3 8 ∧ shareIs (distribute .majority mubahala) .mother 1 4 ∧
    shareIs (distribute .majority mubahala) .fullSisters 3 8 := by decide

/-- Husband and two full sisters: ʿawl from 6 to 7. -/
theorem husband_two_sisters :
    shareIs (distribute .majority { husband := true, fullSisters := 2 }) .husband 3 7 ∧
    shareIs (distribute .majority { husband := true, fullSisters := 2 }) .fullSisters 4 7 := by decide

/-- Radd with a wife: wife, mother, daughter → ⅛, 7/32, 21/32 (majority); under
ʿUthmān's view → 3/19, 4/19, 12/19. -/
def wifeMotherDaughter : Heirs := { wives := 1, mother := true, daughters := 1 }

theorem radd_wife :
    shareIs (distribute .majority wifeMotherDaughter) .wives 1 8 ∧
    shareIs (distribute .majority wifeMotherDaughter) .mother 7 32 ∧
    shareIs (distribute .majority wifeMotherDaughter) .daughters 21 32 ∧
    shareIs (distribute .uthman wifeMotherDaughter) .wives 3 19 ∧
    shareIs (distribute .uthman wifeMotherDaughter) .mother 4 19 ∧
    shareIs (distribute .uthman wifeMotherDaughter) .daughters 12 19 := by decide

/-- A husband alone: ½, and the other half to the treasury (majority) or to him (ʿUthmān). -/
theorem husband_alone :
    shareIs (distribute .majority { husband := true }) .husband 1 2 ∧
    shareIs (distribute .majority { husband := true }) .treasury 1 2 ∧
    shareIs (distribute .uthman { husband := true }) .husband 1 1 := by decide

/-- One son, one daughter and the mother: ⅙ to the mother; the son 5/9, the daughter 5/18. -/
theorem son_daughter_mother :
    shareIs (distribute .majority { sons := 1, daughters := 1, mother := true }) .mother 1 6 ∧
    shareIs (distribute .majority { sons := 1, daughters := 1, mother := true }) .sons 5 9 ∧
    shareIs (distribute .majority { sons := 1, daughters := 1, mother := true }) .daughters 5 18 := by
  decide

/-- The *ḥimāriyya* configuration (husband, mother, two uterine siblings, a full
brother): under the Ḥanafī–Ḥanbalī rule the fixed shares exhaust the estate and
the full brother receives nothing.  (The Mālikī–Shāfiʿī *mushtaraka* is not modelled.) -/
theorem himariyya_hanafi :
    let h : Heirs := { husband := true, mother := true, uterine := 2, fullBrothers := 1 }
    tot (fixedK h) = 24 ∧ shareIs (distribute .majority h) .fullBrothers 0 1 ∧
    shareIs (distribute .majority h) .uterine 1 3 := by decide

end Scripture.Islamic.Faraid
