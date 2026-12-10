import Scripture.Core.Provenance.Corroboration

/-!
# Layer 2 — Exact Menger certificates: a verified cut checker

`Corroboration.disjoint_le_cut` bounds a disjoint family of chains by any set
that hits *those* chains.  To certify that `k` is the **maximum** number of
interior-disjoint chains between a source and a collector, the cut must hit
*every* valid chain, including chains not yet listed.  That is a statement about
infinitely many walks; this module reduces it to a finite computation:

* `reach` — the set of nodes reachable from `s` without passing through the cut
  (bounded forward closure, a fixpoint within `n` rounds: `reach_closed`);
* `cut_sound` — if the collector `t` is not in `reach`, **every** valid `s`–`t`
  chain meets the cut in its interior;
* `ExactCert.maximal` — a disjoint family of size `k` plus a checked cut of size
  `k` makes `k` the exact maximum (Menger's min = max, certified per instance).

Layer: **L2**.
-/

namespace Scripture.Core.Provenance.Menger

open Scripture.Core.Provenance.Corroboration

variable (n : Nat) (E : List (Nat × Nat)) (C : Nat → Bool) (t : Nat)

/-- One round of forward closure avoiding the cut (the target `t` itself is never blocked). -/
def step (R : Nat → Bool) : Nat → Bool := fun v =>
  R v || E.any fun e => e.2 == v && R e.1 && (!C v || v == t)

def iter : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, R => R
  | k + 1, R => iter k (step E C t R)

/-- Nodes reachable from `s` without passing through the cut. -/
def reach (s : Nat) : Nat → Bool := iter E C t n (fun v => v == s)

def count (R : Nat → Bool) : Nat := (List.range n).countP fun v => R v

variable {n E C t}

def Le (R S : Nat → Bool) : Prop := ∀ v, R v = true → S v = true

theorem step_ext (R : Nat → Bool) : Le R (step E C t R) := by
  intro v h; simp [step, h]

theorem iter_ext : ∀ k (R : Nat → Bool), Le R (iter E C t k R)
  | 0, _ => fun _ h => h
  | k + 1, R => fun v h => iter_ext k _ v (step_ext R v h)

/-- The closure step is monotone in the reachable set. -/
theorem step_mono {R S : Nat → Bool} (h : Le R S) : Le (step E C t R) (step E C t S) := by
  intro v hv
  simp only [step, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hv ⊢
  rcases hv with hv | ⟨e, he, hbody⟩
  · exact Or.inl (h v hv)
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hbody
    exact Or.inr ⟨e, he, ⟨⟨h1, h e.1 h2⟩, h3⟩⟩

/-- Iteration of the closure is monotone. -/
theorem iter_mono {R S : Nat → Bool} (h : Le R S) :
    ∀ k, Le (iter E C t k R) (iter E C t k S)
  | 0 => h
  | k + 1 => by
      show Le (iter E C t k (step E C t R)) (iter E C t k (step E C t S))
      exact iter_mono (step_mono h) k

theorem countP_le {l : List Nat} {R S : Nat → Bool} (h : Le R S) :
    l.countP (fun v => R v) ≤ l.countP (fun v => S v) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hr : R x
    · cases S x <;> simp <;> omega
    · simp [h x hr]; omega

theorem countP_lt {l : List Nat} {R S : Nat → Bool} (h : Le R S) {v : Nat} (hv : v ∈ l)
    (hr : R v = false) (hs : S v = true) : l.countP (fun v => R v) < l.countP (fun v => S v) := by
  induction l with
  | nil => cases hv
  | cons x xs ih =>
    simp only [List.countP_cons]
    have hle := countP_le (l := xs) h
    rcases List.mem_cons.mp hv with rfl | hm
    · simp [hr, hs]; omega
    · have := ih hm
      cases hrx : R x
      · cases S x <;> simp <;> omega
      · simp [h x hrx]; omega

/-- Edges and the source stay inside the node range `[0, n)`. -/
def Bounded (n : Nat) (E : List (Nat × Nat)) : Prop := ∀ e ∈ E, e.1 < n ∧ e.2 < n

instance (n : Nat) (E : List (Nat × Nat)) : Decidable (Bounded n E) := by
  unfold Bounded; exact inferInstance

instance (fam : List Chain) : Decidable (DisjointFamily fam) := by
  unfold DisjointFamily; exact inferInstance

def Closed (R : Nat → Bool) : Prop := ∀ v, step E C t R v = R v

theorem closed_or_grows (hb : Bounded n E) (R : Nat → Bool) :
    Closed (E := E) (C := C) (t := t) R ∨ count n R < count n (step E C t R) := by
  by_cases h : ∀ v, step E C t R v = R v
  · exact Or.inl h
  · right
    simp only [Classical.not_forall] at h
    obtain ⟨v, hv⟩ := h
    have hext := step_ext (E := E) (C := C) (t := t) R v
    have hr : R v = false := by
      cases h' : R v
      · rfl
      · exact absurd (by rw [hext h', h']) hv
    have hs : step E C t R v = true := by
      cases h' : step E C t R v
      · exact absurd (by rw [h', hr]) hv
      · rfl
    have hvn : v < n := by
      simp only [step, hr, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨e, he, ⟨⟨h2, _⟩, _⟩⟩ := hs
      exact h2 ▸ (hb e he).2
    exact countP_lt (step_ext R) (List.mem_range.mpr hvn) hr hs

theorem iter_closed {R : Nat → Bool} (h : Closed (E := E) (C := C) (t := t) R) :
    ∀ k, iter E C t k R = R
  | 0 => rfl
  | k + 1 => by simp only [iter, funext h]; exact iter_closed h k

theorem count_le (R : Nat → Bool) : count n R ≤ n := by
  unfold count
  calc (List.range n).countP _ ≤ (List.range n).length := List.countP_le_length
    _ = n := List.length_range

theorem iter_closed_or_count (hb : Bounded n E) :
    ∀ k (R : Nat → Bool), Closed (E := E) (C := C) (t := t) (iter E C t k R) ∨
      count n R + k ≤ count n (iter E C t k R)
  | 0, R => Or.inr (by simp [iter])
  | k + 1, R => by
    rcases closed_or_grows (C := C) (t := t) hb R with hc | hg
    · left; simp only [iter, funext hc, iter_closed hc]; exact hc
    · rcases iter_closed_or_count hb k (step E C t R) with h | h
      · exact Or.inl h
      · right; simp only [iter]; omega

/-- The closure is a fixpoint once every reachable node inside the range is reached. -/
theorem reach_closed (hb : Bounded n E) (s : Nat) :
    Closed (E := E) (C := C) (t := t) (reach n E C t s) := by
  rcases iter_closed_or_count (C := C) (t := t) hb n (fun v => v == s) with h | h
  · exact h
  · -- all `n` in-range nodes are reached; out-of-range nodes are never added
    intro v
    have hle := count_le (n := n) (iter E C t n (fun v => v == s))
    have hfull : count n (iter E C t n (fun v => v == s)) = (List.range n).length := by
      rw [List.length_range]; omega
    have hall := List.countP_eq_length.mp hfull
    show step E C t (iter E C t n (fun v => v == s)) v = iter E C t n (fun v => v == s) v
    change ∀ x ∈ List.range n, iter E C t n (fun v => v == s) x = true at hall
    show step E C t (reach n E C t s) v = reach n E C t s v
    cases hv : reach n E C t s v
    · -- `v` not reached: no edge can add it, else it would be in range and reached
      cases hs : step E C t (reach n E C t s) v
      · rfl
      · exfalso
        simp only [step, hv, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
        obtain ⟨e, he, ⟨⟨h2, _⟩, _⟩⟩ := hs
        have hvn : v < n := h2 ▸ (hb e he).2
        have h1 : reach n E C t s v = true := hall v (List.mem_range.mpr hvn)
        rw [hv] at h1
        cases h1
    · exact step_ext _ v hv

/-- A chain follows edges (reuses `Corroboration.Valid`). -/
theorem reach_along (R : Nat → Bool) (hc : Closed (E := E) (C := C) (t := t) R) :
    ∀ (c : List Nat) (x : Nat), R x = true → Valid E (x :: c) →
      (∀ v ∈ c, C v = false ∨ v = t) → ∀ v ∈ c, R v = true
  | [], _, _, _, _ => fun _ h => by cases h
  | y :: c, x, hx, hv, hav => by
    have hxy : (x, y) ∈ E := hv.1
    have hy : R y = true := by
      have := hc y
      rw [← this]
      simp only [step, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      right
      refine ⟨(x, y), hxy, ⟨rfl, hx⟩, ?_⟩
      rcases hav y (List.mem_cons_self ..) with h | h
      · simp [h]
      · simp [h]
    intro v hvm
    rcases List.mem_cons.mp hvm with rfl | hm
    · exact hy
    · exact reach_along R hc c y hy hv.2 (fun w hw => hav w (List.mem_cons_of_mem _ hw)) v hm

/-- The checker: `t` is not reachable from `s` once the cut is removed. -/
def checkCut (n : Nat) (E : List (Nat × Nat)) (cut : List Nat) (s t : Nat) : Bool :=
  !(reach n E (fun v => cut.contains v) t s t)

/-- **Cut soundness.** A checked cut meets every valid `s`–`t` chain strictly before `t`. -/
theorem cut_sound (hb : Bounded n E) {cut : List Nat} {s : Nat} (hcut : checkCut n E cut s t = true)
    (c : List Nat) (hv : Valid E (s :: c)) (ht : t ∈ c) : ∃ v ∈ c, v ≠ t ∧ v ∈ cut := by
  apply Classical.byContradiction
  intro hno
  have hav : ∀ v ∈ c, (fun v => cut.contains v) v = false ∨ v = t := by
    intro v hv'
    by_cases hvt : v = t
    · exact Or.inr hvt
    · left
      cases hcv : cut.contains v
      · exact hcv
      · exact absurd ⟨v, hv', hvt, by simpa using hcv⟩ hno
  have hs : reach n E (fun v => cut.contains v) t s s = true :=
    iter_ext n _ s (by simp)
  have := reach_along _ (reach_closed (C := fun v => cut.contains v) (t := t) hb s) c s hs hv hav t ht
  unfold checkCut at hcut
  rw [this] at hcut
  cases hcut

theorem mem_dropLast_of_ne_getLast : ∀ {l : List Nat} {v : Nat}, v ∈ l → l.getLast? ≠ some v →
    v ∈ l.dropLast
  | [], _, h, _ => by cases h
  | [x], v, h, hl => by simp at h; subst h; simp at hl
  | x :: y :: l, v, h, hl => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.dropLast]
    · have : v ∈ (y :: l).dropLast :=
        mem_dropLast_of_ne_getLast h (by simpa [List.getLast?_cons_cons] using hl)
      simp [List.dropLast, this]

/-- A closed set containing the source contains the whole reach. -/
theorem le_reach_of_closed {s : Nat} {W : Nat → Bool} (hs : W s = true)
    (hcl : Closed (E := E) (C := C) (t := t) W) : Le (reach n E C t s) W := by
  intro v hv
  unfold reach at hv
  have base : Le (fun v => v == s) W := by
    intro w hw
    have hws : w = s := by simpa using hw
    rw [hws]; exact hs
  have hmono := iter_mono (E := E) (C := C) (t := t) (R := fun v => v == s) (S := W) base n
  have hfixed : iter E C t n W = W := iter_closed hcl n
  have h1 := hmono v hv
  rw [hfixed] at h1
  exact h1

/-- Witness-checked cut: an explicit reachable set `W` with the source inside it, the target
outside it, and one-pass closure over the edges. Cheaper than `checkCut`'s blind closure for
graphs too large to `decide` the closure. The edge closure uses a boolean `List.all`, so its
decidable instance is flat in the edge count, not a nested chain over the edges. -/
def checkCutBy (E : List (Nat × Nat)) (C : Nat → Bool) (s t : Nat) (W : Nat → Bool) : Prop :=
  W s = true ∧ W t = false ∧ E.all (fun e => !(W e.1) || C e.2 || W e.2) = true

/-- A witness-checked cut is sound: the witness contains the reach, so the target is not
reachable from the source without crossing the cut. -/
theorem checkCutBy_sound {E : List (Nat × Nat)} {C : Nat → Bool} {s t : Nat} {W : Nat → Bool}
    (hCt : C t = false) (h : checkCutBy E C s t W) :
    reach E.length E C t s t = false := by
  obtain ⟨hs, ht, hall⟩ := h
  have hallv : ∀ e ∈ E, W e.1 = true → C e.2 = true ∨ W e.2 = true := by
    intro e he h1
    have hall_e := List.all_eq_true.mp hall e he
    simp_all [Bool.or_eq_true]
  have hcl : Closed (E := E) (C := C) (t := t) W := by
    intro v
    by_cases hvt : W v = true
    · exact (step_ext W v hvt).trans hvt.symm
    · have hkey : ¬(step E C t W v = true) := by
        intro hstep
        simp only [step, Bool.or_eq_true] at hstep
        rcases hstep with h1' | hany
        · exact hvt h1'
        · have hex := List.any_eq_true.mp hany
          obtain ⟨e, he, hbody⟩ := hex
          simp only [Bool.and_eq_true, beq_iff_eq] at hbody
          obtain ⟨⟨h1'', h2⟩, h3⟩ := hbody
          have hall_e := hallv e he h2
          simp only [Bool.or_eq_true, beq_iff_eq] at h3
          rw [h1''] at hall_e
          rcases h3 with h3 | h3
          · have hcv : C v = false := by
              cases hcv : C v with
              | false => rfl
              | true => simp [hcv] at h3
            simp [hcv, hvt] at hall_e
          · rw [h3] at hall_e
            simp [hCt, ht] at hall_e
      exact Bool.eq_false_iff.mpr hkey |>.trans (Bool.eq_false_iff.mpr hvt).symm
  have hsub := le_reach_of_closed (n := E.length) hs hcl
  cases hr : reach E.length E C t s t with
  | false => rfl
  | true =>
    simp [hsub t hr] at ht

/-- An exact corroboration certificate: `k` disjoint chains and a checked cut of size `k`. -/
structure ExactCert (n : Nat) (E : List (Nat × Nat)) (s t : Nat) where
  family : List Chain
  cut : List Nat
  sizes : family.length = cut.length
  valid : ∀ c ∈ family, Valid E c ∧ c.head? = some s ∧ c.getLast? = some t
  disjoint : DisjointFamily family
  bounded : Bounded n E
  checked : checkCut n E cut s t = true

/-- **Exactness.** No interior-disjoint family of valid `s`–`t` chains (of length ≥ 2)
is larger than the certificate's family. -/
theorem ExactCert.maximal {s t : Nat} (cert : ExactCert n E s t) (fam : List Chain)
    (hval : ∀ c ∈ fam, ∃ c', c = s :: c' ∧ Valid E c ∧ c'.getLast? = some t)
    (hd : DisjointFamily fam) : fam.length ≤ cert.family.length := by
  rw [cert.sizes]
  apply disjoint_le_cut fam cert.cut hd
  intro c hc
  obtain ⟨c', rfl, hv, hl⟩ := hval c hc
  have ht : t ∈ c' := List.mem_of_getLast? hl
  obtain ⟨v, hvc, hvt, hcut⟩ := cut_sound (t := t) cert.bounded cert.checked c' hv ht
  refine ⟨v, hcut, ?_⟩
  show v ∈ ((s :: c').drop 1).dropLast
  simp only [List.drop_one, List.tail_cons]
  exact mem_dropLast_of_ne_getLast hvc (by rw [hl]; simpa using fun h => hvt h.symm)

/-! ## Instances -/

/-- The ḥadīth of intentions (ids as in `Scripture.Islamic.Isnad`): every chain runs
0 → 1 → 2 → 3 → 4 and fans out from 4 to 5–9, then to the collector 10. -/
def intentionsEdges : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9),
   (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)]

/-- `{Yaḥyā}` is a checked cut: corroboration is **exactly** one. -/
def intentionsCert : ExactCert 11 intentionsEdges 0 10 where
  family := [[0, 1, 2, 3, 4, 5, 10]]
  cut := [4]
  sizes := rfl
  valid := by decide
  disjoint := by simp [DisjointFamily]
  bounded := by decide
  checked := by decide

/-- A two-strand report (*ʿazīz*): two disjoint chains, and a two-node cut. -/
def azizEdges : List (Nat × Nat) := [(0, 1), (1, 3), (0, 2), (2, 3), (1, 2)]

def azizCert : ExactCert 4 azizEdges 0 3 where
  family := [[0, 1, 3], [0, 2, 3]]
  cut := [1, 2]
  sizes := rfl
  valid := by decide
  disjoint := by decide
  bounded := by decide
  checked := by decide

/-- A cut that misses a chain is rejected by the checker. -/
example : checkCut 4 azizEdges [1] 0 3 = false := by decide

end Scripture.Core.Provenance.Menger
