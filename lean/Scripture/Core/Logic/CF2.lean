import Scripture.Core.Logic.Argumentation

/-!
# Layer 3 — CF2 semantics (SCC-recursive argumentation)

Stable semantics treats odd attack loops harshly: a three-way cycle has no
stable extension at all.  The SCC-recursive semantics CF2 (Baroni, Giacomin &
Guida 2005) treats odd and even loops alike, which is closer to how a Talmudic
*sugya* leaves a circular dispute open rather than empty.  Definition:

* if the framework has at most one strongly connected component, the CF2
  extensions are its **maximal conflict-free** sets;
* otherwise `E` is a CF2 extension iff for every component `S`, `E ∩ S` is a CF2
  extension of the framework restricted to `UP(S, E)` — the arguments of `S` not
  attacked from `E` outside `S`.

Sets are bitmasks over `Fin n`, so extensions of small frameworks are enumerated
and the results are decided by the kernel:

* `oddLoop_cf2` — the three-way cycle has exactly three CF2 extensions (one per
  argument), where stable semantics has none;
* `evenLoop_cf2` — mutual attack keeps its two resolutions;
* `chain_cf2` — an acyclic chain has the single grounded resolution;
* `census_three` — over **all 512** attack relations on three arguments
  (self-attacks included), CF2 is never empty and contains every stable
  extension (Baroni, Giacomin & Guida's inclusion, here exhausted by the kernel).

Layer: **L3**.
-/

namespace Scripture.Core.Logic.CF2

open Scripture.Core.Logic.Argumentation

variable {n : Nat}

def mem (S : Nat) (a : Fin n) : Bool := S.testBit a.val
def bit (a : Fin n) : Nat := 2 ^ a.val

/-- The mask of all `a` satisfying `p`. -/
def maskOf (p : Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun m a => if p a then m + bit a else m) 0

def subsetB (S U : Nat) : Bool := (List.finRange n).all fun a => !mem (n := n) S a || mem U a

/-- Reachability inside `U` by attack paths (iterated squaring, `n` rounds). -/
def reachK (att : AF n) (U : Nat) : Nat → Fin n → Fin n → Bool
  | 0 => fun a b => mem U a && mem U b && att a b
  | k + 1 => fun a b =>
    reachK att U k a b || (List.finRange n).any fun c => reachK att U k a c && reachK att U k c b

def reach (att : AF n) (U : Nat) : Fin n → Fin n → Bool := reachK att U n

/-- The strongly connected component of `a` inside `U`. -/
def scc (att : AF n) (U : Nat) (a : Fin n) : Nat :=
  maskOf fun b => mem U b && (b == a || (reach att U a b && reach att U b a))

/-- The components of `U` (as masks, without repetition). -/
def sccs (att : AF n) (U : Nat) : List Nat :=
  ((List.finRange n).filter (mem U)).foldl
    (fun acc a => let s := scc att U a; if acc.contains s then acc else acc ++ [s]) []

def conflictFree (att : AF n) (S : Nat) : Bool :=
  (List.finRange n).all fun a => (List.finRange n).all fun b => !(mem S a && mem S b && att a b)

/-- Maximal conflict-free inside `U`. -/
def maxCF (att : AF n) (U E : Nat) : Bool :=
  subsetB (n := n) E U && conflictFree att E &&
    (List.finRange n).all fun a => !(mem U a && !mem E a) || !conflictFree att (E ||| bit a)

/-- `UP(S, E)`: arguments of `S` not attacked by `E` from outside `S`. -/
def up (att : AF n) (S E : Nat) : Nat :=
  maskOf fun a => mem S a && !(List.finRange n).any fun b => mem E b && !mem S b && att b a

/-- CF2 membership with explicit fuel (each recursive universe is a proper subset). -/
def isCF2 (att : AF n) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, U, E =>
    subsetB (n := n) E U &&
      (let ss := sccs att U
       if ss.length ≤ 1 then maxCF att U E
       else ss.all fun S => isCF2 att k (up att S E) (E &&& S))

def full (n : Nat) : Nat := 2 ^ n - 1

/-- All CF2 extensions (as masks). -/
def cf2 (att : AF n) : List Nat :=
  (List.range (2 ^ n)).filter fun E => isCF2 att (n + 1) (full n) E

/-- Masks of stable extensions, for comparison. -/
def stableMasks (att : AF n) : List Nat :=
  (List.range (2 ^ n)).filter fun E => stableB att (fun a => mem E a)

def oddLoop : AF 3 := fun a b => b.val = (a.val + 1) % 3
def evenLoop : AF 2 := fun a b => a ≠ b
def chain3 : AF 3 := fun a b => b.val = a.val + 1

/-- Odd loop: three CF2 extensions `{0}`, `{1}`, `{2}`; no stable extension. -/
theorem oddLoop_cf2 : cf2 oddLoop = [1, 2, 4] ∧ stableMasks oddLoop = [] := by decide

/-- Even loop: two CF2 extensions, which are also its two stable extensions. -/
theorem evenLoop_cf2 : cf2 evenLoop = [1, 2] ∧ stableMasks evenLoop = [1, 2] := by decide

/-- Chain `0 → 1 → 2`: the single CF2 extension `{0, 2}` is the grounded one. -/
theorem chain_cf2 : cf2 chain3 = [5] ∧ stableMasks chain3 = [5] := by decide

/-- The attack relation on three arguments encoded by a 9-bit mask. -/
def attOf (bits : Nat) : AF 3 := fun a b => bits.testBit (3 * a.val + b.val)

set_option maxRecDepth 100000 in
/-- Exhaustive census: every framework on three arguments has a CF2 extension,
and every stable extension is a CF2 extension. -/
theorem census_three :
    (List.range 512).all (fun bits =>
      !(cf2 (attOf bits)).isEmpty &&
        (stableMasks (attOf bits)).all fun E => (cf2 (attOf bits)).contains E) = true := by
  decide

end Scripture.Core.Logic.CF2
