/-!
# Layer 1 — The *Yijing* hexagram space as the Boolean cube ℤ₂⁶

A hexagram is six lines read bottom to top, yang = 1, yin = 0.  With the
bottom line as the most significant bit, Shao Yong's *Xiantian* ("Earlier
Heaven", Fu Xi) sequence is plain binary counting — the correspondence Leibniz
recognized in Bouvet's diagram (*Explication de l'arithmétique binaire*, 1703):
Kun ䷁ = 0 … Qian ䷀ = 63.

Kernel-checked facts:

* the trigram square (lower, upper) is a bijection `Fin 8 × Fin 8 ≃ Fin 64`;
* the Fu Xi trigram order Qian, Dui, Li, Zhen, Xun, Kan, Gen, Kun is binary 7 → 0;
* line-wise complement (*cuogua* 錯卦) and line-order reversal (*zonggua* 綜卦)
  are commuting involutions; exactly 8 hexagrams are reversal-symmetric;
* the nuclear hexagram map (*hugua* 互卦, lines 2-3-4 / 3-4-5) sends every
  hexagram, after two iterations, into {Qian, Kun, Jiji, Weiji}; Qian and Kun are
  fixed points and Jiji ䷾ / Weiji ䷿ form a 2-cycle.

Layer: **L1**.
-/

namespace Scripture.Chinese.Yijing

/-- A hexagram as a 6-bit number; bit 5 = bottom line, bit 0 = top line. -/
abbrev Hex := Fin 64

/-- A trigram as a 3-bit number; bit 2 = bottom line. -/
abbrev Tri := Fin 8

/-- Line `k` (0 = bottom … 5 = top) of a hexagram. -/
def line (h : Hex) (k : Nat) : Bool := (h.val >>> (5 - k)) % 2 == 1

/-- Assemble a hexagram from six lines (bottom first). -/
def ofLines (l0 l1 l2 l3 l4 l5 : Bool) : Hex :=
  ⟨(l0.toNat <<< 5) + (l1.toNat <<< 4) + (l2.toNat <<< 3) + (l3.toNat <<< 2) +
    (l4.toNat <<< 1) + l5.toNat, by cases l0 <;> cases l1 <;> cases l2 <;> cases l3 <;>
      cases l4 <;> cases l5 <;> decide⟩

def lower (h : Hex) : Tri := ⟨h.val / 8, by omega⟩
def upper (h : Hex) : Tri := ⟨h.val % 8, by omega⟩
def stack (lo up : Tri) : Hex := ⟨lo.val * 8 + up.val, by omega⟩

/-- Trigram square bijection. -/
theorem stack_lower_upper (h : Hex) : stack (lower h) (upper h) = h := by
  apply Fin.ext; simp only [stack, lower, upper]; omega

theorem lower_stack (lo up : Tri) : lower (stack lo up) = lo := by
  apply Fin.ext; simp only [stack, lower]; omega

theorem upper_stack (lo up : Tri) : upper (stack lo up) = up := by
  apply Fin.ext; simp only [stack, upper]; omega

/-- The eight trigrams (bottom line = most significant bit). -/
def qianT : Tri := 7  -- ☰ heaven
def duiT : Tri := 6   -- ☱ lake (yang, yang, yin)
def liT : Tri := 5    -- ☲ fire
def zhenT : Tri := 4  -- ☳ thunder
def xunT : Tri := 3   -- ☴ wind
def kanT : Tri := 2   -- ☵ water
def genT : Tri := 1   -- ☶ mountain
def kunT : Tri := 0   -- ☷ earth

/-- Fu Xi (Earlier Heaven) trigram order is descending binary. -/
theorem fuxi_order_binary :
    [qianT, duiT, liT, zhenT, xunT, kanT, genT, kunT].map Fin.val = [7, 6, 5, 4, 3, 2, 1, 0] := by
  decide

def qian : Hex := 63   -- ䷀ 1
def kun : Hex := 0     -- ䷁ 2
/-- ䷾ 63 *Jiji* (After Completion): fire below, water above. -/
def jiji : Hex := stack liT kanT
/-- ䷿ 64 *Weiji* (Before Completion): water below, fire above. -/
def weiji : Hex := stack kanT liT

/-- *Cuogua*: change every line. -/
def complement (h : Hex) : Hex := ⟨63 - h.val, by omega⟩

/-- *Zonggua*: turn the figure upside down (reverse line order). -/
def reverse (h : Hex) : Hex :=
  ofLines (line h 5) (line h 4) (line h 3) (line h 2) (line h 1) (line h 0)

/-- *Hugua*: nuclear hexagram from inner lines 2-3-4 (lower) and 3-4-5 (upper),
counting lines 1–6 from the bottom. -/
def nuclear (h : Hex) : Hex :=
  ofLines (line h 1) (line h 2) (line h 3) (line h 2) (line h 3) (line h 4)

theorem complement_involutive : ∀ h : Hex, complement (complement h) = h := by decide
theorem reverse_involutive : ∀ h : Hex, reverse (reverse h) = h := by decide
theorem complement_reverse_comm : ∀ h : Hex, complement (reverse h) = reverse (complement h) := by
  decide

/-- Exactly 8 of the 64 hexagrams look the same upside down (the palindromes). -/
theorem reversal_symmetric_count :
    ((List.finRange 64).filter (fun h => reverse h == h)).length = 8 := by decide

/-- Complement has no fixed point. -/
theorem complement_no_fixed : ∀ h : Hex, complement h ≠ h := by decide

/-- Nuclear attractors: after two iterations every hexagram lies in {Qian, Kun, Jiji, Weiji}. -/
theorem nuclear_two_steps :
    ∀ h : Hex, nuclear (nuclear h) ∈ [qian, kun, jiji, weiji] := by decide

theorem nuclear_qian_fixed : nuclear qian = qian := by decide
theorem nuclear_kun_fixed : nuclear kun = kun := by decide
theorem nuclear_jiji_weiji_cycle : nuclear jiji = weiji ∧ nuclear weiji = jiji := by decide

/-- XOR of hexagrams (line-wise "change" composition) makes ℤ₂⁶ an abelian group;
complement is XOR with Qian. -/
def xor (a b : Hex) : Hex := ⟨(a.val ^^^ b.val) % 64, Nat.mod_lt _ (by decide)⟩

theorem complement_eq_xor_qian : ∀ h : Hex, complement h = xor h qian := by decide
theorem xor_self : ∀ h : Hex, xor h h = kun := by decide

end Scripture.Chinese.Yijing
