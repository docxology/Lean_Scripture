/- gate4
id: naskh-khamr
tradition: islamic
debate: "Naskh (abrogation) in the staged prohibition of khamr: the latest ruling in revelation order governs"
claimed_layer: 3
proposer: hand-written for this log
expected: accepted
premise: "The order 16:67 < 2:219 < 4:43 < 5:90 is the four-stage chronology commonly reported in the tafsir and naskh literature. It is data in this candidate, not derivable from the text; whether 16:67 is abrogated or merely descriptive is itself debated."
anchors:
  - shard: quran
    ref: "Q 2:106"
    quote: "مَا نَنسَخْ مِنْ آيَةٍ"
  - shard: quran
    ref: "Q 16:67"
    quote: "تَتَّخِذُونَ مِنْهُ سَكَرًا وَرِزْقًا حَسَنًا"
  - shard: quran
    ref: "Q 2:219"
    quote: "قُلْ فِيهِمَا إِثْمٌ كَبِيرٌ وَمَنَافِعُ لِلنَّاسِ"
  - shard: quran
    ref: "Q 4:43"
    quote: "لَا تَقْرَبُوا الصَّلَاةَ وَأَنتُمْ سُكَارَىٰ"
  - shard: quran
    ref: "Q 5:90"
    quote: "إِنَّمَا الْخَمْرُ وَالْمَيْسِرُ"
-/

namespace Gate4.Naskh

inductive Status | permitted | discouraged | restricted | prohibited
  deriving DecidableEq, Repr

structure Ruling where
  verse : String
  order : Nat      -- position in revelation order (the stated premise)
  status : Status

/-- The four stages; `governing` reads only `order`, never the listing order. -/
def khamr : List Ruling :=
  [⟨"Q 16:67", 1, .permitted⟩, ⟨"Q 2:219", 2, .discouraged⟩,
   ⟨"Q 4:43", 3, .restricted⟩, ⟨"Q 5:90", 4, .prohibited⟩]

/-- The governing ruling: the latest in revelation order. -/
def governing : List Ruling → Option Ruling
  | [] => none
  | r :: rs =>
    match governing rs with
    | none => some r
    | some s => if s.order < r.order then some r else some s

theorem governing_mem : ∀ (l : List Ruling) (s : Ruling), governing l = some s → s ∈ l
  | [], _, h => by simp [governing] at h
  | r :: rs, s, h => by
    simp only [governing] at h
    cases hg : governing rs with
    | none => simp only [hg, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    | some s' =>
      simp only [hg] at h
      by_cases hlt : s'.order < r.order
      · simp only [hlt, ite_true, Option.some.injEq] at h; subst h; exact List.mem_cons_self
      · simp only [hlt, ite_false, Option.some.injEq] at h; subst h
        exact List.mem_cons_of_mem _ (governing_mem rs s' hg)

/-- On the stated chronology, *khamr* is prohibited. -/
theorem khamr_prohibited : (governing khamr).map (·.status) = some .prohibited := by decide

/-- The verdict does not depend on the order in which the rulings are listed. -/
theorem listing_irrelevant : (governing khamr.reverse).map (·.status) = some .prohibited := by decide

/-- A strictly later ruling always governs (*al-nāsikh* follows *al-mansūkh*). -/
theorem later_governs (l : List Ruling) (r : Ruling) (h : ∀ s ∈ l, s.order < r.order) :
    governing (r :: l) = some r := by
  simp only [governing]
  cases hg : governing l with
  | none => rfl
  | some s => simp [h s (governing_mem l s hg)]

end Gate4.Naskh
