module

public import Silmaril.SSA.MixedSCBounds.Trail.Defs

public section
namespace Silmaril.Proofs.SSA.MixedSCBounds
open Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV
open Silmaril.SSA.MixedSCBounds.Trail

variable {𝔸 : Type}

private theorem list_support [DecidableEq 𝔸] [Infinite 𝔸] (xs : List (Val 𝔸)) :
    ∃ D : Finset 𝔸, ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → xs.map (π • ·) = xs := by
  induction xs with
  | nil => exact ⟨∅, fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨D, hd⟩ := ih
    refine ⟨supp x ∪ D, fun π h => ?_⟩
    rw [List.map_cons, smul_eq_of_fixes_supp (fun a ha => h a (Finset.mem_union_left _ ha)),
      hd π (fun a ha => h a (Finset.mem_union_right _ ha))]

theorem trail_support [DecidableEq 𝔸] [Infinite 𝔸] (x : Trail 𝔸) :
    ∃ D : Finset 𝔸, Supports (↑D : Set 𝔸) x := by
  obtain ⟨D, hd⟩ := list_support x.past
  refine ⟨supp x.last ∪ D, fun π h => ?_⟩
  change Trail.mk (π • x.last) (x.past.map (π • ·)) = x
  rw [smul_eq_of_fixes_supp (fun a ha => h a (Finset.mem_union_left _ ha)),
    hd π (fun a ha => h a (Finset.mem_union_right _ ha))]

private theorem before_smul (π : FinPerm 𝔸) (h : Hist 𝔸) (t : ℕ) :
    before (π • h) t = (before h t).map (π • ·) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [before, Hist.smul_msg, ih]
    cases h.msg t <;> rfl

private theorem before_congr (h g : Hist 𝔸) (t : ℕ) (he : ∀ n < t, h.msg n = g.msg n) :
    before h t = before g t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [before, he t (Nat.lt_succ_self t), ih (fun n hn => he n (Nat.lt_succ_of_lt hn))]

theorem trail_smul (π : FinPerm 𝔸) (h : Hist 𝔸) : ofHist (π • h) = π • ofHist h := by
  unfold ofHist
  rw [Hist.lastVal_smul, Hist.lastTs_smul, before_smul]
  rfl

theorem trail_one (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) :
    ofHist (Hist.one t ht e) = Trail.one e.1 := by
  have emp (u : ℕ) (hu : u ≤ t) : before (Hist.one t ht e) u = [] := by
    induction u with
    | zero => rfl
    | succ u ih =>
      have hn : (Hist.one t ht e).msg u = none :=
        Classical.byContradiction fun hm => (Nat.ne_of_lt hu) (Hist.one_msg_ne ht e hm)
      simp only [before, hn, ih (Nat.le_of_lt hu)]
  obtain ⟨v, V⟩ := e
  simp [ofHist, emp t le_rfl, Trail.one]

theorem trail_append (h : Hist 𝔸) (v : Val 𝔸) (V : RA.View 𝔸) :
    ofHist (h.add (h.lastTs + 1) (Nat.succ_pos _) (v, V)) = (ofHist h).push v := by
  have hl := Nat.lt_succ_self h.lastTs
  unfold ofHist
  rw [Hist.lastVal_add _ v V hl, Hist.lastTs_add _ _ hl,
    before_congr _ h _ (fun n hn => Hist.add_msg_ne _ _ _ (Nat.ne_of_lt hn)), before, h.msg_lastTs]
  rfl

theorem trail_member {h : Hist 𝔸} {e : Val 𝔸 × RA.View 𝔸} {t : ℕ} (he : h.msg t = some e) :
    e.1 ∈ (ofHist h).values := by
  have old (n : ℕ) (hn : t < n) : e.1 ∈ before h n := by
    induction n with
    | zero => exact (Nat.not_lt_zero _ hn).elim
    | succ n ih =>
      rcases (Nat.le_of_lt_succ hn).eq_or_lt with eq | lt
      · subst n
        simp only [before, he, List.mem_cons, true_or]
      · rw [before]
        cases h.msg n with
        | none => exact ih lt
        | some _ => exact List.mem_cons_of_mem _ (ih lt)
  rcases (Hist.le_lastTs (he ▸ Option.some_ne_none e)).eq_or_lt with eq | lt
  · subst t
    rw [h.msg_lastTs, Option.some.injEq] at he
    subst e
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (old _ lt)

end Silmaril.Proofs.SSA.MixedSCBounds
