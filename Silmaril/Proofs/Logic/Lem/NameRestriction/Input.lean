module

public import Silmaril.Logic.Lem.NameRestriction.Defs

public section
namespace Silmaril.Logic.Lem.NameRestriction.Proofs
open Core Elaboration
variable {n : Nat} {ls : List String} {Γ : Ctx n ls.length} {rs : Table}

private def good (rs : Table) (xs : Option (List (Site n))) :=
  ∃ ys, xs = some ys ∧ ∀ i ∈ ys, Allowed rs i.type i.name.val

private theorem flat {β : Type} (f : β → Option (List (Site n))) (us : List β) :
    good rs (do return (← us.mapM f).flatten) ↔ ∀ u ∈ us, good rs (f u) := by
  induction us with
  | nil => simp [good]
  | cons u us ih =>
    rw [List.forall_mem_cons, ← ih, List.mapM_cons]
    cases f u <;> cases us.mapM f <;> simp [good, or_imp, forall_and]

private theorem append (u v : Option (List (Site n))) :
    good rs (do return (← u) ++ (← v)) ↔ good rs u ∧ good rs v := by
  cases u <;> cases v <;> simp [good, or_imp, forall_and]

private theorem triple (c u v : Option (List (Site n))) :
    good rs (do return (← c) ++ (← u) ++ (← v)) ↔ good rs c ∧ good rs u ∧ good rs v := by
  cases c <;> cases u <;> cases v <;> simp [good, or_imp, forall_and]

private theorem update (u : Option (List (Site n))) (v : Option (List (List (Site n)))) :
    good rs (do return (← u) ++ (← v).flatten) ↔ good rs u ∧ good rs (do return (← v).flatten) := by
  cases u <;> cases v <;> simp [good, or_imp, forall_and]

theorem input_iff (e : Surface.Expr) :
    (∃ xs, scrutinee? ls Γ e = some xs ∧ ∀ i ∈ xs, Allowed rs i.type i.name.val) ↔
      InputNames rs ls Γ e.val := by
  change good rs (scrutinee? ls Γ e) ↔ _
  induction e using scrutinee?.induct with
  | case1 sp p =>
    rw [scrutinee?]
    constructor
    · intro h; constructor; intro i eq
      simpa [good,eq] using h
    · rintro ⟨h⟩
      cases eq : ls.finIdxOf? p.root.val with
      | none => simp [good]
      | some i => simpa [good] using h i eq
  | case2 => simp [scrutinee?,good,InputNames.lit]
  | case3 _ _ ih | case4 _ _ ih | case5 _ _ _ ih | case6 _ _ _ _ ih =>
    rw [scrutinee?,ih]
    constructor
    · intro h; constructor; exact h
    · intro h; cases h; assumption
  | case7 sp u v iu iv =>
    rw [scrutinee?,append,iu,iv]
    exact ⟨fun h => .app h.1 h.2, fun h => by cases h; constructor <;> assumption⟩
  | case8 sp c u v ic iu iv =>
    rw [scrutinee?,triple,ic,iu,iv]
    exact ⟨fun h => .ite h.1 h.2.1 h.2.2, fun h => by cases h; grind⟩
  | case9 sp fs ih =>
    rw [scrutinee?, flat]
    constructor
    · intro h; exact .record (by simp) (fun f m => (ih f m).mp (h f m))
    · intro h f m; cases h with | record _ hf => exact (ih f m).mpr (hf f m)
  | case10 sp u fs iu ih =>
    rw [scrutinee?,update,iu,flat]
    constructor
    · rintro ⟨base,h⟩; exact .record (by simpa) (fun f m => (ih f m).mp (h f m))
    · intro h; cases h with | record hb hf => exact ⟨hb u rfl,fun f m => (ih f m).mpr (hf f m)⟩
  | case11 _ us ih | case12 _ us ih | case13 _ us ih =>
    rw [scrutinee?, flat]
    constructor
    · intro h; constructor; intro u m; exact (ih u m).mp (h u m)
    · intro h u m; cases h; rename_i hu; exact (ih u m).mpr (hu u m)
  | case14 e =>
    rw [scrutinee?] <;> try assumption
    constructor
    · simp [good]
    · cases e with
      | mk span node =>
        intro h
        cases h
        case record => cases ‹Option Surface.Expr› <;> grind
        all_goals grind

end Silmaril.Logic.Lem.NameRestriction.Proofs
