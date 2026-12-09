module

public import Silmaril.Semantics.SparcTso.Schedule.Defs
public import Silmaril.Semantics.SparcTso.ProgramOrder.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Finite.Sum
public import Silmaril.Semantics.StrictOrderExtension.Defs

/-!
# Witnesses: the printed generators of `<_{s(P,L)}` can be cyclic

* `LiteralSkip`: for `x := v`, `P = δ → x := v` and `L = x := v <_L δ`. Rules 5, 1
  and 3 give `(1,w) < (0,δ) < (0,w) < (1,w)`. `L` violates `SkipOp`.
* `LiteralStore`: `P = x := 1 → y := 1 → z = 0` and `L = z = 0 < x := 1 < y := 1`.
  Rule 5 with the global write `y := 1` as target, then rules 1 and 4, give
  `(1,x:=1) < (0,y:=1) < (0,z=0) < (1,x:=1)`. `L` satisfies `SkipOp` (there is no `δ`),
  so the restriction of rule 5 is needed on its own.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Schedule

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.SparcTso.Schedule
open Pomset

universe v w

theorem no_strictOrder_of_cycle {α : Type} {g : α → α → Prop} {a : α}
    (h : Relation.TransGen g a a) :
    ¬ ∃ r : α → α → Prop, (∀ x, ¬ r x x) ∧ (∀ {x y z}, r x y → r y z → r x z) ∧
      ∀ x y, g x y → r x y := by
  rintro ⟨r, hirr, htr, hg⟩
  have : ∀ {b}, Relation.TransGen g a b → r a b := by
    intro b hb
    induction hb with
    | single h => exact hg _ _ h
    | tail _ h ih => exact htr ih (hg _ _ h)
  exact hirr a (this h)

namespace LiteralSkip

open Silmaril.Semantics.SparcTso.Schedule.LiteralSkip

variable {Loc : Type v} {Val : Type w} (x : Loc) (v : Val)

theorem cases (e : (pomset x v).E) : e = d x v ∨ e = w x v := by
  obtain ⟨(⟨⟩ | ⟨⟩), _⟩ := e
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem d_ne_w : d x v ≠ w x v := fun h => by
  have := congrArg Subtype.val h
  simp [d, w] at this

theorem label_d : (pomset x v).label (d x v) = .skip := rfl

theorem label_w : (pomset x v).label (w x v) = .write x v := rfl

theorem lt_iff (a b : (pomset x v).E) : (pomset x v).lt a b ↔ a = d x v ∧ b = w x v := by
  constructor
  · obtain ⟨(⟨⟩ | ⟨⟩), _⟩ := a <;> obtain ⟨(⟨⟩ | ⟨⟩), _⟩ := b <;> intro h
    · exact (h : False).elim
    · exact ⟨rfl, rfl⟩
    · exact (h : False).elim
    · exact (h : False).elim
  · rintro ⟨rfl, rfl⟩
    exact trivial

instance : Finite (pomset x v).E :=
  Subtype.finite (α := PUnit.{1} ⊕ PUnit.{1})

theorem mem_ppo : pomset x v ∈ (Cmd.assign x (.val v)).ppo := ⟨_, v, rfl, rfl⟩

theorem programOrder : ProgramOrder (pomset x v) where
  po e := by rcases cases x v e with rfl | rfl <;> trivial
  finiteHeight _ := Subtype.finite

theorem write_eq {e : (pomset x v).E} (h : ((pomset x v).label e).IsWrite) : e = w x v := by
  rcases cases x v e with rfl | rfl
  · exact absurd h (by simp [label_d, Act.IsWrite])
  · rfl

theorem not_read (e : (pomset x v).E) : ¬ ((pomset x v).label e).IsRead := by
  rcases cases x v e with rfl | rfl <;> simp [label_d, label_w, Act.IsRead]

theorem tso (σ : Loc → Option Val) : TsoConsistent (pomset x v) (ord x v) σ where
  irrefl a h := d_ne_w x v (h.2 ▸ h.1)
  trans h₁ h₂ := absurd (h₁.2.symm.trans h₂.1) (d_ne_w x v)
  ordering a b ha hb hab := absurd ((write_eq x v ha).trans (write_eq x v hb).symm) hab
  value r y u h := absurd (by rw [h]; trivial) (not_read x v r)
  loadOp r _ hr := absurd hr (not_read x v r)
  storeStore a b ha hb h := by
    rw [write_eq x v ha, write_eq x v hb] at h; exact absurd h ((pomset x v).lt_irrefl _)
  fork a₁ a₂ a₃ h₂ h₃ hi := by
    rw [lt_iff] at h₂ h₃
    exact absurd (Or.inl (h₂.2.trans h₃.2.symm)) hi.1
  join a₁ a₂ a₃ h₁ h₂ hi := by
    rw [lt_iff] at h₁ h₂
    exact absurd (Or.inl (h₁.1.trans h₂.1.symm)) hi.1

theorem total : StrictOrderExtension.Total (ord x v) := by
  intro a b hab
  rcases cases x v a with rfl | rfl <;> rcases cases x v b with rfl | rfl
  · exact absurd rfl hab
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact absurd rfl hab

theorem not_skipOp : ¬ SkipOp (pomset x v) (ord x v) := fun h =>
  d_ne_w x v (h (d x v) (w x v) rfl ((lt_iff x v _ _).2 ⟨rfl, rfl⟩)).1

/-- `(1,w) < (0,δ) < (0,w) < (1,w)` under the printed generators. -/
theorem genLit_cycle :
    Relation.TransGen (GenLit (pomset x v) (ord x v)) (.inr ⟨w x v, trivial⟩) (.inr ⟨w x v, trivial⟩) :=
  .tail (.tail (.single (.afterFlush (Or.inr (Or.inr ((lt_iff x v _ _).2 ⟨rfl, rfl⟩)))
    ⟨rfl, rfl⟩ trivial)) (.po ((lt_iff x v _ _).2 ⟨rfl, rfl⟩))) (.bufFlush ⟨w x v, trivial⟩)

end LiteralSkip

namespace LiteralStore

open Silmaril.Semantics.SparcTso.Schedule.LiteralStore

theorem programOrder : ProgramOrder pomset where
  po e := by fin_cases e <;> trivial
  finiteHeight _ := Subtype.finite (α := Fin 3)

theorem tso : TsoConsistent pomset ord σ where
  irrefl a := Nat.lt_irrefl _
  trans := Nat.lt_trans
  ordering := by unfold AxO ord; decide
  value := by
    intro r y u h
    right; right
    fin_cases r <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun e he _ => ?_, fun e he _ => ?_, rfl⟩ <;>
      fin_cases e <;> simp [Act.IsWriteTo] at he
  loadOp := by unfold AxL ord; decide
  storeStore := by unfold AxS ord; decide
  fork := by unfold AxF Pomset.Incomparable Pomset.le ord; decide
  join := by unfold AxJ Pomset.Incomparable Pomset.le ord; decide

theorem total : StrictOrderExtension.Total ord := by
  unfold StrictOrderExtension.Total ord; decide

theorem skipOp : SkipOp pomset ord := by
  intro e a he; fin_cases e <;> simp at he

/-- `(1,x:=1) < (0,y:=1) < (0,z=0) < (1,x:=1)` under the printed generators. -/
theorem genLit_cycle :
    Relation.TransGen (GenLit pomset ord) (.inr ⟨0, trivial⟩) (.inr ⟨0, trivial⟩) :=
  .tail (.tail (.single (.afterFlush (Or.inl (Or.inr (by decide))) (by unfold ord; decide) trivial))
    (.po (show (1 : Fin 3) < 2 by decide)))
    (.beforeFlush (Or.inr (Or.inr (by decide))) (by unfold ord; decide))

end LiteralStore

end Silmaril.Proofs.Semantics.SparcTso.Schedule
