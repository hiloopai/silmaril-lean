module

public import Silmaril.Logic.Lem.Indreln.Source.Syntax.Defs
import Silmaril.Logic.Lem.Indreln.Source.Thms
import Silmaril.Logic.Lem.Reconstruction.Expression.Thms
import Silmaril.Logic.Lem.Core.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Syntax.Proofs
open Core Reconstruction.Expression
variable {w : Elaboration.World} {ps ls : List String} {m : Nat} {σ : Signature ps.length m}
  {c : Context w ps σ} {Γ : Ctx ps.length ls.length}

private theorem operand_iff {blocked e a} {t : Term w.frag Γ a} :
    ExpressionLinks w c.visible blocked (List.ofFn c.names) ps ls c.noModes Γ e t ↔
      ∃ u : Operand c ls Γ blocked e a, u.tree.emit Installed.code = t := by
  constructor
  · rintro ⟨ho, low, allowed⟩
    obtain ⟨u, hu, he⟩ := lowers_iff.mp low
    cases Term.erase_injective he
    exact ⟨⟨ho, u, hu, allowed⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u.ordinary, u.tree.lowers Installed.licensed u.valid, u.allowed⟩

private theorem atom_iff {name xs a} : AtomLinks c ls Γ name xs a ↔
    ∃ v : Atom c ls Γ name xs, v.emit = a := by
  constructor
  · rintro ⟨hn, ar, args⟩
    have read j := operand_iff.mp (args j)
    refine ⟨⟨a.rel, hn, ar, fun j => (read j).choose⟩, ?_⟩
    exact congrArg (Indreln.Atom.mk a.rel) (funext fun j => (read j).choose_spec)
  · rintro ⟨u, rfl⟩
    exact ⟨u.named, u.arity, fun j => operand_iff.mpr ⟨u.args j, rfl⟩⟩

private theorem premise_iff {e p} : PremiseLinks c ls Γ e p ↔
    ∃ v : Premise c ls Γ e, v.emit = p := by
  constructor
  · intro h
    induction h with
    | test ht => obtain ⟨u, rfl⟩ := operand_iff.mp ht; exact ⟨.test u, rfl⟩
    | call hs ha => obtain ⟨a, rfl⟩ := atom_iff.mp ha; exact ⟨.call hs a, rfl⟩
    | both op hc _ _ l r =>
      obtain ⟨u, rfl⟩ := l
      obtain ⟨v, rfl⟩ := r
      exact ⟨.both op hc u v, rfl⟩
    | paren _ ih => obtain ⟨v, rfl⟩ := ih; exact ⟨.paren v, rfl⟩
    | block _ ih => obtain ⟨v, rfl⟩ := ih; exact ⟨.block v, rfl⟩
  · rintro ⟨v, rfl⟩
    induction v with
    | test u => exact .test (operand_iff.mpr ⟨u, rfl⟩)
    | call hs a => exact .call hs (atom_iff.mpr ⟨a, rfl⟩)
    | both op hc _ _ l r => exact .both op hc l r
    | paren _ ih => exact .paren ih
    | block _ ih => exact .block ih

theorem links_iff {types r v} : RuleLinks c types r v ↔ ∃ u : Clause c types r, u.emit = v := by
  constructor
  · intro h
    obtain ⟨ctx, p, a, rfl, hs, ht, hp, ha⟩ := h.scoped
    obtain ⟨p, rfl⟩ := premise_iff.mp hp
    obtain ⟨a, rfl⟩ := atom_iff.mp ha
    exact ⟨⟨ctx, hs, ht, p, a⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact .mk u.ctx u.scope u.annotations
      (premise_iff.mpr ⟨u.premise, rfl⟩) (atom_iff.mpr ⟨u.head, rfl⟩)

end Silmaril.Logic.Lem.Indreln.Source.Syntax.Proofs
