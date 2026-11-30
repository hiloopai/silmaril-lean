module

public import Silmaril.Logic.Arithmetic.Hierarchy.Defs
import Silmaril.Proofs.Logic.Arithmetic.Hierarchy.Basic

@[expose] public section

namespace Silmaril.Logic.Arithmetic.Hierarchy

variable {n m level : ℕ} {q : Quantifier} {φ : Formula n}

theorem BoundedFormula.eval_toFormula (p : BoundedFormula n) (e : Assignment n) :
    p.toFormula.eval e ↔ p.Realize e :=
  Proofs.Logic.Arithmetic.Hierarchy.bounded_eval_toFormula p e

theorem Quantifier.eval_close (q : Quantifier) (e : Assignment n) (k : ℕ) (p : Formula (n + k)) :
    (q.close k p).eval e ↔ q.realizeBlock e k (fun a => p.eval a) :=
  Proofs.Logic.Arithmetic.Hierarchy.eval_close q e k p

theorem Prenex.eval_toFormula (p : Prenex q level n) (e : Assignment n) :
    p.toFormula.eval e ↔ p.Realize e :=
  Proofs.Logic.Arithmetic.Hierarchy.prenex_eval_toFormula p e

theorem Prenex.realize_rename (p : Prenex q level n) (ρ : Fin n → Fin m) (e : Assignment m) :
    (p.rename ρ).Realize e ↔ p.Realize (e ∘ ρ) :=
  Proofs.Logic.Arithmetic.Hierarchy.prenex_realize_rename p ρ e

theorem Prenex.realize_pad (p : Prenex q level n) (e : Assignment n) :
    p.pad.Realize e ↔ p.Realize e :=
  Proofs.Logic.Arithmetic.Hierarchy.prenex_realize_pad p e

theorem Prenex.realize_padDual (p : Prenex q level n) (e : Assignment n) :
    p.padDual.Realize e ↔ p.Realize e :=
  Proofs.Logic.Arithmetic.Hierarchy.prenex_realize_padDual p e

theorem Prenex.realize_dual (p : Prenex q level n) (e : Assignment n) :
    p.dual.Realize e ↔ ¬ p.Realize e :=
  Proofs.Logic.Arithmetic.Hierarchy.prenex_realize_dual p e

theorem IsPrenex.saturated (h : IsPrenex q level φ) : IsSemanticallyPrenex q level φ :=
  let ⟨p, hp⟩ := h
  ⟨p, fun e => hp ▸ p.eval_toFormula e⟩

theorem IsSemanticallyPrenex.pad (h : IsSemanticallyPrenex q level φ) :
    IsSemanticallyPrenex q (level + 1) φ :=
  let ⟨p, hp⟩ := h
  ⟨p.pad, fun e => (hp e).trans (p.realize_pad e).symm⟩

theorem IsSemanticallyPrenex.padDual (h : IsSemanticallyPrenex q level φ) :
    IsSemanticallyPrenex q.dual (level + 1) φ :=
  let ⟨p, hp⟩ := h
  ⟨p.padDual, fun e => (hp e).trans (p.realize_padDual e).symm⟩

theorem IsSemanticallyPrenex.neg (h : IsSemanticallyPrenex q level φ) :
    IsSemanticallyPrenex q.dual level φ.neg :=
  let ⟨p, hp⟩ := h
  ⟨p.dual, fun e => (not_congr (hp e)).trans (p.realize_dual e).symm⟩

end Silmaril.Logic.Arithmetic.Hierarchy
