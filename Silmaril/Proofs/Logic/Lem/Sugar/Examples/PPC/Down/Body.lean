module

public import Silmaril.Proofs.Logic.Lem.Sugar.Examples.PPC.Down.Fix
public import Silmaril.Proofs.Logic.Lem.Sugar.Examples.PPC.Down.Pred

public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Proofs
open Core Elaboration Library.Collections
open Library.Collections.Sets.Iteration (decoded bounded)

variable {t : Surface.Target} {p : Standard.Prepared t} {r : Rules} {inc : Component p.rules r p.types}
  {fs : List Surface.File} {b : DevelopmentWith r p.types fs}
  (v : Dependencies p inc b) (lib : Client.Schemas.Imports p b)
  (δ : TyEnv 1) (e : @Val _ p.types δ (cmpTy elt)) (d : Bool) (s : @Val _ p.types δ (rel elt)) (x : (δ 0).carrier)

private abbrev both : TyEnv 2 := fun _ => δ 0

private def env : @Env _ _ p.types δ ctx :=
  letI := p.types
  ((((Recursion.emptyEnv δ).push e).push (a := .bool) d).push s).push (a := elt) x

private theorem diagonal_eval {l j} {Γ : Ctx 1 l} (op : b.world.frag.Const (projectQ j).lower)
    (ρ : @Env _ _ p.types δ Γ) :
    letI := p.types
    (diagonal op).eval (model p b) δ ρ = model p b _ op (both δ) :=
  letI := p.types
  eq_of_heq (Ref.eval_term ⟨_, op, fun _ => elt⟩ rfl _ _ ρ)

private theorem pred_eval (ρ : @Env _ _ p.types δ inner) :
    letI := p.types
    (predOp v.pred.ref.symbol).eval (model p b) δ ρ = v.pred.ref.apply (both δ) :=
  letI := p.types
  eq_of_heq (Ref.eval_term ⟨_, v.pred.ref.symbol, fun _ => elt⟩ rfl _ _ ρ)

include lib

private theorem bound_eq :
    letI := p.types
    (bound v.calls).eval (model p b) δ (env δ e d s x) = v.budget δ d s := by
  let _ := p.types
  dsimp only [bound, Dependencies.calls, Term.eval]
  erw [inst_eval v.size.ref.symbol δ, inst_eval v.un.ref.symbol δ, diagonal_eval, diagonal_eval]
  change v.size.ref.apply δ d (v.un.ref.apply δ d
    (v.dom.ref.apply (both δ) d d s) (v.ran.ref.apply (both δ) d d s)) = _
  apply congrArg (v.size.ref.apply δ d)
  apply (Library.Collections.Sets.Iteration.carrier p.carriers δ).injective
  change p.carriers.elts δ elt _ = p.carriers.elts δ elt _
  erw [Carriers.elts_encode, union_eq v lib, Carriers.union_eq]
  exact congrArg₂ (· ∪ ·) (domain_eq v (both δ) d d s) (range_eq v (both δ) d d s)

private theorem step_mem (u : @Val _ p.types δ xsTy) (y : (δ 0).carrier) :
    letI := p.types
    y ∈ p.carriers.elts δ elt ((step v.kit v.calls).eval (model p b) δ (env δ e d s x) u) ↔
      ∃ z ∈ p.carriers.elts δ elt u, (y,z) ∈ edges p.carriers δ s := by
  let _ := p.types
  dsimp only [step, Dependencies.calls, Term.eval]
  erw [image]
  refine Iff.trans (b := ∃ a ∈ Prod.fst '' edges p.carriers δ s,
    (∃ z ∈ p.carriers.elts δ elt u, (a,z) ∈ edges p.carriers δ s) ∧ a = y) ?_ ?_
  · apply exists_congr
    intro a
    apply and_congr
    · dsimp only [Term.eval]
      erw [diagonal_eval]
      exact Set.ext_iff.mp (domain_eq v (both δ) d d s) a
    apply and_congr _ Iff.rfl
    erw [any v.kit p.carriers]
    apply exists_congr
    intro z
    apply and_congr Iff.rfl
    dsimp only [Term.eval]
    erw [inst_eval v.member.ref.symbol δ, pred_eval]
    change v.member.ref.apply δ d a (v.pred.ref.apply (both δ) e e d d s z) = true ↔ _
    erw [member_eq v lib]
    exact pred_mem v lib (both δ) e e d d s a z
  · constructor
    · rintro ⟨_, _, h, rfl⟩; exact h
    · rintro ⟨z,h,edge⟩; exact ⟨y, ⟨(y,z),edge,rfl⟩, ⟨z,h,edge⟩,rfl⟩

private theorem step_eq :
    letI := p.types
    decoded p.carriers δ ((step v.kit v.calls).eval (model p b) δ (env δ e d s x)) =
      predecessors (edges p.carriers δ s) := by
  funext u
  ext y
  have h := step_mem v lib δ e d s x (p.carriers.encode δ elt u) y
  rw [Carriers.elts_encode] at h
  exact h

theorem body_eq (c : Verified p inc b) :
    p.carriers.elts δ elt (c.code.ref.apply δ e d s x) =
      bounded (predecessors (edges p.carriers δ s)) (c.deps.budget δ d s) {x} := by
  let _ := p.types
  let ρ := env δ e d s x
  erw [c.code.value]
  change p.carriers.elts δ elt ((inst (s := fixQ.lower) c.deps.fix.sym).eval (model p b) δ ρ d
    ((bound c.deps.calls).eval (model p b) δ ρ)
    ((step c.deps.kit c.deps.calls).eval (model p b) δ ρ)
    ((c.deps.kit.singleton (Γ := ctx) (a := elt) (.var 0)).eval (model p b) δ ρ)) = _
  erw [inst_eval (s := fixQ.lower) c.deps.fix.sym δ, fix_eq c.deps lib,
    step_eq c.deps lib, bound_eq c.deps lib, singleton]
  rfl

theorem budget_eq (fin : (endpoints (edges p.carriers δ s)).Finite) :
    v.budget δ d s = (endpoints (edges p.carriers δ s)).ncard := by
  obtain ⟨_, _, eq⟩ := size_eq v lib
  unfold Dependencies.budget
  erw [eq, Carriers.size, Carriers.elts_encode, ite_eq_left fin]

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Proofs
