module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Closed.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Numbers

/-! # Read the selected scalar and remainder methods of the Set transformers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration
open Core Elaboration Literals Equations Enumeration Comprehension
open Cases (Reader Reading)
open CrossTarget.Scheduled (SpecPolicy)

variable {t r fs} (p : Standard.Prepared t) (b : DevelopmentWith r p.types fs)

theorem number_import (gov : SpecPolicy p r) (o : Numbers.Op (Numbers.Rational.types p.types))
    (owner : o.owner = "Num") (key : p.numbers.lookup o.key = some o)
    (has : b.files.jobs.any (Numbers.Agreement.installs o.key)) : o.Realized b.world.frame :=
  Proofs.installed p b gov o owner key has

def remainder? (gov : SpecPolicy p r) : Reader b.world binary := fun op => do
  let m := modulo p
  have targets : t = .hol ∨ t = .isabelle := by rw [← p.selected]; cases p.backend <;> simp [Word.Backend.target]
  if good : b.files.jobs.any (Numbers.Agreement.installs m.key) then
    let z ← Classes.Link.qualified? b.world m.key ⟨m.scheme,[]⟩
    let g : Closed b.world binary := .global ⟨_,z.val,Fin.elim0⟩
    have eq : value g = Nat.mod := by
      exact Proofs.mod_value p z.val z.property (number_import p b gov m rfl (lookup_modulo p targets) good) _
    have on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
    let ⟨e⟩ ← through? (a := binary) on (P := (· = Nat.mod)) (fun x => do
      let ⟨h⟩ ← sameValue? x g
      return ⟨h.trans eq⟩) 3 op
    return ⟨Nat.mod, e⟩
  else none

variable {w : World} {base : TypeModel} {hd : w.types = Scalar.types base}
  (on : w.rules.isSome) (i : Adapter.Imports base w hd) (hints : List Nat) {a : Ty 0}

def scalar? (x : Term Scalar.fragment Fin.elim0 a) : Reader w a := fun t => do
  let _ := Scalar.types base
  let v : Ground w a := cast (congrArg (fun D => @Val 0 D Fin.elim0 a) hd.symm)
    (x.value (Scalar.model base) Fin.elim0)
  have eq : value (x.map i.scalar.hom) = v :=
    eq_of_heq ((scalar_value i x).trans (cast_heq _ _).symm)
  let ⟨e⟩ ← through? on (P := (· = v)) (fun u => do
    let ⟨h⟩ ← Directives.Linker.compareFunctionsWith w.symbolEq (s := ⟨0,a⟩) u (x.map i.scalar.hom)
    return ⟨(congrFun (h w.types w.runtime) Fin.elim0).trans eq⟩) 4 t
  return ⟨v,e⟩

def numeral? (s : Scalar.Number) : Reader w s.ty := fun t => do
  let .app op arg := t.erase | none
  let op ← op.check Fin.elim0 (Scalar.numeral.arr s.ty)
  let arg ← arg.check Fin.elim0 Scalar.numeral
  let ⟨eq⟩ ← sameValue? t (.app op arg)
  let fn ← scalar? on i (Scalar.External.fromNumeral s).term op
  let x ← hints.findSome? fun n => scalar? on i (Scalar.payload n) arg
  return ⟨fn.val x.val, eq.trans ((congrFun fn.property _).trans (congrArg fn.val x.property))⟩

def integer? : Reader w Scalar.int := fun t => do
  if let some x := numeral? on i hints .int t then return x
  let .app op arg := t.erase | none
  let op ← op.check Fin.elim0 (Scalar.int.arr Scalar.int)
  let arg ← arg.check Fin.elim0 Scalar.int
  let ⟨eq⟩ ← sameValue? t (.app op arg)
  let fn ← scalar? on i Scalar.External.intNegate.term op
  let x ← numeral? on i hints .int arg
  return ⟨fn.val x.val, eq.trans ((congrFun fn.property _).trans (congrArg fn.val x.property))⟩

def narrow? (a u : Ty 0) (t : Core.Linked w.frag 0 1) : Option (Closed w u) := do
  let x ← t.check (Ctx.push Fin.elim0 a) u
  return (← Recursion.Ranked.narrow (Γ := Fin.elim0) (fun j => j.elim0) x).val

def negate? : Reader w (Scalar.int.arr Scalar.int) := fun x => do
  let .lam _ (.app op _) := x.erase | none
  let op ← narrow? Scalar.int (Scalar.int.arr Scalar.int) op
  let ⟨ok⟩ ← sameValue? x (.app (.lam (.lam (.app (.var 1) (.var 0)))) op)
  let fn ← scalar? on i Scalar.External.intNegate.term op
  return ⟨fn.val, ok.trans fn.property⟩

def plus? : Reader w (Scalar.natural.arr Scalar.natural) := fun x => do
  let .lam _ (.app (.app op t) _) := x.erase | none
  let op ← narrow? Scalar.natural (Numbers.binary Scalar.natural) op
  let t ← narrow? Scalar.natural Scalar.natural t
  let ⟨ok⟩ ← sameValue? x (lem_app% (.lam (.lam (.lam (lem_app% (Term.var 2) [.var 1,.var 0])))) [op,t])
  let fn ← scalar? on i (Scalar.External.arithmetic .natural .add).term op
  let u ← numeral? on i hints .natural t
  return ⟨fn.val u.val, ok.trans ((congrFun fn.property _).trans (congrArg fn.val u.property))⟩

def modSection (op : Closed w binary) (f : Closed w unary) (n : Closed w .nat) : Closed w unary :=
  lem_app% (.lam (.lam (.lam (.lam (lem_app% (Term.var 3) [.app (.var 2) (.var 0),.var 1]))))) [op,f,n]

def natural? (read : Reader w binary) : Reader w unary := fun x => part? on i hints x <|> do
  let .lam _ (.app (.app op inner) arg) := x.erase | none
  let op ← closed? binary op
  let g ← (Core.Linked.lam .nat inner).check Fin.elim0 unary
  let n ← closed? .nat arg
  let t := modSection op g n
  let ⟨ok⟩ ← sameValue? x (Directives.Linker.beta t)
  have eq : value x = value t := ok.trans (Directives.Linker.eval_beta w.runtime Fin.elim0 _ t)
  let ⟨rem,er⟩ ← read op
  let ⟨f,ef⟩ ← function? on i hints g
  let ⟨v,ev⟩ ← number? on i hints n
  return ⟨fun i => rem (f i) v, eq.trans (by
    change (fun i : Nat => value op (value g i) (value n)) = _
    erw [er, ef, ev]; rfl)⟩

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration
