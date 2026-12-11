module

public import Silmaril.Logic.Lem.Recursion.Nominal.Single.Source

/-! # One step of the written match, with arbitrary recursive functions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Single
open Core Elaboration Reconstruction.Expression
variable {w : World} (M : @Model w.types w.frag)

def lists (u : Collect.Symbols w.frame) : Collect.Operations :=
  ⟨fun a b => M _ u.map (Collect.env₂ a b), fun a => M _ u.concat (fun _ => a),
   fun a => M _ u.append (fun _ => a)⟩

def tests (u : Predicate.Symbols w.frame) : Predicate.Operations :=
  ⟨M _ u.conj Fin.elim0, fun a => M _ u.all (fun _ => a)⟩

def earlier {p : Option Predicate.Prior} (δ : TyEnv 0) (u : Predicate.Argument w.frame p) :
    @Val 0 w.types δ (Predicate.test (Predicate.domain p)) :=
  match p, u with
  | _, .unused => fun _ => false
  | _, .supplied sym _ => M _ sym δ

variable {I : TypeModel} (δ : TyEnv 0)

/-- Decode the original fields. Apply the candidate at child positions
using the operations from the preceding lexical environment. -/
def collect (p : Collect.Program) (h : p.variant.group.Realizes I) (ops : Collect.Operations)
    (f : Val δ p.type) : Val δ p.type := fun x =>
  let a := h.out Fin.elim0 δ Collect.Variant.root x
  (p.clauses a.1).eval (I := I) δ a.2 ops f

def predicate (p : Predicate.Program) (h : p.subject.group.Realizes I) (ops : Predicate.Operations)
    (g : Val δ p.helper) (f : Val δ p.type) : Val δ p.type := fun x =>
  let a := h.out Fin.elim0 δ p.subject.root x
  (p.clauses a.1).eval (I := I) δ a.2 ops g f

def branch (a : Traversal.Tree) (all : Val δ (Traversal.All.ty a.edge)) (f : Val δ a.type) :
    (c : Fin 2) → Curried.Args δ (a.group.args Fin.elim0 Traversal.Tree.root c) → Val δ a.result :=
  Fin.cases (fun xs => xs (0 : Fin 1))
    (fun _ xs y => all (fun pair => f pair.2 y) (xs (0 : Fin 1)))

def traversal (a : Traversal.Tree) (h : a.group.Realizes I) (all : Val δ (Traversal.All.ty a.edge))
    (f : Val δ a.type) : Val δ a.type := fun x =>
  let z := h.out Fin.elim0 δ Traversal.Tree.root x
  branch (I := I) δ a all f z.1 z.2

namespace Matrix
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {d : Surface.DeclNode}

def laws (m : Matrix P t w s d) : Prop :=
  match m with
  | .collect _ _ _ _ _ u => lists M u.val = Collect.standard
  | .predicate _ _ _ _ _ u _ => tests M u.val = Predicate.standard
  | .traversal _ _ _ _ _ _ u => ∀ δ p xs, M _ u.val.sym δ p xs = List.all xs p

theorem runtime_laws (m : Matrix P t w s d) : m.laws w.runtime := by
  cases m with
  | collect _ _ _ _ _ u | predicate _ _ _ _ _ u _ | traversal _ _ _ _ _ _ u => exact u.property

abbrev Fn (m : Matrix P t w s d) := @Val 0 w.types δ m.type
abbrev Result (m : Matrix P t w s d) := @Env 0 _ w.types δ m.ctx → @Val 0 w.types δ m.result

def step (m : Matrix P t w s d) : m.Fn δ → m.Fn δ :=
  match m with
  | .collect u _ _ h _ l => Single.collect δ u.program h (lists M l.val)
  | .predicate u _ _ h _ l g => Single.predicate δ u.program h (tests M l.val) (earlier M δ g)
  | .traversal u _ _ _ h _ l => Single.traversal δ u.tree h (M _ l.val.sym (fun _ => @Ty.denote _ w.types δ u.tree.edge))

def applyLocals (m : Matrix P t w s d) : (m.Fn δ → m.Fn δ) → m.Result δ :=
  match m with
  | .collect .. | .predicate .. => fun k ρ => k (ρ (1 : Fin 2)) (ρ (0 : Fin 2))
  | .traversal .. => fun k ρ => k (ρ (1 : Fin 3)) (ρ (0 : Fin 3)) (ρ (2 : Fin 3))

def abstractLocals (m : Matrix P t w s d) : m.Result δ → m.Fn δ → m.Fn δ :=
  letI := w.types
  match m with
  | .collect .. | .predicate .. => fun k f x => k (Env.push (Env.push (fun i => i.elim0) f) x)
  | .traversal .. => fun k f x y => k (Env.push (Env.push (Env.push (fun i => i.elim0) y) f) x)

def meaning (m : Matrix P t w s d) : Handler m.Form (@Site.Value [] w.types δ)
  | _, _, _, .matchBody _, _ => m.applyLocals δ (m.step M δ)

/-- The actual source operand with the recursive name interpreted by
the candidate, universally over inputs and any forwarded argument. -/
def Satisfies (m : Matrix P t w s d) (f : m.Fn δ) : Prop :=
  letI := w.types
  ∀ i, f = m.abstractLocals δ ((m.tree i).denote (ps := []) M δ (m.meaning M δ)) f

theorem evaluate (m : Matrix P t w s d) (i) :
    letI := w.types
    m.abstractLocals δ ((m.tree i).denote (ps := []) M δ (m.meaning M δ)) = m.step M δ := by
  cases m <;> rfl

theorem satisfies_iff (m : Matrix P t w s d) (f : m.Fn δ) :
    m.Satisfies M δ f ↔ f = m.step M δ f := by
  simp only [Satisfies, evaluate]; exact ⟨fun h => h (Fin.cast m.count.symm 0), fun h _ => h⟩

end Matrix
end Silmaril.Logic.Lem.Recursion.Nominal.Single
