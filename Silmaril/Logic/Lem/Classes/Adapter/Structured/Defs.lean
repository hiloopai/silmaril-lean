module

public import Silmaril.Logic.Lem.Classes.Adapter.Expression
public import Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check
public import Silmaril.Logic.Lem.Elaboration.Resolve.Proposal

/-! # Joint inference of qualified functions with pattern parameters -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Structured

open Core
open Elaboration (Namespace World)
open Pattern.Linker
variable {F : Fragment}

/-- Only constructor tags from this scope may introduce a constructor
equation. These hints grant no literal, constructor or coverage rule. -/
def signatures (w : World) (ns : Namespace) (fuel : Nat) : Constraints.Queries 0 where
  arity? := fun p => (ns.constructorAt (Elaboration.components p)).map fun k =>
    ((w.lookup k).map fun e => Directives.arity e.1.body).getD 0
  literal? := fun
    | .bool _ => some .bool
    | .unit => some Library.Scalar.unit
    | .char .. => some Library.Scalar.char
    | .str .. => some Library.Scalar.string
    | _ => none
  annotation? := fun t => (Elaboration.lowerTypeIn ns [] fuel t).toOption.map (·.val)

/-- Keep domains in written order, including wildcards. Only named
binders enter the body context, in the pattern checker's scope order. -/
structure Problem (F : Fragment) where
  domains : List (Inference.Pattern 0)
  locals : Constraints.Bindings 0
  shape : Constraints.Shape 0
  body : Inference.Expr (source F) (locals.map Prod.fst).length

def collect (w : World) (ctx : Context) (ns : Namespace)
    (atom : Surface.Expr → Option (Elaboration.Entry (source w.frag))) (fuel : Nat)
    (ps : List Surface.Pattern) (e : Surface.Expr) : Option (Problem w.frag) := do
  let visit := Constraints.visitUsing w ns (signatures w ns fuel) false []
  let ((ds, bs), st) ← Constraints.arguments (ps.map visit) {next := 0}
  guard (bs.map Prod.fst).Nodup
  let t ← Elaboration.literalProposal (hintWorld w ctx) ns atom fuel (bs.map Prod.fst) e
  return ⟨ds, bs, st, t⟩

def Problem.generated (p : Problem F) :=
  Inference.generate (Constraints.context p.locals) p.shape.next p.body

def Problem.equations (p : Problem F) := p.shape.equations ++ p.generated.constraints

def Problem.arrow (p : Problem F) :=
  p.domains.foldr Inference.Pattern.arrow p.generated.type

/-- The entire arrow determines even the hidden instantiations in the
elaboration. Quantifying the body alone would discard unused inputs. -/
structure Solved (p : Problem F) where
  subst : Inference.Subst (@Inference.Head.arity 0)
  principal : Inference.Principal subst p.equations
  visible : ∀ i ∈ List.range p.generated.next, (subst i).vars ⊆ (Inference.Pattern.parameters (p.arrow.subst subst))

def Problem.solve (p : Problem F) : Option (Solved p) :=
  match h : Inference.solve p.equations with
  | none => none
  | some μ =>
    let vars := Inference.Pattern.parameters (p.arrow.subst μ)
    if hv : ∀ i ∈ List.range p.generated.next, (μ i).vars ⊆ vars
    then some ⟨μ, Inference.solve_principal h, hv⟩ else none

variable {p : Problem F}

def Solved.scheme (s : Solved p) := Inference.Pattern.scheme (p.arrow.subst s.subst)

def Solved.assign {m} (s : Solved p) (ρ : Nat → Ty m) (i : Nat) :=
  Inference.Pattern.decode Fin.elim0 ρ (s.subst i)

def Solved.args (s : Solved p) : Nat → Ty s.scheme.arity :=
  s.assign (Inference.Pattern.quantify (Inference.Pattern.parameters (p.arrow.subst s.subst)))

def Solved.decode (s : Solved p) := Inference.Pattern.decode Fin.elim0 s.args

def Solved.ctx (s : Solved p) : Ctx s.scheme.arity (p.locals.map Prod.fst).length :=
  fun i => s.decode (Constraints.context p.locals i)

def Solved.term (s : Solved p) :=
  (p.generated.link s.args).check s.ctx (s.decode p.generated.type)

/-- Requirements are read at the very same type arguments as the
recovered open body. Only a scheme crosses into mixed checking. -/
def infer (B : Backend F) (p : Problem F) : Option Qualified := do
  let s ← p.solve
  let t ← s.term
  let needs ← B.requirements t
  return ⟨s.scheme, needs.eraseDups⟩

end Silmaril.Logic.Lem.Classes.Adapter.Structured
