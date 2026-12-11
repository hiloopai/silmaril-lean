module

public import Silmaril.Logic.Lem.Standard.Cmm.Adapter
public import Silmaril.Logic.Lem.Pattern.Partial.Standard

/-! # Explicit completion of Cmm's refutable parameters -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Cmm.Parameters
open Core Elaboration Recursion.Nominal

/-- These two clients permit a designated result on a parameter miss.
They do not lift the coverage requirement on explicit matches. -/
def hol (p : Prepared .hol) := p.parameterOver (standardPart p) (adapter p)

def isabelle (p : Prepared .isabelle) :=
  p.parameterOver (Component.right (a := Traversal.rules p.groups .isabelle) (b := p.rules) rfl)
    (Cmm.isabelle p)

variable {t : Surface.Target} {reg : Registry} {v : World} {fs : List Surface.File}
    (b : Build t reg v fs)

/-- The ordinary definition job retains the actual patterns, body and
preceding namespace. A qualified definition instead uses an installation job. -/
structure Formal (k : Key) where
  ns : Namespace
  spec : Option Signature
  span : Surface.Span
  first : Surface.Pattern
  rest : List Surface.Pattern
  body : Surface.Expr
  structured : simple first = none
  job : Job.definition k ns spec ⟨span, .lambda (first :: rest) body⟩ ∈ b.files.jobs

def formal? (k : Key) : Option (Formal b k) :=
  b.files.jobs.attach.findSome? fun
    | ⟨.definition key ns spec ⟨sp, .lambda (x :: xs) e⟩, h⟩ => do
      if eq : key = k ∧ (simple x).isNone then
        return ⟨ns, spec, sp, x, xs, e, Option.isNone_iff_eq_none.mp eq.2, eq.1 ▸ h⟩
      else none
    | _ => none

variable {b} {k : Key}

def Formal.node (s : Formal b k) := Surface.ExprNode.lambda (s.first :: s.rest) s.body

/-- The actual exported symbol denotes a checked row in an earlier
frame. The step contains the original alignment and the hit/point
equation at every input. Its children still lower in the final frame. -/
def Formal.Denotes (s : Formal b k) (P : Pattern.Linker.Profile) : Prop :=
  ∃ (sig : Signature) (w : World) (f : Extension w b.world) (u : Body w.frag sig.scheme)
    (c : b.world.frag.Const sig.scheme) (cs : List (Premise w.frag sig.params)),
    b.world.lookup k = some ⟨sig.scheme, c⟩ ∧
    (∀ δ, b.world.runtimeAt f.types_eq sig.scheme c δ = @Term.value _ w.types _ _ w.runtime u δ) ∧
    Pattern.Partial.Parameter.Step P w.frame s.ns sig.params [] Fin.elim0 s.node sig.result u cs ∧
    ∀ child ∈ cs, Lowers b.world s.ns sig.params child.locals child.ctx child.node child.type
      (child.term.map f.hom).erase

end Silmaril.Logic.Lem.Standard.Cmm.Parameters
