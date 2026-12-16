module

public import Silmaril.Calculi.MLIRSSA.CF.Thms
public import Silmaril.SSA.MLIRSSA.CF.Indexed.Thms
public import Silmaril.SSA.IndexedLambdaSSA.Expansion.Thms

/-! Finite-return equations over typed CF operation signatures. -/

@[expose] public section

namespace Silmaril.MLIRSSA.CF

open MLIR.Arith (Width Env)
open MLIR.Pure (OpSignature Eval)
open CategoryTheory Opposite
open SSA.CalculusInstitution

/-- All total, deterministic semantics for the user symbols. The i1 test is fixed. -/
structure Model (O : OpSignature) where
  eval : Eval O

variable {O P : OpSignature}

def Model.reduct (f : O ⟶ P) (M : Model P) : Model O :=
  ⟨fun {args w} p => M.eval (f args w p)⟩

/-- The signature category is the pointwise category of typed alphabets. -/
def models : OpSignatureᵒᵖ ⥤ Cat.{0,0} where
  obj O := Cat.of (Discrete (Model O.unop))
  map f := ⟨Discrete.functor (fun M => Discrete.mk (M.reduct f.unop))⟩
  map_id _ := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl))
  map_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl))

/-- The internal block counts and label types need not be equal on the two sides. -/
structure Interface where
  inputs : List Width
  outputs : List Width

abbrev Program (O : OpSignature) (a : Interface) :=
  Σ D, Graph O D a.inputs a.outputs

inductive Indexed.Target
  | tree
  | flat
  | lambdaSSA

inductive Presentation
  | mlir
  | lexical
  | ordinary
  | lambdaSSA
  | forms (d : SSA.Indexed.Dialect) (t : Indexed.Target)

def Indexed.Target.binary : Indexed.Target → Presentation
  | .tree => .lexical
  | .flat => .ordinary
  | .lambdaSSA => .lambdaSSA

namespace Presentation

def Code (p : Presentation) (O : OpSignature) (a : Interface) : Type :=
  match p with
  | .mlir => Program O a
  | .lexical => SSA.Rgn (vocab O) [layout a.inputs] [layout a.outputs]
  | .ordinary => SSA.Ord.WfProg (vocab O) [layout a.inputs] [layout a.outputs]
  | .lambdaSSA => Native O
  | .forms d .tree => SSA.Indexed.Region d (vocab O) [layout a.inputs] [layout a.outputs]
  | .forms d .flat => SSA.Indexed.Flat d (vocab O) [layout a.inputs] [layout a.outputs]
  | .forms d .lambdaSSA => SSA.IndexedLambdaSSA.Region d (Calculi.SSABridge.Op (vocab O))

variable {a : Interface}

noncomputable def compile (p : Presentation) (g : Program O a) : p.Code O a :=
  match p with
  | .mlir => g
  | .lexical => CF.lexical g.2
  | .ordinary => CF.ordinary g.2
  | .lambdaSSA => native g.2
  | .forms d .tree => Indexed.tree d g.2
  | .forms d .flat => Indexed.flat d g.2
  | .forms d .lambdaSSA => SSA.IndexedLambdaSSA.Region.quote d (native g.2)

/-- The whole native exit relation, so a spurious label or malformed output is observable. -/
abbrev Outcome (a : Interface) := Env a.inputs → Nat → Isotope.Value MLIR.Arith.Atom → Prop

def encoded (ev : Eval O) (r : Env a.inputs → Env a.outputs → Prop) : Outcome a :=
  fun x l v => l = 0 ∧ ∃ y, r x y ∧ wordPacket ev y = v

def lexicalOutcome (ev : Eval O) (r : Code .lexical O a) : Outcome a :=
  encoded ev fun x y => resultTag ev y ∈ (interp ev).interpL r.tr (initial ev x)

def observe (p : Presentation) (M : Model O) : p.Code O a → Outcome a :=
  match p with
  | .mlir => fun g => encoded M.eval (returns M.eval g.2)
  | .lexical => lexicalOutcome M.eval
  | .ordinary => fun g => lexicalOutcome M.eval (g.der.reg g.prog)
  | .lambdaSSA => fun r => jumps M.eval r
  | .forms _ .tree => fun r => lexicalOutcome M.eval r.expand
  | .forms _ .flat => fun g => lexicalOutcome M.eval (g.expand.der.reg g.expand.prog)
  | .forms _ .lambdaSSA => fun r => jumps M.eval r.expand

variable (p : Presentation)

/-- Raw equations compare whole relations, in the local alphabet of the equation. -/
def raw : Language OpSignature := ⟨fun _ => Interface, fun {O} a => p.Code O a⟩

def semantics : Semantics p.raw where
  models := models
  Den _ a := Outcome a
  eval M _ c := p.observe M.as c

/-- Denotational representation of the quotient of compiled codes by agreement
in every model. A class stores no representative, graph, or termination evidence. -/
def Classes (O : OpSignature) (a : Interface) :=
  Set.range (fun g : Program O a => fun M => p.observe M (p.compile g))

noncomputable def classOf (g : Program O a) : p.Classes O a :=
  ⟨fun M => p.observe M (p.compile g), g, rfl⟩

def normalized : Language OpSignature := ⟨fun _ => Interface, fun {O} a => p.Classes O a⟩

def normalizedSemantics : Semantics p.normalized where
  models := models
  Den _ a := Outcome a
  eval M _ c := c.val M.as

end Presentation

namespace Indexed.Target

variable (t : Indexed.Target) (d : SSA.Indexed.Dialect) {a : Interface}

/-- Expansion has a section on the complete raw target language. -/
def split : SSA.IndexedProducts.Split ((Presentation.forms d t).Code O a) (t.binary.Code O a) :=
  match t with
  | .tree => SSA.Indexed.Region.split d
  | .flat => SSA.Indexed.Flat.split d
  | .lambdaSSA => SSA.IndexedLambdaSSA.Region.presentation d

theorem expand_compile (g : Program O a) :
    (t.split d).expand ((Presentation.forms d t).compile g) = t.binary.compile g := by
  cases t
  · exact Indexed.tree_expand d g.2
  · exact Indexed.flat_expand d g.2
  · exact SSA.IndexedLambdaSSA.Region.expand_quote d _

theorem observe_expand (M : Model O) (x : (Presentation.forms d t).Code O a) :
    (Presentation.forms d t).observe M x = t.binary.observe M ((t.split d).expand x) := by
  cases t <;> rfl

end Indexed.Target
end Silmaril.MLIRSSA.CF
