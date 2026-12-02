module

public import Init

@[expose] public section

namespace Silmaril.Milawa.Level9

universe u v w x y z

variable {Index : Type u} {World : Type v} {Theory : Type w} {Term : Type x}

/-- Milawa resolves a world index to the first matching entry in the list. -/
def findWorld [DecidableEq Index] (indexOf : World → Index) (index : Index)
    (worlds : List World) : Option World :=
  worlds.find? fun world => decide (indexOf world = index)

structure UrewriteRequest (Index : Type u) (Theory : Type w) (Term : Type x) where
  original : List Term
  result : List Term
  theory : Theory
  worldIndex : Index

def UrewriteRequest.resolve [DecidableEq Index] (request : UrewriteRequest Index Theory Term)
    (indexOf : World → Index) (worlds : List World) : Option (World × Theory) :=
  (findWorld indexOf request.worldIndex worlds).map fun world => (world, request.theory)

/-- Clause and appeal comparisons of `RW.WORLD-UREWRITE-LIST-BLDR-OKP`.
The caller obtains `recomputed` by running the rewriter in the resolved world
and theory. Term syntax, arity and world environment checks are separate. -/
def UrewriteRequest.matchesResult {Formula : Type y} [DecidableEq Term] [DecidableEq Formula]
    (request : UrewriteRequest Index Theory Term) (clauseFormula : List Term → Formula)
    (recomputed : List Term) (conclusion : Formula) (children : List Formula) : Bool :=
  decide (request.original ≠ [] ∧ request.result ≠ [] ∧
    recomputed = request.result ∧ conclusion = clauseFormula request.original ∧
    children = [clauseFormula request.result])

/-- In the unchanged-clause case, the residual proof already has the root
formula. The equality is on the entire ordered clause. -/
def UrewriteRequest.reuseUnchanged {Formula : Type y} {Proof : Formula → Type z}
    [DecidableEq Term] (request : UrewriteRequest Index Theory Term)
    (clauseFormula : List Term → Formula) (proof : Proof (clauseFormula request.result)) :
    Option (Proof (clauseFormula request.original)) :=
  if h : request.result = request.original then some (congrArg clauseFormula h ▸ proof) else none

end Silmaril.Milawa.Level9
