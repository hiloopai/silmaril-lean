module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Laws.Thms

/-! # Typed bodies of the original Set comprehensions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension
open Core Elaboration Literals
open Standard.VerifiedTargets.Emitted.Comparison (Match)

variable {w : World} {n d : Nat} {Γ : Ctx n d} {a b : Ty n}
  (L : LogicLib w) (k : Codec w) (Q : Full w)

abbrev Test (w : World) (u : Ty n) := letI := w.types; Sugar.EqualityAt w.runtime u

/-- Preserve the generator's fallback and the final Boolean guard. -/
def visit (s : Term w.frag Γ (set a)) (f : Term w.frag (Γ.push a) (Sugar.setTy b)) :
    Term w.frag Γ (Sugar.setTy b) :=
  letI := w.types
  (Sugar.Domain.set (.full Q) (.app k.read s)).union L (bindValue L (.lam (.bool false)) f)

def emit (test : Test w a) (x : Term w.frag Γ a) : Term w.frag Γ (Sugar.setTy a) :=
  letI := w.types
  Pattern.branch L.data (.bool true) (L.setLiteral test [x]) (L.setLiteral test [])

abbrev bigTy := Ty.bool.arr ((set Pred).arr Pred)
abbrev left : Ty 2 := .param 0
abbrev right : Ty 2 := .param 1
abbrev both := left.prod right
abbrev family := left.arr (set right)
abbrev two (u v z : Ty 2) := Ty.bool.arr (Ty.bool.arr (u.arr (v.arr z)))
abbrev imageTy := two (left.arr right) (set left) (set right)
abbrev sigmaTy := two (set left) family (set both)
abbrev crossTy := two (set left) (set right) (set both)
abbrev bindTy := two family (set left) (set right)

def big : Body w.frag ⟨1, bigTy⟩ :=
  letI := w.types
  .lam (.lam (.app k.write (visit L k Q (a := Pred) (.var 0)
    (visit L k Q (a := Var) (.var 0) (emit L (.full Q) (.var 0))))))

def image : Body w.frag ⟨2, imageTy⟩ :=
  letI := w.types
  .lam (.lam (.lam (.lam (.app k.write (visit L k Q (a := left) (.var 0)
    (emit L (.full Q) (.app (.var 2) (.var 0))))))))

def pairs {m} {Δ : Ctx 2 m} (x : Term w.frag Δ (set left))
    (y : Term w.frag (Δ.push left) (set right)) : Term w.frag Δ (set both) :=
  letI := w.types
  let p := (Data.pair left right).map L.data.hom
  .app k.write (visit L k Q x (visit L k Q y (emit L (.prod (.full Q) (.full Q))
    (lem_app% p [.var 1, .var 0]))))

def sigma : Body w.frag ⟨2, sigmaTy⟩ :=
  .lam (.lam (.lam (.lam (pairs L k Q (.var 1) (.app (.var 1) (.var 0))))))

def cross : Body w.frag ⟨2, crossTy⟩ :=
  .lam (.lam (.lam (.lam (pairs L k Q (.var 1) (.var 1)))))

abbrev Big := Match ["Set","bigunion"] (big L k Q)
abbrev Image := Match ["Set","map"] (image L k Q)
abbrev Sigma := Match ["Set","sigma"] (sigma L k Q)
abbrev Cross := Match ["Set","cross"] (cross L k Q)

abbrev bindCtx := (((Ctx.push Fin.elim0 .bool).push .bool).push family).push (set left)

def flattened (u : Big L k Q) (f : Image L k Q) (z : Term w.frag bindCtx .bool) :
    Body w.frag ⟨2, bindTy⟩ :=
  .lam (.lam (.lam (.lam (lem_app% (Term.global ⟨_, u.sym, fun _ => right⟩)
    [.var 2, lem_app% (Term.global ⟨_, f.sym, args₂ left (set right)⟩) [.var 3, z, .var 1, .var 0]]))))

abbrev Bind (u : Big L k Q) (f : Image L k Q) (z : Term w.frag bindCtx .bool) :=
  Match ["Set","bigunionMap"] (flattened L k Q u f z)

abbrev bigCtx := ((Laws.dictCtx.push Var).push (set Pred)).push Pred
abbrev sigmaCtx := (((((Ctx.push Fin.elim0 right).push left).push family).push (set left)).push .bool).push .bool
abbrev crossCtx := (((Ctx.push Fin.elim0 (set right)).push (set left)).push .bool).push .bool

def memberAt (m : Symbol w .member) (z : Term w.frag Γ .bool)
    (x : Term w.frag Γ a) (s : Term w.frag Γ (set a)) : Term w.frag Γ .bool :=
  lem_app% (Term.global ⟨_, m.sym, fun _ => a⟩) [z,x,s]

def bigLaw (u : Big L k Q) (m : Symbol w .member) (z : Term w.frag bigCtx .bool) : Sentence w.frag :=
  letI := w.types
  let lhs : Term w.frag ((Laws.dictCtx.push Var).push (set Pred)) .bool :=
    memberAt (a := Var) m (.var 2) (.var 1) (lem_app% (Lists.Inline.Literal.ident _ u.sym) [.var 2, .var 0])
  let rhs := lem_app% (L.binary .conj)
    [memberAt (a := Pred) m z (.var 0) (.var 1), memberAt (a := Var) m (.var 3) (.var 2) (.var 0)]
  let D := Sugar.Domain.unbounded (.full Q) (a := Pred)
  let e := lem_app% (L.binary .equiv) [lhs, .app (D.someWhere L) (bindValue L (.bool false) rhs)]
  ⟨1, 1, Laws.dictCtx, Laws.every L Q (Laws.every L Q e)⟩

def sigmaLaw (u : Sigma L k Q) (m : Symbol w .member) (z : Term w.frag sigmaCtx .bool) :
    Sentence w.frag :=
  letI := w.types
  let lhs := memberAt (a := both) m z (lem_app% ((Data.pair left right).map L.data.hom) [.var 4, .var 5])
    (lem_app% (Lists.Inline.Literal.ident _ u.sym) [.var 0, .var 1, .var 2, .var 3])
  let rhs : Term w.frag sigmaCtx .bool := lem_app% (L.binary .conj)
    [memberAt (a := left) m (.var 0) (.var 4) (.var 2), memberAt (a := right) m (.var 1) (.var 5) (.app (.var 3) (.var 4))]
  ⟨2, 6, sigmaCtx, lem_app% (L.binary .equiv) [lhs,rhs]⟩

variable {key : Key} {e : Choice.Structural L Q} {eq : Choice.SetEqual L Q e}

def crossLaw (s : Sigma L k Q) (c : Cross L k Q) (f : Choice.Factory L Q eq key)
    (z : Term w.frag crossCtx .bool) : Sentence w.frag :=
  let a := Basic.cmpTy (set both)
  let op : Term w.frag crossCtx a := .app ((Data.fst a (a.prod .bool)).map w.data)
    (.app (.global ⟨_, f.sym, fun _ => both⟩) z)
  ⟨2, 4, crossCtx, lem_app% op
    [lem_app% (Lists.Inline.Literal.ident _ c.sym) [.var 0, .var 1, .var 2, .var 3],
     lem_app% (Lists.Inline.Literal.ident _ s.sym) [.var 0, .var 1, .var 2, .lam (.var 4)]]⟩

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension
