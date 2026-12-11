module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Source

/-! # Check both stored Map operators at their dictionary-prefixed schemes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
open Core Elaboration
open Indreln.Source.Adapter (maybeTy)
variable {w : World} (i : Input w) (q : Quant) (o : Options i)
    (l : Slot i .lookup) (eq : Comparison i inner (maybeTy V)) (Q : Full i)

theorem validated (δ : TyEnv 2) (s : sym w q)
    (ok : letI := types i.base
      ∀ δ ρ, (expand w i.target s.term).eval i.model δ ρ = (template i q o l eq Q).eval i.model δ ρ) :
    letI := types i.base
    ∀ dk dv P m, i.model sig s.sym δ dk dv P m = true ↔ q.pairs m (fun k v => P k v = true) :=
  Proofs.validated i q o l eq Q δ s ok

/-- Only the complete typed comparison licenses the law. The pattern
match proposes the quantifier and the method for comparing two Maybes. -/
def definition? : Option (Definition i q) := do
  let s ← Library.Lists.Inline.Check.resolve w q.key sig.body
  let v := expand w i.target s.term
  let .lam _ (.lam _ (.lam _ (.lam _ z))) := v.erase | none
  let u ← match q, z with
    | .all, x => some x
    | .any, .app (.app (.app _ x) _) _ => some x
    | _, _ => none
  let .app (.global r) (.lam _ (.app (.app _ (.app _ (.lam _ (.app (.app _ (.app (.app _ y) _)) _)))) _)) :=
    u | none
  let .app (.app g _) _ := y | none
  let eq ← comparator? i inner (maybeTy V) g
  let Q ← full? i r
  let l ← slot? i .lookup
  let ⟨ok⟩ ← equal? i v (template i q o l eq Q)
  return ⟨s, fun δ => validated i q o l eq Q δ s ok⟩

/-- Check the use of the actual all symbol by inline any *before*
expanding it. This matters when only all is replaced by a printer. -/
def dual (f : sym w .all) : Body w.frag sig :=
  letI := types i.base
  let np : Term w.frag outer (predTy K V) :=
    .lam (.lam (i.L.neg (lem_app% (Term.var 3) [.var 1, .var 0])))
  let u : Term w.frag outer sig.body := Library.Lists.Inline.Literal.ident _ f.sym
  .lam (.lam (.lam (.lam (i.L.neg (lem_app% u [.var 3, .var 2, np, .var 0])))))

structure Definitions (i : Input w) where
  all : Definition i .all
  any : Definition i .any
  inlineAny : (any.symbol.check w.symbolEq (dual i all.symbol)).isSome

def Definitions.get {i : Input w} (v : Definitions i) : (q : Quant) → Definition i q
  | .all => v.all
  | .any => v.any

variable {t : Surface.Target} {ss : Sources} (d : Standard.Linked t ss) {p : Standard.Profile t}

def definitions? (h : Standard.linkSources t ss (profile := p) = .ok d)
    (ready : d.prepared.collections?.isSome) : Option (Definitions (inputs d ready)) :=
  if ok : unreserved d.source.inputs p then do
    let i := inputs d ready
    let o ← options? d ready (allocated (prepared h) ok)
    let a ← definition? i .all o
    let b ← definition? i .any o
    if body : (b.symbol.check d.development.world.symbolEq (dual i a.symbol)).isSome then
      return ⟨a, b, body⟩
    else none
  else none

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
