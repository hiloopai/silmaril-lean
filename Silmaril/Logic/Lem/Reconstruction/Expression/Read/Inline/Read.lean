module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline.Thms

/-! # Proposing literal insertions and contracted applications -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline
open Core Elaboration Directives
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {a b : Ty ps.length} (target : Surface.Target)

abbrev Offer (ns : Namespace) (e : Surface.ExprNode) (t : Term w.frag Γ b) :=
  Proposal w (X := Form w target ns ps) code ready ⟨ls, Γ, e, b⟩ t

/-- Check the preferred body, including all inferred type arguments.
A local binding prevents an inline reference at the same spelling. -/
def reference? (ns : Namespace) (p : Surface.Path) (t : Term w.frag Γ b) :
    Option (Offer target ns (.ident p) t) := do
  if free : ls.finIdxOf? p.root.val = none then
    let .ok ⟨k, hk⟩ := ns.resolve p.root.span (components p) | none
    if mark : Linker.marked target ns p k then
      match selected : w.inlineAt k with
      | none => none
      | some body => do
        let .ok args := instanceArgs (ps := ps) body.scheme (some b) p.root.span | none
        let ref : Ref w.frag ps.length := ⟨body.scheme, body.sym, args⟩
        if eq : ref.type = b then
          let check (v : Term w.frag Γ ref.type) : Option (Offer target ns (.ident p) v) := do
            let some ⟨h⟩ := same? w (Linker.insertBody ref body.term) v | none
            return ⟨0, _, .ref body args free hk mark selected, fun j => j.elim0, h, trivial⟩
          (eq ▸ check : (v : Term w.frag Γ b) → Option (Offer target ns (.ident p) v)) t
        else none
    else none
  else none

/-- The two original children still have to pass the joint reader,
even when beta contraction discards the operand. -/
def application? (go : Recur w ns ps) (f x : Surface.Expr) (t : Term w.frag Γ b) :
    Option (Offer target ns (.app f x) t) := do
  if mark : Linker.inlineHead target ns ls f.val then
    let check (a : Ty ps.length) : Option (Offer target ns (.app f x) t) := do
      let .ok fn := (go ls Γ f (some (.arr a b))).bind (requireType f.span (.arr a b)) | none
      let .ok arg := (go ls Γ x (some a)).bind (requireType x.span a) | none
      let qs : Fin 2 → Site ps := Fin.cons ⟨ls, Γ, f.val, .arr a b⟩ (fun _ => ⟨ls, Γ, x.val, a⟩)
      let cs : ∀ j, (qs j).Code w.frag := Fin.cases fn.term (fun _ => arg.term)
      let tag : Form w target ns ps ⟨ls, Γ, .app f x, b⟩ qs := .app mark
      let some ⟨h⟩ := same? w (code tag cs) t | none
      return ⟨2, qs, tag, cs, h, trivial⟩
    if let some (a, _) := Linker.arrowHint w ns ps ls Γ f x (some b) then
      check a
    else if let .ok ⟨a, _⟩ := go ls Γ x none then check a
    else if let .ok ⟨.arr a _, _⟩ := go ls Γ f none then check a
    else none
  else none

def proposer (go : Recur w ns ps) : Proposer w (X := Form w target ns ps) code ready
  | ⟨_, _, .ident p, _⟩, t => reference? target ns p t
  | ⟨_, _, .app f x, _⟩, t => application? target go f x t
  | _, _ => none

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline
