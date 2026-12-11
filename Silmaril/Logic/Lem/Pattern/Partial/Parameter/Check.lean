module

public import Silmaril.Logic.Lem.Pattern.Partial.Parameter.Thms

/-! # Check the original lambda row before choosing its fallback -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Parameter
open Core Elaboration Linker

variable {P : Profile} {q r : Rules} {D : TypeModel} (part : Component (Parameter.rules P q) r D)
  {w : World} (hr : w.rules = some r) (lib : Imports w.frame) (ev : P.Evidence w.frame)
  {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}

/-- Check all the original bodies in order. The caller must justify the
exact source node from the resulting semantics and the listed children. -/
def checkRows (go : Recur w ns ps) (keys : Option (Keys.Context w ns ps))
    (span : Surface.Span) (p : Surface.Pattern) (qs : List Surface.Pattern) (rows : Expression.Rows)
    (hint : Option (Ty ps.length)) (node : Surface.ExprNode)
    (accept : letI := w.types
      letI := P.observations ev
      ∀ (l : Locals ps.length) (s : SameScope l ls Γ) (ts : Ctx ps.length (qs.length+1)) (b : Ty ps.length)
        (cs : List (@Clause w.types (P.observations ev) _ _ w.runtime l (Expression.packed ts) b)) (u : Term w.frag Γ (Ty.arrows ts b)),
        Aligned (P.resolver ev lib ns ps) rows cs → TupleArity.Consistent rows.arities →
        (∀ δ ρ xs, Returns δ ρ (Expression.pack δ ts xs) cs (b.denote δ).point
          (Curried.uncurry δ ts b ((s.inward u).eval w.runtime δ ρ) xs)) →
        r.step w.frame ns ps ls Γ node (Ty.arrows ts b) u (bodies rows cs)) :
    Check (Synth w ns ps ls Γ node) :=
  letI := w.types
  letI := P.observations ev
  let R := P.resolver ev lib ns ps
  let ⟨l, s⟩ := locals ls Γ
  do
    let (ts, result) ← inferParameters (ns := ns) R l p qs rows hint
    let a := Expression.packed ts
    let choose := keys.elim (fun _ => go) (fun c => c.parameters R (qs.length+1) a rows)
    let b ← resultTypeWith R l choose a rows span result
    let arities ← TupleArity.check span rows.arities
    match resolved : R.armsWith l a b (fun p => Expression.expect (lower (choose p)) b) rows with
    | .error err => .error err
    | .ok cs =>
      let finish := fun (v : Term w.frag l.ctx (Ty.arrows ts b))
          (spec : ∀ δ ρ xs, Returns δ ρ (Expression.pack δ ts xs) cs (b.denote δ).point
            (Curried.uncurry δ ts b (v.eval w.runtime δ ρ) xs)) =>
        let u := s.outward v
        let law := accept l s ts b cs u (aligned_of_resolved resolved) arities.down
          (by erw [show s.inward u = v from s.in_out v]; exact spec)
        Checked.adaptStep u (bodies rows cs) hr law (resolved_checkedWith choose resolved)
      if full : covered cs = true then
        let m := Expression.RowMatrix.mk cs resolved (covered_sound (cs := cs) full) arities.down
        return ⟨_, finish (m.curried (ts := ts)) (fun δ ρ xs => .inl ((m.curried_iff δ ρ xs _).mp rfl))⟩
      let L := w.listsIncludes hr rfl
      return ⟨_, finish (curried R L ts cs) (fun δ ρ xs => (curried_iff R L ts cs δ ρ xs _).mp rfl)⟩

def check (go : Recur w ns ps) (keys : Option (Keys.Context w ns ps))
    (span : Surface.Span) (p : Surface.Pattern) (qs : List Surface.Pattern) (rhs : Surface.Expr)
    (hint : Option (Ty ps.length)) : Check (Synth w ns ps ls Γ (.lambda (p :: qs) rhs)) :=
  checkRows hr lib ev go keys span p qs [(Expression.params p qs, rhs)] hint (.lambda (p :: qs) rhs)
    fun l s ts b cs u aligned arities law => part.rules.2.2.2 _ _ _ _ _ _ _ _ _
      (.inr (.lambda p qs rhs lib ev l s ts b cs u aligned arities law))

/-- Only patterned lambdas with a proposed type are intercepted. Other
forms retain the original hooks, including ordinary lambda inference. -/
def hooks (supply : (w : World) → w.rules = some r → w.types = D → Imports w.frame × P.Evidence w.frame) :
    Hooks (some r) D where
  expression w hr hd ns ps go ls Γ e hint :=
    match e with
    | ⟨span, .lambda (p :: qs) rhs⟩ => do
      guard (hint.isSome && (p :: qs).any (needsPattern ns))
      let (lib, h) := supply w hr hd
      return check (ps := ps) (ls := ls) (Γ := Γ) part hr lib h go none span p qs rhs hint
    | _ => none
  expressionGroup w hr hd ns ps go ls Γ δ e hint group :=
    match e with
    | ⟨span, .lambda (p :: qs) rhs⟩ => do
      guard (hint.isSome && (p :: qs).any (needsPattern ns))
      let (lib, h) := supply w hr hd
      let k : Option (Keys.Context w ns ps) := some ⟨go, ls, Γ, δ, group⟩
      let plain : Recur w ns ps := fun xs ctx t a => go xs ctx (δ.forward (ls := ls) xs ctx) t a none
      Keys.checkResult δ ⟨span, .lambda (p :: qs) rhs⟩ group
        (some (check part hr lib h plain k span p qs rhs hint))
    | _ => none

end Silmaril.Logic.Lem.Pattern.Partial.Parameter
