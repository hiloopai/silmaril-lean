module

public import Silmaril.Logic.Lem.Numeric.Source.Pattern.Defs
public import Silmaril.Logic.Lem.Numeric.Solver.Thms

/-! # Width inference and checking of total vector patterns -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source

open Elaboration (Namespace Check reject)

def annotation (p : Surface.Pattern) := go p.val
where
  go : Surface.PatternNode → Option Surface.Ty
    | .typed _ t => some t
    | .alias ⟨_, p⟩ _ | .paren ⟨_, p⟩ => go p
    | _ => none
  termination_by structural p => p

variable (ns : Namespace) (s : Signature)

/-- Lem associates the independent segment widths to the right. -/
def totalWidth {k} : List (Core.NumExpr k) → Core.NumExpr k
  | [] => .lit 0
  | [w] => w
  | w :: v :: ws => .add w (totalWidth (v :: ws))

/-- Only a proposal. In particular, annotations are checked again
in the original scope, even when they do not contribute a width. -/
def widthWith (slot : Surface.Pattern → Option (Width s)) : Nat → Surface.Pattern → Option (Width s)
  | 0, _ => none
  | fuel+1, p => match p.val with
    | .vector ps => some (.lit ps.length)
    | .typed _ t =>
      match lowerTypeIn ns s.params fuel t with
      | .ok a => a.val.vector?.map Prod.snd
      | .error _ => do
        let u ← Partial.template? ns s.params fuel t
        return (← u.body.vector?).2
    | .paren p | .alias p _ => widthWith slot fuel p
    | .vectorConcat ps => do return totalWidth (← ps.mapM (widthWith slot fuel))
    | _ => slot p

def knownWidth := widthWith ns s (fun _ => none)

abbrev ReadCapture := (p : Surface.Pattern) → (a : s.params.Ty) →
  Check {c : Capture s a // Captures ns s p c}

def fill (sp : Surface.Span) (width : Surface.Pattern → Option (Width s))
    (read : ReadCapture ns s) (a : s.params.Ty) (w : Width s) :
    (mode : Bool) → (i : Width s) → (ps : List Surface.Pattern) →
    Check {c // Fills ns s mode a w i ps c}
  | _, i, [] =>
    if h : Solver.proves s.scheme.ranges (.eq i w) then .ok ⟨.wild, .done (Solver.sound h)⟩
    else reject sp "vector pattern does not fill its input"
  | false, i, p :: ps =>
    if h : Solver.proves s.scheme.ranges (.le (.add i (.lit 1)) w) then do
      let ⟨c, hc⟩ ← read p a
      let ⟨cs, hs⟩ ← fill sp width read a w false (.add i (.lit 1)) ps
      return ⟨.both (.item i (Solver.sound h) c) cs, .item hc hs⟩
    else reject p.span "unproved vector pattern element bound"
  | true, i, p :: ps => do
    let k ← match width p with
      | some k => pure k
      | none => do
        let some ws := ps.mapM width | reject p.span "ambiguous vector pattern widths"
        let some k := Solver.width? s.scheme.ranges (ws.foldl .add i) w
          | reject p.span "unproved vector pattern width"
        pure k
    if h : Solver.proves s.scheme.ranges (.le (.add i k) w) then
      let ⟨c, hc⟩ ← read p (.vector a k)
      let ⟨cs, hs⟩ ← fill sp width read a w true (.add i k) ps
      return ⟨.both (.part i k (Solver.sound h) c) cs, .part hc hs⟩
    else reject p.span "unproved vector pattern segment bound"

def readCaptureWith (slot : Surface.Pattern → Option (Width s)) : Nat → ReadCapture ns s
  | 0, p, _ => reject p.span "pattern depth exhausted"
  | fuel+1, ⟨sp, node⟩, a =>
    let go := readCaptureWith slot fuel
    let parts := fill ns s sp (widthWith ns s slot fuel) go
    match node with
    | .wild => .ok ⟨.wild, .wild⟩
    | .app ⟨x, []⟩ [] =>
      if h : ns.constructorAt [x.val] = none then .ok ⟨.bind x.val, .bind h⟩
      else reject sp "constructor in numeric pattern"
    | .paren p => do
      let ⟨c, hc⟩ ← go p a
      return ⟨c, .paren hc⟩
    | .alias p x => do
      let ⟨c, hc⟩ ← go p a
      return ⟨.both c (.bind x.val), .alias hc⟩
    | .typed p t => do
      let ⟨b, hb⟩ ← ascribed ns s.params fuel t (some a)
      if h : Solver.compatible s.scheme.ranges b a then
        let ⟨c, hc⟩ ← go p a
        return ⟨c, .typed hb (Solver.compatible_sound h) hc⟩
      else reject t.span "numeric pattern annotation mismatch"
    | .vector ps => do
      let some (b, w) := a.vector? | reject sp "expected a vector pattern input"
      if h : Ty.vector b w = a then
        let ⟨c, hc⟩ ← parts b w false (.lit 0) ps
        return h ▸ ⟨c, .vector hc⟩
      else reject sp "invalid vector profile"
    | .vectorConcat ps => do
      let some (b, w) := a.vector? | reject sp "expected a vector pattern input"
      if h : Ty.vector b w = a then
        let ⟨c, hc⟩ ← parts b w true (.lit 0) ps
        return h ▸ ⟨c, .concat hc⟩
      else reject sp "invalid vector profile"
    | _ => reject sp "unsupported or refutable numeric pattern"

def readCapture := readCaptureWith ns s (fun _ => none)

end Silmaril.Logic.Lem.Numeric.Source
