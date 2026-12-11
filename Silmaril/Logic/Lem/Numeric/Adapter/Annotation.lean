module

public import Silmaril.Logic.Lem.Numeric.Adapter.Resolve
public import Silmaril.Logic.Lem.Numeric.Adapter.Domains

/-! # Generalization of annotated arguments and independent vector segments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Elaboration (Frame Namespace Key Check)

def lengthVars : Surface.LengthNode → List String
  | .const _ => []
  | .var x => [x]
  | .paren x => lengthVars x.val
  | .plus a b | .times a b => lengthVars a.val ++ lengthVars b.val

mutual

/-- Names in source order. Numeric and ordinary binders are disjoint. -/
def typeVars (sp : Surface.Span) : Surface.TypeNode → List Surface.Param
  | .var x => [.ty ⟨sp, x⟩]
  | .length x => (lengthVars x.val).map fun y => .length ⟨x.span, y⟩
  | .paren x => typeVars x.span x.val
  | .arrow a b => typeVars a.span a.val ++ typeVars b.span b.val
  | .tuple ts | .app _ ts => argsVars ts
  | .wild | .backend .. => []

def argsVars : List Surface.Ty → List Surface.Param
  | [] => []
  | t :: ts => typeVars t.span t.val ++ argsVars ts

end

def annotations : Surface.ExprNode → List Surface.Ty
  | .lambda ps e =>
    ps.filterMap Source.annotation ++ annotations e.val
  | .cases none [(p, e)] => (Source.annotation p).toList ++ annotations e.val
  | .typed _ t => [t]
  | .paren e | .block e => annotations e.val
  | _ => []

/-- These slot names cannot be written as Lem parameters. Source positions
distinguish even anonymous segments in separate arguments. -/
def slotName (sp : Surface.Span) : String := "#" ++ toString sp.start.offset

/-- Only unannotated concatenation parameters introduce fresh sizes.
Elements of a literal pattern occupy one position each. -/
def segmentSlots : Nat → Bool → Surface.Pattern → Option (List String)
  | 0, _, _ => none
  | fuel+1, part, p => match p.val with
    | .paren q | .alias q _ => segmentSlots fuel part q
    | .vectorConcat ps => (ps.mapM (segmentSlots fuel true)).map List.flatten
    | .vector _ => some []
    | .app ⟨_, []⟩ [] | .wild => if part then some [slotName p.span] else none
    | _ => none

def leading : Surface.ExprNode → List Surface.Pattern
  | .lambda ps e => ps ++ leading e.val
  | .cases none [(p, e)] => p :: leading e.val
  | .paren e | .block e => leading e.val
  | _ => []

def freeParams (rhs : Surface.Expr) : Source.Params :=
  let ps := Source.partition (argsVars (annotations rhs.val))
  (leading rhs.val).foldl (fun vars p =>
    match segmentSlots (p.span.stop.offset + 1) false p with
    | none | some [] => vars
    | some slots => ⟨vars.types ++ [slotName p.span], vars.sizes ++ slots.reverse⟩)
    ⟨ps.types.eraseDups, ps.sizes.eraseDups⟩

/-- Pinned Lem allocates the rightmost open segment first. Propose the
sum as the domain and use each slot only while checking its parameter. -/
def hints (w : Frame) (ns : Namespace) (s : Source.Signature) (nums : Numerals w ns)
    (sample : Assignment s.params.sizes.length) (unsigned : Bool) : Source.Hints (resolution w ns s) :=
  let slot := fun p : Surface.Pattern => Core.NumExpr.var <$> s.params.sizes.finIdxOf? (slotName p.span)
  { numeral := nums.lift sample, slot
    domain := fun p => do
      guard unsigned
      let i ← s.params.types.finIdxOf? (slotName p.span)
      let width ← Source.widthWith ns s slot (p.span.stop.offset + 1) p
      return .vector (.param i) width }

/-- First synthesize forwards. If a domain is missing, propagate result
and operand annotations through determined calls. Neither path assumes bounds.
The installer rechecks the original expression against the entire arrow. -/
def infer (w : Frame) (ns : Namespace)
    (rhs : Surface.Expr) (fuel : Nat) (nums : Numerals w ns := .absent) :
    Check {s : Source.Signature // s.params = freeParams rhs ∧ s.scheme.ranges = []} := do
  let ps := freeParams rhs
  -- Synthesis uses only the parameter lists and ranges of this context.
  let env : Source.Signature := ⟨ps, [], .bool⟩
  let h := hints w ns env nums (fun _ => 0) true
  match Source.synthUsing h (Source.identifierIn (resolve w ns env)) fuel [] rhs {} with
  | .ok ⟨a, _⟩ => return ⟨⟨ps, [], a⟩, rfl, rfl⟩
  | .error err =>
    let some a := fromResult? w ns ps fuel rhs | .error err
    return ⟨⟨ps, [], a⟩, rfl, rfl⟩

/-- For an unsigned, fixed-width pattern, try an arbitrary element carrier.
Only the scheme crosses the proposal boundary. The ordinary pattern
linker checks the entire original expression and all projection views. -/
def proposePattern (w : Frame) (ns : Namespace) (rhs : Surface.Expr) : Option Core.Scheme := do
  let (p, body) ← match rhs.val with
    | .lambda [p] e | .cases none [(p, e)] => some (p, e)
    | _ => none
  let fuel := 4 * rhs.span.stop.offset + 1
  let s : Source.Signature := ⟨⟨["a"], []⟩, [], .bool⟩
  let width ← Source.knownWidth ns s fuel p
  let a : s.params.Ty := .vector (.param 0) width
  let c ← (Source.readCapture ns s fuel p a).toOption
  let b ← (Source.synthIn (resolve w ns s) fuel (c.val.scope []) body {}).toOption
  return ⟨1, (Ty.arr a b.1).erase Fin.elim0⟩

end Silmaril.Logic.Lem.Numeric.Adapter
