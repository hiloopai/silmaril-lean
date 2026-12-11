module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed.Defs
import Silmaril.Logic.Lem.Surface.Parser.Certificate.Equality

/-! # Recovering the scope of a checked query operand -/

public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed
open Core Elaboration Reconstruction.Expression

variable {jobs : List Job} {file : String} {ps : List String} {w : World} {ns : Namespace}

/-- Require the complete original node (including nested locations) and
signature. Multiple matching headers are ambiguous. -/
def header? (jobs : List Job) (file : String) (ns : Namespace) (ps : List String)
    (e : Surface.ExprNode) (a : Ty ps.length) :
    Option {h : Header jobs file ns ps // h.rhs.val = e ∧ h.result = a} :=
  let find : {j // j ∈ jobs} → Option {h : Header jobs file ns ps // h.rhs.val = e ∧ h.result = a}
    | ⟨.definition k scope (some sig) rhs, mem⟩ => do
      if eq : rhs.span.start.file = file ∧ sig = ⟨ps, a⟩ ∧ rhs.val = e then
        let ⟨key, hk⟩ ← (scope.schemeKey k ⟨ps.length, a⟩).attach
        if same : ns.schemeKey k ⟨ps.length, a⟩ = some key then
          return ⟨⟨k, scope, rhs, a, key, eq.2.1 ▸ mem, eq.1, hk, same⟩, eq.2.2, rfl⟩
        else none
      else none
    | _ => none
  match jobs.attach.filterMap find with
  | [h] => some h
  | _ => none

/-- The intrinsic telescope suggests only the carrier of the next
slot. A nontrivial grouping still needs its own source derivation. -/
private def next? (q : Site ps) (s : Scope ps) (x : String) : Option (Ty ps.length) := do
  let tail := x :: s.names
  let i := q.locals.length - tail.length
  guard (q.locals.drop i == tail)
  if h : i < q.locals.length then some (q.ctx ⟨i, h⟩) else none

private def inputs? (w : World) (ns : Namespace) (fuel : Nat) (q : Site ps) (s : Scope ps) :
    (bs : List (Surface.Binder Surface.Expr)) → Option {t // Inputs w ns ps s bs t}
  | [] => some ⟨s, .nil⟩
  | b :: bs =>
    let bound (isList : Bool) (p : Surface.Pattern) (e : Surface.Expr) :
        Option {v // Inputs w ns ps s (Shape.restriction isList p e :: bs) v} := do
      let read := fun (u : Scope ps) => Shape.readNode w ns ps u.names u.ctx u.keys fuel
      let ⟨t, ht⟩ ← Shape.readDomains w ns ps fuel read [Shape.restriction isList p e] s
      if full : t.names = (Shape.patternNames p).reverse ++ s.names then
        let ⟨v, hv⟩ ← inputs? w ns fuel q t bs
        return ⟨v, .bound ht full hv⟩
      else none
    match b with
    | .name x => do
      let a ← next? q s x.val
      let ⟨v, hv⟩ ← inputs? w ns fuel q (freshSlot s x.val a) bs
      return ⟨v, .name hv⟩
    | .list p e => bound true p e
    | .set p e => bound false p e

private def annotation? (ns : Namespace) (ps : List String) (fuel : Nat) (a : Ty ps.length) :
    (ann : Option Surface.Ty) → Option (PLift (∀ t ∈ ann, Shape.TypeOf ns ps t.val a))
  | none => some ⟨by simp⟩
  | some t => do
    let ⟨k, hk⟩ ← Shape.typeKeys ns ps fuel t
    if same : k = a then return ⟨by simpa using (same ▸ hk : Shape.TypeOf ns ps t.val a)⟩
    else none

variable (w : World) (h : Header jobs file ns ps) (q : Site ps)

private def seek (fuel : Nat) : Nat → (s : Scope ps) → (key : Option (Ty ps.length)) →
    (active : Bool) → (e : Surface.ExprNode) → Path w h s key active e → Option (Focus w h q)
  | 0, _, _, _, _, _ => none
  | k+1, s, key, active, e, path => do
    let go := seek fuel k
    if hit : active = true ∧ key = none ∧ s.names = q.locals ∧ e = q.node ∧ List.ofFn s.ctx = List.ofFn q.ctx then
      have ⟨reached, consumed, names, node, carriers⟩ := hit
      return ⟨s, by simpa only [reached, consumed, node] using path, names, carriers⟩
    let plain := fun _ : Unit => (operands e).attach.findSome? fun u =>
      go s none active u.val (.operand path u.property)
    match hk : key, ha : active, he : e with
    | some (.arr a b), false, .lambda (p :: qs) body => do
      if valid : TupleShape.Valid a then
        let ⟨(x, t), hx⟩ ← (domainIn ns fuel ps p (some (TupleShape.lower a))).toOption
        let ⟨ann⟩ ← annotation? ns ps fuel a ((simple p).bind Prod.snd)
        if same : t = TupleShape.lower a then
          go (s.push x a valid) (some b) false (curry qs body).val
            (.formal valid (by rwa [hk, ha, he] at path) (same ▸ hx) ann)
        else none
      else none
    | _, _, .letIn b body => plain () <|> do
      let ⟨(x, init), eq⟩ ← (bindingRhs b).attach
      let a ← next? q s x.val
      let ⟨item, ok⟩ ← Shape.readNode w ns ps s.names s.ctx s.keys fuel init.val a
      go (s.push x.val item.val item.property.1) none _ body.val (.value item.property.1 (he ▸ path) eq ok)
    | _, _, .quant _ bs body => do
      let ⟨t, ok⟩ ← inputs? w ns fuel q s bs
      go t none true body.val (.quant (he ▸ path) ok)
    | _, _, .comprehension isList x bs g => do
      let ⟨t, ok⟩ ← inputs? w ns fuel q s (Shape.domains ns s.names isList x bs)
      [x.val, g.val].attach.findSome? fun u => go t none true u.val (.image (he ▸ path) ok u.property)
    | _, _, _ => plain ()

def focus? (fuel := 256) : Option (Focus w h q) :=
  seek w h q fuel fuel _ _ _ _ .root

end Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed
