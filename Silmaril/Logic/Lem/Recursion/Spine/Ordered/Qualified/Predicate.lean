module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Shape

/-! # Membership of a head in its tail or a list in a computed collection -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified
open Core
open Elaboration (Scope components)
open Classes.Adapter (actualName)

inductive Probe where
  | head | list
  deriving DecidableEq

def Probe.operand {n} (a : Ty n) : Probe → Ty n
  | .head => a
  | .list => .list a

def Probe.type {n} (a : Ty n) : Probe → Ty n
  | .head => .arr (.list a) .bool
  | .list => .arr (.list a) (.arr (.list a) .bool)

/-- Both operands come from the original expression. In a cons arm
the tail can shadow the outer formal. A whole application uses two
free global names and contains no reference to the recursive slot. -/
inductive Tests (s : Scope) (b : Source.Binding) : Probe → Elaboration.Key → Prop where
  | head {fn p scrut rows hd tl x y lhs op rhs wrapper e path u v k} (row : Row) :
      b.head = .function fn [p] → b.body.val = .cases (some scrut) rows →
      row ∈ rows → rowPattern row.1.val = .cons hd tl → param hd = some x → param tl = some y →
      row.2.val = .binop lhs op rhs → Classes.Adapter.Spine lhs.val wrapper [e] →
      Classes.Adapter.Spine e.val path [u, v] → actualName u = some x → actualName v = some y →
      path.root.val ∉ fn.val :: x :: y :: (binder p).toList →
      s.visible.Resolves (components path) k → Tests s b .head k
  | list {fn l r path u v image arg k h} :
      b.head = .function fn [l, r] → Binders s fn.val [l, r] →
      Classes.Adapter.Spine b.body.val path [u, v] → Classes.Adapter.Spine v.val image [arg] →
      actualName u = param l → actualName arg = param r →
      path.root.val ∉ fn.val :: [l, r].filterMap param → image.root.val ∉ fn.val :: [l, r].filterMap param →
      s.visible.Resolves (components path) k → s.visible.Resolves (components image) h →
      k ≠ s.key fn.val → h ≠ s.key fn.val → Tests s b .list k

def probe? (s : Scope) (b : Source.Binding) : Option {p : Probe × Elaboration.Key // Tests s b p.1 p.2} := do
  match fn : b.head with
  | .function f [p] =>
    guard (param p).isSome
    match tree : b.body.val with
    | .cases (some _) rows => rows.attach.findSome? fun ⟨row, hm⟩ => do
      match hc : rowPattern row.1.val, test : row.2.val with
      | .cons hd tl, .binop lhs _ _ =>
        let ⟨x, hx⟩ ← (param hd).attach
        let ⟨y, hy⟩ ← (param tl).attach
        let ⟨(_, [e]), hw⟩ ← Classes.Adapter.spine lhs.val | none
        let ⟨(path, [u, v]), hs⟩ ← Classes.Adapter.spine e.val | none
        guard (Classes.Adapter.overloaded s.visible (components path))
        let ⟨k, hk⟩ ← (s.visible.resolve path.root.span (components path)).toOption
        if ok : actualName u = some x ∧ actualName v = some y ∧
            path.root.val ∉ f.val :: x :: y :: (binder p).toList then
          return ⟨(.head, k), .head row fn tree hm hc hx hy test hw hs ok.1 ok.2.1 ok.2.2 hk⟩
        else none
      | _, _ => none
    | _ => none
  | .function f [l, r] =>
    let ⟨(path, [u, v]), hs⟩ ← Classes.Adapter.spine b.body.val | none
    let ⟨(image, [arg]), hi⟩ ← Classes.Adapter.spine v.val | none
    guard (Classes.Adapter.overloaded s.visible (components path))
    let ⟨k, hk⟩ ← (s.visible.resolve path.root.span (components path)).toOption
    let ⟨h, hh⟩ ← (s.visible.resolve image.root.span (components image)).toOption
    let locals := f.val :: [l, r].filterMap param
    if lex : Binders s f.val [l, r] ∧ path.root.val ∉ locals ∧ image.root.val ∉ locals then
      if ok : actualName u = param l ∧ actualName arg = param r ∧ k ≠ s.key f.val ∧ h ≠ s.key f.val then
        return ⟨(.list, k), .list fn lex.1 hs hi ok.1 ok.2.1 lex.2.1 lex.2.2 hk hh ok.2.2.1 ok.2.2.2⟩
      else none
    else none
  | _ => none

def predicate (c : Classes.Class) : Classes.Qualified :=
  ⟨⟨1, .arr (.param 0) (.arr (.list (.param 0)) .bool)⟩, [⟨c, 0⟩]⟩

/-- An installed list instance can require a different class on its
element. Read the leaf of the selected tree in the preceding frame. -/
def Residual (v : Elaboration.Frame) (info : Classes.Adapter.Inventory) (s : Scope) (b : Source.Binding)
    {n} (t : Ty n) (req : Classes.Requirement n) : Prop :=
  ∃ (p : Probe) (k : Elaboration.Key) (c : Classes.Class) (u : Classes.Adapter.ClaimUse v info k (predicate c).lower)
    (e : Classes.Evidence v.frag ⟨c, p.operand (.param req.param)⟩),
    Tests s b p k ∧ t = p.type (.param req.param) ∧ u.sig = predicate c ∧
      Classes.Selected u.table e ∧ e.requirements = [req]

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified
