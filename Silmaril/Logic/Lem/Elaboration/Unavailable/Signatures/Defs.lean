module

public import Silmaril.Logic.Lem.Elaboration.Unavailable.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Defs

/-! # Opting a lexical signature block into type-only publication -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures

/-- None of these siblings implements a function or supplies a printer.
A datatype must not introduce the requested constructor or selector. -/
def allowed (x : String) (d : Surface.Decl) : Bool :=
  match d.val with
  | .modules .. | .spec _ none _ => true
  | .types ds => !(Datatype.Adapter.constructorNames ds).contains x && !(Namespace.fieldNames ds).contains x
  | _ => false

def names (ds : List Surface.Decl) : List String :=
  ds.filterMap fun d => match d.val with | .spec n .. => some n.val | _ => none

def moduleAction (node : Surface.DeclNode) : Bool := node matches .modules ..

def free (ns : Namespace) (x : String) : Bool :=
  (ns.values.lookup x).isNone && (ns.modules.lookup x).isNone && (ns.fieldAt [x]).isNone

/-- Require a unique, fresh spelling and a body-free block at the requested path. -/
def eligible (path : Key) (s : Scope) (x : String) : Bool :=
  s.path == path && free s.visible x && free s.exports x &&
    s.block.all (allowed x) && (names s.block).count x == 1 &&
    !(s.remaining.tail.any fun d => moduleAction d.val)

def rules (t : Surface.Target) (path : Key) : Rules where
  target := t
  declaration w s d p v := Effect t s d.val p ∧ v = w ∧
    ∃ x sig, p = specPub x none sig ∧ eligible path s x ∧
      w.lookup (s.key x) = none ∧ w.familyAt (s.key x) = none

/-- Combine as a fallback after the supplied adapter. Check the cursor and
both runtime tables again at installation. No primitive is introduced. -/
def adapter (t : Surface.Target) (path : Key) (D : Core.TypeModel) : Adapter (rules t path) D := fun _ i => {
  plan _ s d := do
    let .spec x none _ := d.val | none
    guard (eligible path s x.val)
    return (← propose t s false d.val).map Subtype.val
  install w hr _ s d p _ := do
    let some (x, none, sig) := p.unavailable | none
    if ok : p = specPub x none sig ∧ eligible path s x ∧
        (w.lookup (s.key x)).isNone ∧ (w.familyAt (s.key x)).isNone then
      have need : required p d.val := by rw [ok.1]; rfl
      return (validate t s d p).map fun checked =>
        ⟨w, .id w, _, hr, i.rules.2.2.1 _ _ _ _ _ ⟨checked.down need, rfl, x, sig, ok.1, ok.2.1,
          Option.isNone_iff_eq_none.mp ok.2.2.1, Option.isNone_iff_eq_none.mp ok.2.2.2⟩⟩
    else none }

/-- Characterize the entire source block, including inactive siblings. -/
inductive Member (x : String) : Surface.DeclNode → Prop where
  | modules {op ps} : Member x (.modules op ps)
  | spec {n ty} : Member x (.spec n none ty)
  | types {ds} : x ∉ Datatype.Adapter.constructorNames ds → x ∉ Namespace.fieldNames ds →
      Member x (.types ds)

structure Origin (path : Key) (s : Scope) (x : String) : Prop where
  owner : s.path = path
  visible : s.visible.values.lookup x = none ∧ s.visible.modules.lookup x = none ∧ s.visible.fieldAt [x] = none
  exports : s.exports.values.lookup x = none ∧ s.exports.modules.lookup x = none ∧ s.exports.fieldAt [x] = none
  block : ∀ d ∈ s.block, Member x d.val
  unique : (names s.block).count x = 1
  noLaterImport : ∀ d ∈ s.remaining.tail, ∀ op ps, d.val ≠ .modules op ps

/-- Test an actual job. The opt-in is never a hypothesis about the
behavior of other adapters combined with this rule. -/
def issued (path : Key) (x : String) (sig : Signature) : Job → Bool
  | .install s _ p => decide (p = specPub x none sig) && eligible path s x
  | _ => false

/-- A fresh, well-typed source signature with no runtime interpretation. -/
def Absent {t reg w inputs} (b : Build t reg w inputs) (path : Key) (x : String) (sig : Signature) : Prop :=
  (path ++ [x], sig) ∈ b.exports.unavailable ∧
  (∀ prior, Extension prior b.world → prior.lookup (path ++ [x]) = none ∧ prior.familyAt (path ++ [x]) = none) ∧
  ∃ s f, f ∈ inputs ∧ s.sourceFile = some f ∧ ∃ owner, moduleName f = some owner ∧
    BlockIn [owner] f.decls path s.block ∧ Origin path s x ∧
    ∃ pre l n ty rest, s.block = pre ++ ⟨l, .spec n none ty⟩ :: rest ∧
      s.remaining = ⟨l, .spec n none ty⟩ :: rest ∧ n.val = x ∧ SpecifiesIn s.visible ty sig

end Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures
