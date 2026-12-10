module

public import Silmaril.Logic.Lem.Numeric.Adapter.Body
public import Silmaril.Logic.Lem.Numeric.Adapter.Closed

/-! # Numeric specifications and definitions in the selected source scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Elaboration

/-- A fixed signature goes through the common body checker. It remains
polymorphic in any ordinary type variables. -/
def FixedSpec (ns : Namespace) (s : Surface.Scheme) (sig : Signature) : Prop :=
  parameters s.quant = some sig.params ∧ sig.params.Nodup ∧ ClosedType ns sig.params s.body sig.result

inductive Specification (s : Scope) : Surface.DeclNode → Publication → Prop where
  | fixed {x ascii ty sig} : FixedSpec s.visible ty sig →
      Specification s (.spec x ascii ty) {pending := some (x.val, ascii, sig)}

  | family {x ascii ty sig} : Source.SpecifiesIn s.visible ty sig →
      Specification s (.spec x ascii ty) {pendingFamily := some (x.val, ascii, sig)}

def specification (s : Scope) (d : Surface.DeclNode) : Option (Check {p // Specification s d p}) :=
  match d with
  | .spec x ascii ty =>
    match h : parameters ty.quant with
    | some ps =>
      if sized ty.body.val then some <| do
        if ok : ps.Nodup then
          let ⟨a, ha⟩ ← fixedType s.visible ps ty.body
          let sig : Signature := ⟨ps, a⟩
          return ⟨{pending := some (x.val, ascii, sig)}, .fixed ⟨h, ok, ha⟩⟩
        else reject x.span "duplicate type parameter"
      else none
    | none =>
      if ty.quant.any (fun q => !q.classes.isEmpty) then none
      else some <| do
        let ⟨sig, hs⟩ ← Source.signatureIn s.visible (ty.body.span.stop.offset + 1) ty
        return ⟨{pendingFamily := some (x.val, ascii, sig)}, .family hs⟩
  | _ => none

def requested (s : Scope) (x : String) (rhs : Surface.Expr) : Bool :=
  (s.pendingFamilies.lookup x).isSome ||
    ((s.pending.lookup x).isNone && !(freeParams rhs).sizes.isEmpty)

def plan (_ : Surface.Target) (s : Scope) (d : Surface.Decl) : Option (Check Publication) :=
  match d.val with
  | .value (.plain _ b) => do
    let (x, rhs) ← bindingRhs b
    guard (requested s x.val rhs)
    return .ok {families := [x.val]}
  | _ => (specification s d.val).map (·.map Subtype.val)

/-- The lexical obligation and the typed name must agree, even if a later
open changed the meanings of unqualified type names. -/
def agreesWithSpec (s : Scope) (x : String) (sig : Source.Signature) : Prop :=
  s.pendingFamilies.lookup x = (s.familySpecs.lookup x).map (fun _ => sig)

instance (s : Scope) (x : String) (sig : Source.Signature) : Decidable (agreesWithSpec s x sig) :=
  inferInstanceAs (Decidable (_ = _))

/-- A checked binding must publish precisely this key and implement the
source body on *all* admitted assignments. No implementation occurs here. -/
def Defines (T : Core.TypeModel) (w : Frame) (s : Scope) (x : String) (rhs : Surface.Expr)
    (v : Frame) : Prop :=
  s.visible.constructorAt [x] = none ∧ w.lookup (s.key x) = none ∧ w.familyAt (s.key x) = none ∧
  ∃ (b : Body w s.visible rhs (s.familySpecs.lookup x))
    (hd : w.types = Vector.types T) (hv : v.types = Vector.types T),
    agreesWithSpec s x b.sig ∧
    ∃ i : Realization (w.runtimeAt hd) b.sig.scheme b.checked.term (v.runtimeAt hv),
      v.familyAt (s.key x) = some i.family

inductive Declaration (t : Surface.Target) (T : Core.TypeModel) (w : Frame) (s : Scope) :
    Surface.DeclNode → Publication → Frame → Prop where
  | spec {d p} : Specification s d p → Declaration t T w s d p w
  | binding {ts b x rhs v} : selected t ts = true → bindingRhs b = some (x, rhs) →
      Defines T w s x.val rhs v →
      Declaration t T w s (.value (.plain ts b)) {families := [x.val]} v

end Silmaril.Logic.Lem.Numeric.Adapter
