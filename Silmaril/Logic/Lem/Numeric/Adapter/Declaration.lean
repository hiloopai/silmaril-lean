module

public import Silmaril.Logic.Lem.Directives.Linker.Sized.Defs

/-! # Numeric specifications and definitions in the selected source scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Elaboration

inductive Specification (s : Scope) : Surface.DeclNode → Publication → Prop where
  | family {x ascii ty sig} : Source.SpecifiesIn s.visible ty sig →
      Specification s (.spec x ascii ty) {pendingFamily := some (x.val, ascii, sig)}

def specification (s : Scope) (d : Surface.DeclNode) : Option (Check {p // Specification s d p}) :=
  match d with
  | .spec x ascii ty =>
    if (parameters ty.quant).isSome || ty.quant.any (fun q => !q.classes.isEmpty) then none
    else some <| do
      let ⟨sig, hs⟩ ← Source.signatureIn s.visible (ty.body.span.stop.offset + 1) ty
      return ⟨{pendingFamily := some (x.val, ascii, sig)}, .family hs⟩
  | _ => none

def requested (s : Scope) (x : String) (rhs : Surface.Expr) : Bool :=
  (s.pendingFamilies.lookup x).isSome ||
    ((s.pending.lookup x).isNone &&
      (!(freeParams rhs).sizes.isEmpty || (forwardName s.visible rhs.val).any (·.annotation.isNone)))

def plan (_ : Surface.Target) (s : Scope) (d : Surface.Decl) : Option (Check Publication) :=
  match d.val with
  | .value (.plain _ b) => do
    let (x, rhs) ← bindingRhs b
    guard (requested s x.val rhs)
    return .ok {families := [x.val]}
  | .directive (.termRep _ .function path _ (.replacement _)) =>
    (Directives.Linker.Sized.pending? s path).map fun x => .ok {families := [x]}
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
    (letI := Vector.types T
     ∃ old : Pattern.Includes (v.runtimeAt hv) (w.runtimeAt hd),
      ∀ k f, w.familyAt k = some f → v.familyAt k = some (f.map old.hom)) ∧
    ∃ i : Realization (w.runtimeAt hd) b.sig.scheme b.term (v.runtimeAt hv),
      v.familyAt (s.key x) = some i.family

inductive Declaration (t : Surface.Target) (T : Core.TypeModel) (w : Frame) (s : Scope) :
    Surface.DeclNode → Publication → Frame → Prop where
  | spec {d p} : Specification s d p → Declaration t T w s d p w
  | representation {dst path xs e x v} : Directives.Linker.Sized.Definition t dst T w v s path xs e x →
      Declaration t T w s (.directive (.termRep dst .function path xs (.replacement e))) {families := [x]} v
  | binding {ts b x rhs v} : selected t ts = true → bindingRhs b = some (x, rhs) →
      Defines T w s x.val rhs v →
      Declaration t T w s (.value (.plain ts b)) {families := [x.val]} v

end Silmaril.Logic.Lem.Numeric.Adapter
