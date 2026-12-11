module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Logical.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Reference
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Witness

/-! # Installing the requested auxiliaries of a polymorphic relation group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic
open Core Generation
open Elaboration (World Scope Rules Check reject Publication)

variable {w : World} {s : Scope} {rs : List Surface.Relation} {rules : List Surface.Rule}
  (b : Linked (environment s) w s rs rules) (level : Fin rs.length → Nat)

/-- Every original request selects a list without a witness. Its
covered or scheduled search must finish at the supplied member height. -/
def Lists : Prop :=
  ∀ i j, (b.mode i j).choice = .list ∧ (b.mode i j).witness = false ∧ Totality.Static b level i j

instance : Decidable (Lists b level) := by unfold Lists Functions; infer_instance

/-- The bounds are independent of type assignments and guard values. -/
def program (ok : Lists b level) (C : Carriers b w.types) (strategy : Strategy b)
    (eqs : ∀ T δ, EqualArgs T b.sig δ) : Program b where
  strategy := strategy
  eqs := eqs
  carriers _ := C
  level := level
  ready i j := ⟨by simp [AllowedMode, (ok i j).2.1], .inr (.inl (ok i j).1)⟩
  total _ i j bad := by
    rcases bad with h | h
    · rw [(ok i j).1] at h; cases h
    · exact (h (ok i j).2.2).elim

/-- Full quantification supplies argument equality without assuming
that arbitrary type parameters have executable equality. This check
never runs the predicate, guards, equality test or mode. -/
def compile (Q : Full w.types) (carriers : Realizer w.types) (span : Surface.Span) :
    Check (Program b) := do
  if !(witnessNames rs).isEmpty && !decide (Fixed (shape b.block)) then
    reject span "parameter-dependent witness fields"
  let some C := carriers b | reject span "unrealized polymorphic auxiliary carriers"
  if no : NoModes rs then return .checkers b Q C no
  else
    unless (witnessNames rs).isEmpty do reject span "polymorphic search with nominal witnesses"
    let level := (heights b rs.length).get
    if ok : Lists b level then
      let eqs := Q.eqArgs b.sig
      let some strategy := chooseStrategy b eqs level
        | reject span "no ground predicate strategy"
      return program b level ok C strategy eqs
    else reject span "expected statically bounded polymorphic list modes"

variable {t : Surface.Target} {r : Rules} {D : TypeModel}

def requested : Surface.DeclNode → Bool
  | .relations _ rs _ => generates rs && rs.any fun m =>
      (Elaboration.parameters m.scheme.quant).any (!·.isEmpty)
  | _ => false

def install (inc : (policy t).Included r) (on : w.rules = some r)
    (Q : Full w.types) (carriers : Realizer w.types) (s : Scope) (d : Surface.Decl)
    (pub : Publication) (go : Reader w s.visible) : Check (Elaboration.Installation w s d pub) := do
  let ⟨g⟩ ← (checkBatch t w s d pub (some go) (generatedSchemes := true)).map ULift.up
  let p ← compile g.group.linked Q carriers d.span
  return installation inc on g.group g.advertised g.published p

/-- Compose before the ordinary relation adapter. Only generated
ordinary type schemes are claimed. Both share the same justification. -/
def adapter (t : Surface.Target) (Q : Full D) (carriers : Realizer D) :
    Elaboration.Adapter (policy t) D :=
  fun _ i => {
    plan t s d := if requested d.val then plan t s d else none
    install w hr hd s d pub go :=
      if requested d.val then some (install (w := w) i.rules hr
        ⟨Q.specialize w.types, Q.specialize_eq _⟩ (hd.symm ▸ carriers) s d pub go) else none
    expression w _ _ := reference w }

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic
