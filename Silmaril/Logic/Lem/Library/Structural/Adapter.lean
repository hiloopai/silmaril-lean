module

public import Silmaril.Logic.Lem.Library.Structural.Printers
public import Silmaril.Logic.Lem.Library.Adapter.Source

/-! # Retain selected library representations as checked foreign sites -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural
open Core Elaboration

def Allocated (D : TypeModel) : Option Variant → Prop
  | none => True
  | some v => ∃ old, (v.schema old).group.Realizes D

def allocated? (p : Datatype.Adapter.Prepared) (v : Option Variant) : Option (PLift (Allocated p.types v)) :=
  match v with
  | none => some ⟨trivial⟩
  | some v => (findGroup p v.schema).map fun g => ⟨⟨g.val, g.property⟩⟩

def Site.Typed (w : Frame) : Site → Prop
  | .term k p => (w.lookup k).map Sigma.fst = some p.scheme
  | .comparison r => r.typed w
  | _ => True

instance (w : Frame) (site : Site) : Decidable (site.Typed w) := by
  letI := Library.Adapter.sameScheme
  cases site <;> unfold Site.Typed <;> infer_instance

def siteKind : Surface.DeclNode → Bool
  | .backendModules .openImport .. | .directive (.typeRep ..) | .directive (.termRep ..) => true
  | _ => false

/-- No value, alias, expansion or semantic equation is installed. -/
def rules (t : Surface.Target) : Rules where
  target := t
  declaration w s d pub v := siteKind d.val ∧ ∃ x, identify t s d.val = some x ∧
    Allocated w.types x.variant ∧ x.Typed w ∧ pub = x.publication ∧ v = w

def adapter (t : Surface.Target) (p : Datatype.Adapter.Prepared) : Adapter (rules t) p.types :=
  fun _ inc => {
    plan target s d := (identify target s d.val).map fun x => .ok x.publication
    install w hr hd s d pub _ :=
      match e : identify t s d.val with
      | none => none
      | some x => some do
        let some ⟨ok⟩ := allocated? p x.variant | reject d.span "wrong nominal library datatype"
        if h : siteKind d.val ∧ x.Typed w.frame ∧ pub = x.publication then
          have found : Allocated w.types x.variant := hd.symm ▸ ok
          return ⟨w, .id _, _, hr, inc.rules.2.2.1 _ _ _ _ _ ⟨h.1, x, e, found, h.2.1, h.2.2, rfl⟩⟩
        else reject d.span "missing or mistyped library printer subject" }

/-- The ordinary linker can identify all term sites of this policy by
nonempty metadata. No interpreted-template theorem should consume them. -/
theorem retains {t w s d pub v} (h : (rules t).declaration w s d pub v) :
    v = w ∧ pub.metadata ≠ [] ∧ pub.values = [] := by
  obtain ⟨_, x, _, _, _, rfl, rfl⟩ := h
  exact ⟨rfl, List.cons_ne_nil _ _, rfl⟩

end Silmaril.Logic.Lem.Library.Structural
