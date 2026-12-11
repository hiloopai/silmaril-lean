module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Modes
public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Thms
public import Silmaril.Logic.Lem.Reconstruction.Language.RetentionDefs
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Groups.Rigid.Lookup

/-! # Source laws and program realizations for a whole rigid group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid
open Core Elaboration Indreln.Source.Adapter
variable {g : Store} {s : Scope} {ms bs : List Surface.Relation} {rs : List Surface.Rule}
  {sp : Surface.Span} {ts : Surface.Targets} {D : TypeModel} {h : Relations g s ms rs}

namespace Modes
variable (m : Modes h) (p : Position ms)

theorem seen : (Numeric.Class.signatures m.publish.numeric).lookup (s.key p.name) = some (m.profile p) :=
  Proofs.seen m p

theorem marked : s.key p.name ∈ m.publish.rigidModes :=
  List.mem_append_left _ (List.mem_map.mpr ⟨p, Proofs.mem p, rfl⟩)

/-- Apply the actual public symbol to the complete incoming assignment. -/
def observe (B : Valuation D m.publish) (a : Assignment h D) : @Val _ D a.types (m.result a.width p) :=
  Curried.uncurry a.types _ _ (B.qualified _ (Qualified.rigidSlot (m.seen p) (m.site a.width p)) a.types)
    a.dictionaries

/-- Ordinals and direction masks matter even if two modes have the same type. -/
def Matches (v : h.header.Index) {w : World} (b : Linked w s bs rs) (z : Position bs) : Prop :=
  p.1.val = z.1.val ∧ p.2.val = z.2.val ∧ p.name = z.name ∧
    HEq (m.mode v p).val (b.mode z.1 z.2) ∧ HEq (m.result v p) (Item.fn (b := b) z.1 z.2).type

/-- The same indexed operation is still visible in the later store.
Only its own symbol needs to agree, at every admissible width. -/
structure Saved (B : Valuation D m.publish) {v : Store} (C : Valuation D v) : Prop where
  marked : s.key p.name ∈ v.rigidModes
  seen : (Numeric.Class.signatures v.numeric).lookup (s.key p.name) = some (m.profile p)
  agrees : ∀ n, B.qualified _ (Qualified.rigidSlot (m.seen p) (m.site n p)) =
    C.qualified _ (Qualified.rigidSlot seen (m.site n p))

theorem saved (B : Valuation D m.publish) : m.Saved p B B :=
  ⟨m.marked p, m.seen p, fun _ => rfl⟩

/-- Assignment recovered from a charged source reference. The index
includes phantom widths and the lexical pull includes dictionary values. -/
structure Reads {v : Store} {ps ls ws Γ ty} (r : Qualified.RigidRef v ps ws ls Γ ty)
    (δ : TyEnv ps.length) (ρ : @Env _ _ D δ Γ) (a : Assignment h D) : Prop where
  key : r.key = s.key p.name
  profile : r.profile = m.profile p
  params : ps = h.params
  sizes : ws = h.header.sizes a.width
  width : HEq r.width (m.index p a.width)
  result : HEq ty (m.result a.width p)
  types : HEq δ a.types
  dictionaries : HEq (r.args.pull ρ) a.dictionaries

variable (xs : (h.plan (sp := sp) (ts := ts)).Terms g s) (I : Inputs D) (A : Valuation D g)
  (B : Valuation D m.publish) (u : (h.plan (sp := sp) (ts := ts)).Value (D := D))

/-- A single finite presentation for all modes at a point. The law
specifies complete, eventually stable ordered rows for every input. -/
def At (a : Assignment h D) : Prop :=
  ∃ (w : World) (bs : List Surface.Relation) (b : Linked w s bs rs) (e : Specializes h a.width b)
    (M : @Model D w.frag) (C : Carriers b D),
    Presents u a e M ∧ Ordered a e I A M xs ∧ ∀ p, ∃ z : Position bs,
      m.Matches p a.width b z ∧ ∃ y, HEq (m.observe p B a) y ∧ Meaning b C M (types a e) (.fn z.1 z.2) y

def Means : Prop :=
  h.Means u B.plain B.qualified ∧ ∀ a, m.At xs I A B u a

/-- The implementation may specialize the preceding world (including
lexical methods). It must reproduce the open original rules. -/
def Runs (a : Assignment h D) (Y : Indreln.Relations D (h.sig a.width) a.types) : Prop :=
  ∃ (w : World) (hd : w.types = D) (bs : List Surface.Relation) (b : Linked w s bs rs)
    (e : Specializes h a.width b) (prog : Program b),
    let M := w.runtimeAt hd
    Presents u a e M ∧ Ordered a e I A M xs ∧
    Y = Context.back e.layout a.types (b.block.denotes M (types a e)) ∧
    ∀ p, ∃ z : Position bs, m.Matches p a.width b z ∧
      HEq (m.observe p B a) (prog.runtime _ (.extra e.generated (.fn z.1 z.2)) (types a e))

/-- One public table per width and type interpretation, observed
pointwise at every tuple of ordered dictionary values. -/
def Realized : Prop :=
  ∀ v δ, ∃ table, h.header.Public s (Indreln.Source.memberNames ms) B.plain B.qualified δ v table ∧
    ∀ ds, m.Runs xs I A B u ⟨v, δ, ds⟩
      (Indreln.relations (h.predicates v δ (h.header.apply v δ table ds)))

end Modes
end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid
