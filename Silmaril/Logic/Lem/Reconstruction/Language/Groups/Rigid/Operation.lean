module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Checkers
public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Thms
public import Silmaril.Logic.Lem.Reconstruction.Language.RetentionDefs
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Groups.Rigid.Lookup

/-! # Public rigid operations and their lexical assignments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid
open Core Elaboration Indreln.Source.Adapter
variable {g : Store} {s : Scope} {ms bs : List Surface.Relation} {rs : List Surface.Rule}
  {sp : Surface.Span} {ts : Surface.Targets} {D : TypeModel} {h : Relations g s ms rs}

/-- One callable generated symbol. Modes and checkers must recover the
same full assignment from a charged use, even across files. -/
structure Operation (h : Relations g s ms rs) (store : Store) where
  key : Key
  profile : Numeric.Class.Qualified
  index : h.header.Index ≃ Qualified.Width profile
  result : h.header.Index → Ty h.params.length
  site : ∀ n, Qualified.rigidSite profile (index n) = ⟨h.params, h.header.sizes n, h.header.dicts n, result n⟩
  marked : key ∈ store.rigidModes
  seen : (Numeric.Class.signatures store.numeric).lookup key = some profile

namespace Operation
variable {store : Store} (f : Operation h store)

/-- Apply the actual public symbol to the complete incoming assignment. -/
def observe (B : Valuation D store) (a : Assignment h D) : @Val _ D a.types (f.result a.width) :=
  Curried.uncurry a.types _ _ (B.qualified _ (Qualified.rigidSlot f.seen (f.site a.width)) a.types)
    a.dictionaries

/-- The same indexed operation is still visible in the later store.
Only its own symbol needs to agree, at every admissible width. -/
structure Saved (B : Valuation D store) {v : Store} (C : Valuation D v) : Prop where
  marked : f.key ∈ v.rigidModes
  seen : (Numeric.Class.signatures v.numeric).lookup f.key = some f.profile
  agrees : ∀ n, B.qualified _ (Qualified.rigidSlot f.seen (f.site n)) =
    C.qualified _ (Qualified.rigidSlot seen (f.site n))

theorem saved (B : Valuation D store) : f.Saved B B :=
  ⟨f.marked, f.seen, fun _ => rfl⟩

/-- Assignment recovered from a charged source reference. The index
includes phantom widths and the lexical pull includes dictionary values. -/
structure Reads {v : Store} {ps ls ws Γ ty} (r : Qualified.RigidRef v ps ws ls Γ ty)
    (δ : TyEnv ps.length) (ρ : @Env _ _ D δ Γ) (a : Assignment h D) : Prop where
  key : r.key = f.key
  profile : r.profile = f.profile
  params : ps = h.params
  sizes : ws = h.header.sizes a.width
  width : HEq r.width (f.index a.width)
  result : HEq ty (f.result a.width)
  types : HEq δ a.types
  dictionaries : HEq (r.args.pull ρ) a.dictionaries

end Operation

namespace Modes
variable (m : Modes h) (p : Position ms)

theorem seen : (Numeric.Class.signatures m.publish.numeric).lookup (s.key p.name) = some (m.profile p) :=
  Proofs.seen m p

theorem marked : s.key p.name ∈ m.publish.rigidModes :=
  List.mem_append_left _ (List.mem_map.mpr ⟨p, Proofs.mem p, rfl⟩)

def operation : Operation h m.publish :=
  ⟨s.key p.name, m.profile p, m.index p, (m.result · p), (m.site · p), m.marked p, m.seen p⟩

abbrev observe (B : Valuation D m.publish) (a : Assignment h D) := (m.operation p).observe B a
abbrev Saved (B : Valuation D m.publish) {v : Store} (C : Valuation D v) := (m.operation p).Saved B C
abbrev Reads {v : Store} {ps ls ws Γ ty} (r : Qualified.RigidRef v ps ws ls Γ ty)
    (δ : TyEnv ps.length) (ρ : @Env _ _ D δ Γ) (a : Assignment h D) := (m.operation p).Reads r δ ρ a

theorem saved (B : Valuation D m.publish) : m.Saved p B B := (m.operation p).saved B

end Modes

namespace Checkers
variable (m : Checkers h) (p : Fin ms.length)

theorem seen : (Numeric.Class.signatures m.publish.numeric).lookup (s.key (checkerName ms p)) = some (m.profile p) :=
  Proofs.checkerSeen m p

theorem marked : s.key (checkerName ms p) ∈ m.publish.rigidModes :=
  List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_finRange _, rfl⟩)

/-- Weakening the published monotype recovers exactly the constructor
scheme at any permitted width, independently of realization. -/
theorem ctor_at (v : h.header.Index) (k : Fin rs.length) :
    (m.ctor k).subst Fin.elim0 = ctorType s ms ((h.shape v m.children).ctor k) :=
  Proofs.ctorAt m v k

theorem ctorSeen (k : Fin rs.length) : m.publish.known (s.key (ctorName rs k)) ⟨0, m.ctor k⟩ := Proofs.ctorSeen m k

def make (k : Fin rs.length) (B : Valuation D m.publish) : @Val _ D Fin.elim0 (m.ctor k) :=
  B.plain _ ⟨s.key (ctorName rs k), m.ctorSeen k⟩ Fin.elim0

/-- A closed constructor reference in a retaining client cannot depend
on the client's assignment. No dictionary is invented for this symbol. -/
theorem ctor_read {v : Store} (m : Checkers h) (k : Fin rs.length) (B : Valuation D m.publish)
    (C : Valuation D v) (keep : B.Retains C) (seen : v.known (s.key (ctorName rs k)) ⟨0, m.ctor k⟩)
    {n} (δ : TyEnv n) (args : Fin 0 → Ty n) :
    HEq ((⟨_, ⟨_, seen⟩, args⟩ : Ref v.frag n).eval C.plain δ) (m.make k B) := by
  refine (cast_heq _ _).trans ?_
  rw [← keep.plain _ _ (m.ctorSeen k) seen]
  exact congr_arg_heq _ (funext fun i => i.elim0)

abbrev result (_ : Checkers h) (v : h.header.Index) (p : Fin ms.length) := (checkerSite h v p).result

def operation : Operation h m.publish :=
  ⟨s.key (checkerName ms p), m.profile p, m.index p, (m.result · p), (m.site · p), m.marked p, m.seen p⟩

abbrev observe (B : Valuation D m.publish) (a : Assignment h D) := (m.operation p).observe B a
abbrev Saved (B : Valuation D m.publish) {v : Store} (C : Valuation D v) := (m.operation p).Saved B C
abbrev Reads {v : Store} {ps ls ws Γ ty} (r : Qualified.RigidRef v ps ws ls Γ ty)
    (δ : TyEnv ps.length) (ρ : @Env _ _ D δ Γ) (a : Assignment h D) := (m.operation p).Reads r δ ρ a

theorem saved (B : Valuation D m.publish) : m.Saved p B B := (m.operation p).saved B

end Checkers
end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid
