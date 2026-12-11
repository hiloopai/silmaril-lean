module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Realization
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Groups.Rigid.Realization

/-! # Program soundness and rigid uses after import -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid
open Core Elaboration
variable {g : Store} {s : Scope} {ms : List Surface.Relation} {rs : List Surface.Rule}
  {sp : Surface.Span} {ts : Surface.Targets} {D : TypeModel} {h : Relations g s ms rs} {m : Modes h}
  {xs : (h.plan (sp := sp) (ts := ts)).Terms g s} {I : Inputs D} {A : Valuation D g}
  {B : Valuation D m.publish} {u : (h.plan (sp := sp) (ts := ts)).Value (D := D)}

namespace Operation
variable {v : Store} {ps ls : List String} {ws : List (String × Nat)} {Γ : Ctx ps.length ls.length}
  {ty : Ty ps.length} {r : Qualified.RigidRef v ps ws ls Γ ty} {δ : TyEnv ps.length} {ρ : @Env _ _ D δ Γ}
  {store : Store} {f : Operation h store} {a b : Assignment h D}

theorem Reads.unique (x : f.Reads r δ ρ a) (y : f.Reads r δ ρ b) : a = b := by
  cases a; cases b; cases f.index.injective (eq_of_heq (x.width.symm.trans y.width))
  cases eq_of_heq (x.types.symm.trans y.types)
  cases eq_of_heq (x.dictionaries.symm.trans y.dictionaries); rfl

theorem read {B : Valuation D store} (C : Valuation D v) (saved : f.Saved B C)
    (r : Qualified.RigidRef v ps ws ls Γ ty) (key : r.key = f.key)
    (δ : TyEnv ps.length) (ρ : @Env _ _ D δ Γ) :
    ∃! a, f.Reads r δ ρ a ∧ HEq (r.value C.qualified δ ρ) (f.observe B a) := by
  obtain ⟨a, got, eq⟩ := Proofs.observe C saved r key δ ρ
  exact ⟨a, ⟨got, eq⟩, fun _ z => z.1.unique got⟩

end Operation

namespace Modes

/-- The finite programs imply the independent least-predicate and
ordered search laws for every admitted assignment. -/
theorem sound (ok : m.Realized xs I A B u) : m.Means xs I A B u := Proofs.sound ok

variable {v : Store} {ps ls : List String} {ws : List (String × Nat)} {Γ : Ctx ps.length ls.length}
  {ty : Ty ps.length} {r : Qualified.RigidRef v ps ws ls Γ ty} {δ : TyEnv ps.length} {ρ : @Env _ _ D δ Γ}
  {p : Position ms} {a b : Assignment h D}

theorem Reads.unique (x : m.Reads p r δ ρ a) (y : m.Reads p r δ ρ b) : a = b :=
  Operation.Reads.unique x y

/-- Any charged reading of the retained key observes its own source
law, including its actual lexical dictionaries. -/
theorem Means.read (law : m.Means xs I A B u) (p : Position ms) (C : Valuation D v) (saved : m.Saved p B C)
    (r : Qualified.RigidRef v ps ws ls Γ ty) (key : r.key = s.key p.name)
    (δ : TyEnv ps.length) (ρ : @Env _ _ D δ Γ) :
    ∃! a, m.Reads p r δ ρ a ∧ HEq (r.value C.qualified δ ρ) (m.observe p B a) ∧ m.At xs I A B u a := by
  obtain ⟨a, ⟨read, eq⟩, _⟩ := Operation.read C saved r key δ ρ
  exact ⟨a, ⟨read, eq, law.2 a⟩, fun _ z => z.1.unique read⟩

/-- The ordinary qualified family route would permit arbitrary
substitution. It is unavailable for every marked canonical key. -/
theorem no_specialization {k q seen ν valid n} (marked : k ∈ v.rigidModes)
    (σ : Fin q.plain.params.types.length → Ty n) :
    ¬ (Qualified.Head.family (g := v) k q seen ν valid σ).Clear := by
  simp [Qualified.Head.Clear, marked]

end Modes

namespace Checkers
variable {c : Checkers h} {N : Valuation D c.publish}

theorem sound (ok : c.Realized xs I A N u) : c.Means xs I A N u := Proofs.checkerSound ok

/-- Existence of a successful check is equivalent to the original
published predicate at these dictionaries. The preceding constructors
fix the interpretation of success and failure. -/
theorem Means.complete (law : c.Means xs I A N u) (a : Assignment h D) :
    ∃ (R : Indreln.Source.Adapter.Results D) (table : _), c.maybe.Agrees A R ∧
      h.header.Public s (Indreln.Source.memberNames ms) N.plain N.qualified a.types a.width table ∧
      c.Complete N a R
        (Indreln.relations (h.predicates a.width a.types (h.header.apply a.width a.types table a.dictionaries))) :=
  Proofs.complete law a

/-- The checker at this exact assignment satisfies the node and
validity laws in the same presentation as the fixed constructors. -/
theorem Means.read {v ps ws ls Γ ty} (law : c.Means xs I A N u) (i : Fin ms.length)
    (C : Valuation D v) (saved : c.Saved i N C)
    (r : Qualified.RigidRef v ps ws ls Γ ty) (key : r.key = s.key (checkerName ms i))
    (δ : TyEnv ps.length) (ρ : @Env _ _ D δ Γ) :
    ∃! a, c.Reads i r δ ρ a ∧ HEq (r.value C.qualified δ ρ) (c.observe i N a) ∧ c.At xs I A N u a := by
  obtain ⟨a, ⟨read, eq⟩, _⟩ := Operation.read C saved r key δ ρ
  exact ⟨a, ⟨read, eq, law.2 a⟩, fun _ z => Operation.Reads.unique z.1 read⟩

end Checkers
end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid
