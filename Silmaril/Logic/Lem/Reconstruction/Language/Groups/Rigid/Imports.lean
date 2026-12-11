module

public import Silmaril.Logic.Lem.Reconstruction.Language.Meaning
public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Soundness
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Groups.Rigid.Imports

/-! # Preservation of rigid generated operations across declarations and files -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid
open Core Elaboration
variable {g u g₀ : Store} {s : Scope} {ms : List Surface.Relation} {rs : List Surface.Rule}
  {t : Surface.Target} {h : Relations g₀ s ms rs}

namespace Operation
variable {store : Store} {f : Operation h store}

/-- No fixed declaration rule can remove the guard or rebind this
canonical family. This holds even without a model of the continuation. -/
theorem retained {js} (xs : Checks t store js u) (f : Operation h store) :
    f.key ∈ u.rigidModes ∧ (Numeric.Class.signatures u.numeric).lookup f.key = some f.profile :=
  Proofs.checks xs ⟨f.marked, f.seen⟩

variable {D : TypeModel} {I : Basis D} {B : Valuation D store} {A : Valuation D g}
  {C : Valuation D u} {ls : Statements}

/-- Start with `f.saved B` and follow the modeled suffix of the
declaring file up to any later use. -/
theorem Saved.trace {js} {xs : Language.Trace t g js u} (old : f.Saved B A) (ok : xs.Models I A C ls) :
    f.Saved B C := Proofs.trace old ok

/-- Cross whole files before applying `Means.read` at a particular
lexically resolved spelling. Assertions need not be true. -/
theorem Saved.chain {a reg out fs} {xs : ChainTree a reg g fs out u} (old : f.Saved B A) (ok : xs.Models I A C ls) :
    f.Saved B C := Proofs.chain old ok

end Operation

namespace Modes
variable {m : Modes h} {p : Position ms}

theorem retained {js} (xs : Checks t m.publish js u) (p : Position ms) :
    s.key p.name ∈ u.rigidModes ∧ (Numeric.Class.signatures u.numeric).lookup (s.key p.name) = some (m.profile p) :=
  Operation.retained xs (m.operation p)

variable {D : TypeModel} {I : Basis D} {B : Valuation D m.publish} {A : Valuation D g}
  {C : Valuation D u} {ls : Statements}

theorem Saved.trace {js} {xs : Language.Trace t g js u} (old : m.Saved p B A) (ok : xs.Models I A C ls) :
    m.Saved p B C := Operation.Saved.trace old ok

theorem Saved.chain {a reg out fs} {xs : ChainTree a reg g fs out u} (old : m.Saved p B A) (ok : xs.Models I A C ls) :
    m.Saved p B C := Operation.Saved.chain old ok

end Modes
end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid
