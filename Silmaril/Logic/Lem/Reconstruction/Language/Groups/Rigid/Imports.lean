module

public import Silmaril.Logic.Lem.Reconstruction.Language.Meaning
public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Soundness
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Groups.Rigid.Imports

/-! # Preservation of rigid generated modes across declarations and files -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Modes
open Core Elaboration
variable {g u g₀ : Store} {s : Scope} {ms : List Surface.Relation} {rs : List Surface.Rule}
  {t : Surface.Target} {h : Relations g₀ s ms rs} {m : Modes h} {p : Position ms}

/-- No fixed declaration rule can remove the guard or rebind this
canonical family. This holds even without a model of the continuation. -/
theorem retained {js} (xs : Checks t m.publish js u) (p : Position ms) :
    s.key p.name ∈ u.rigidModes ∧ (Numeric.Class.signatures u.numeric).lookup (s.key p.name) = some (m.profile p) :=
  Proofs.checks xs ⟨m.marked p, m.seen p⟩

variable {D : TypeModel} {I : Basis D} {B : Valuation D m.publish} {A : Valuation D g}
  {C : Valuation D u} {ls : Statements}

/-- Start with `m.saved p B` and follow the modeled suffix of the
declaring file up to any later use. -/
theorem Saved.trace {js} {xs : Language.Trace t g js u} (old : m.Saved p B A) (ok : xs.Models I A C ls) :
    m.Saved p B C := Proofs.trace old ok

/-- Cross whole files before applying `Means.read` at a particular
lexically resolved spelling. Assertions need not be true. -/
theorem Saved.chain {a reg out fs} {xs : ChainTree a reg g fs out u} (old : m.Saved p B A) (ok : xs.Models I A C ls) :
    m.Saved p B C := Proofs.chain old ok

end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Modes
