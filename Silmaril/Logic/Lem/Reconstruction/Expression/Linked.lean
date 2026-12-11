module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Files
public import Silmaril.Logic.Lem.Shallow.Targets
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Linked

/-! # Shallow denotations of source expressions across file boundaries -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression
open Core Elaboration

/-- A public ordinary definition in a policy-enabled development. The
same source tree works at every assignment and for every handler
realizing the installed clauses, including Installed.interpret. -/
theorem ordinary_denotation {t reg w fs key ns spec rhs path} (a : Build t reg w fs)
    (on : w.rules.isSome) (defined : Defines a.world key ns spec rhs)
    (pub : (publicNames a.exports).Resolves path key) :
    letI := w.types
    let M := a.world.runtimeAt a.files.extension.types_eq
    ∃ (sig : Elaboration.Signature) (v : Shallow.Value a path sig.scheme)
        (u : Derivation a.world ns sig.params [] Fin.elim0 rhs.val sig.result),
      Shallow.value? a path sig.scheme = some v ∧ v.key = key ∧ u.Valid ∧
      ∀ δ (m : Handler (Installed a.world ns sig.params) (Site.Value δ)),
        Realizes M δ Installed.code Installed.matches m →
        v.apply δ = u.denote M δ m (fun i => i.elim0) :=
  Proofs.ordinary_denotation a on defined pub

end Silmaril.Logic.Lem.Reconstruction.Expression
