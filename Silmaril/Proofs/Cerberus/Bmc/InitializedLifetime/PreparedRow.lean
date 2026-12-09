module

public import Silmaril.Cerberus.Bmc.InitializedLifetime.GeneratedKill.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Thms

public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedLifetime

open Silmaril.Cerberus Core Core.Dynamics Bmc PreexecCat GlobalScalarInit CoreActionMetadata
open Silmaril.Cerberus.Bmc.InitializedLifetime.GeneratedKill

variable {σ : Type} {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Env}

theorem preparedRow_exact (body : Body) (g : Generated σ) (a : Vertex g.preexec)
    (p : BodyRead.Prepared file conversion fn o ambient) (h : isPreparedRow body g a p = true) :
    ∃ parent, (g.row a).1 = parent ++ [1] ∧ nodeAt parent body = some p.load.body := by
  let path := (g.row a).1
  have hp : path = path.dropLast ++ [1] := by
    simpa [isPreparedRow, path] using (Bool.and_eq_true_iff.mp h).1
  have hnode : nodeAt path.dropLast body = some p.load.body := by
    have hm := (Bool.and_eq_true_iff.mp h).2
    cases hh : nodeAt path.dropLast body with
    | none => simp [path, hh] at hm
    | some e =>
      have he : BodyRead.loadBody p.load.procedureLoc p.load.marker e = some p.load := by
        simpa [path, hh] using hm
      exact congrArg some ((BodyRead.loadBody_iff _ _ _ _).mp he).2.2
  exact ⟨path.dropLast, hp, hnode⟩

end Silmaril.Proofs.Cerberus.Bmc.InitializedLifetime
