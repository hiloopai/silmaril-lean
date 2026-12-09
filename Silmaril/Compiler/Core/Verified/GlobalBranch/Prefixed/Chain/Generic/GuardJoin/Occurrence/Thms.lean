module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Inline.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.OccurrenceSupply

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence

open Core CoreAdapter BodyRead.Wrapper

/-- Normalizing UIDs loses no effect-path identity. -/
theorem code_injective : Function.Injective pathCode := Proofs.Compiler.Core.GlobalBranch.OccurrenceSupply.code_injective

/-- Distinct local binder occurrences cannot alias in the same namespace. -/
theorem binder_key_eq {d : Digest} {e o b e' o' b' : Path} {x y : Sym} :
    (binder d e o b x).key = (binder d e' o' b' y).key ↔ e = e' ∧ o = o' ∧ b = b' := by
  simp [binder, Sym.key, code_injective.eq_iff]

/-- A reserved digest keeps generated keys disjoint from original symbols. -/
theorem binder_key_ne_source {d : Digest} {e o b : Path} {x s : Sym}
    (reserved : d ≠ s.digest) : (binder d e o b x).key ≠ s.key := by
  simp [binder, Sym.key, reserved]

/-- At any reader root, the parsed run/save shape registers the actual
substituted bodies without UID or non-aliasing premises. The label search
still has an explicit fuel and a source-side miss on the branch. -/
theorem reader_registered (root : Path) (n : Nat)
    (c : Control) (ann startAnn : List Annot) (pat startPat : Pattern Sym)
    (branch ret save inner : Body)
    (checked : splitBody (.mk ann (.sseq pat ret save)) = some (c,inner))
    (miss : Continuation.Inline.findLabel c.runLabel (n+3) branch = some none)
    (label : c.saveLabel.key = c.runLabel.key) (formal : c.saved.key = c.returned.key) :
    Continuation.Inline.reader uid true (n+5) root
      (.mk ann (.sseq pat (.mk startAnn (.sseq startPat branch ret)) save)) =
      some (Continuation.Inline.registered c (pathCode (root ++ [0,1,0,1])) (pathCode (root ++ [1]))) := by
  refine Continuation.Inline.reader_registered uid root n c ann startAnn pat startPat
    branch ret save inner _ _ checked miss label formal rfl rfl (fun h => ?_)
  simpa using congrArg List.length (code_injective h)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence
