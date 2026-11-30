module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.ReplyDispatch.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.ReplyDispatch

open Paper.WithCaseBind.BitQuery (signature)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

theorem canonical_replay_proof {a : Schedule} (p : Spelling a) :
    WithAdministrativeReturns.Eqv false [Bit] p.written a.canonical Exits := by
  refine .cfg registers (.refl entry_typed.hasType) (fun _ => ?_)
  have row := p.body.normalize_eqv id
  rwa [p.normalizes] at row

theorem observe_eq_of_replay_proof {r s : Region signature.Instr}
    (e : WithAdministrativeReturns.Eqv false [Bit] r s Exits) (g : Bool) :
    observe r g = observe s g := by
  obtain ⟨hr, hs⟩ := e.typed
  exact observe_eq_of_valid (valid_of_eqv false (ofAdministrativeReturns false e) hr hs) g

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.ReplyDispatch
