module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.Resumption
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open PhaseScheduler (Model)

private theorem close_before_g {m : Model} {env : Environment}
    {v w : Source.Result} (found : env.lookup "g_closure_arg" = some (v, w))
    {t s : Sparse.State} (cleanup : CleanupEntry m env t s) (target : Bool) :
    close (side (if target then Prod.fst else Prod.snd) env) (openBeforeG target) =
      seq (callExpr "g" (if target then v else w)) (OpenCall.afterG m.cell m.call target) := by
  have noBinder : without none env = env := by simp [without]
  unfold openBeforeG seq
  rw [close_let, noBinder, close_call, close_lookup _ found, close_suffix cleanup target]
  cases target <;> rfl

theorem open_g_cleanup (m : Model) {args returns observe : ResultRel}
    {sites : String → Source.Result → Source.Result → Sparse.Place → Prop}
    {entryT entryS : Sparse.State}
    (tables : LookupRel m.targetProgram m.sourceProgram args returns
      (fun name v w => CallOwnership m (sites name v w) entryT entryS))
    {fnS : Function} (installed : m.sourceProgram "g" = some fnS)
    (zero : m.scalarRel (.integer 0) (.integer 0)) (empty : observe (.val []) (.val [])) :
    OpenFrom m.targetProgram m.sourceProgram (BeforeGEntry m args sites entryT entryS)
      (CleanupWorld m) observe (openBeforeG true) (openBeforeG false) := by
  intro env relation t s entrance
  obtain ⟨v, w, atArguments, related, bindings, owned⟩ := entrance
  have entry : CleanupEntry m env t s := ⟨bindings, owned.active⟩
  have atT : close (side Prod.fst env) (openBeforeG true) = seq (callExpr "g" v) m.restGT :=
    close_before_g atArguments entry true
  have atS : close (side Prod.snd env) (openBeforeG false) = seq (callExpr "g" w) m.restGS :=
    close_before_g atArguments entry false
  rw [atT, atS]
  have suffixNames : RelatedEnv observe (freeNames (openSuffix true) ++ freeNames (openSuffix false)) env := by
    refine ⟨relation.entries, ?_⟩
    intro x member
    apply relation.covers
    simp only [openBeforeG, seq, freeNames, List.mem_append, List.mem_filter, bne_iff_ne] at member ⊢
    grind
  refine resume_lookup tables installed related (binder := none) (k := m.restGT) (l := m.restGS)
    (fun world => ⟨_, _, PhaseScheduler.CleanupPhase.cleanup world.active⟩) ?_ owned
  intro rt rs nextT nextS _ returned
  have post : CleanupEntry m env nextT nextS := ⟨bindings, returned.active⟩
  have next := open_cleanup m zero empty env suffixNames nextT nextS post
  have tDone : close (side Prod.fst env) (openSuffix true) = m.restGT := close_suffix post true
  have sDone : close (side Prod.snd env) (openSuffix false) = m.restGS := close_suffix post false
  change AtAll m.targetProgram m.sourceProgram (CleanupWorld m) observe m.restGT nextT m.restGS nextS
  simpa only [tDone, sDone] using next

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call
