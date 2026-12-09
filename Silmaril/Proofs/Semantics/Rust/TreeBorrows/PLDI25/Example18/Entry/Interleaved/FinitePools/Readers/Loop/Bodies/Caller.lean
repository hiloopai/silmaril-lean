module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Admission
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers (CallAdvance ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop (Peers CallerCodeAt)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies
open PhaseScheduler (Model)
open Scheduled.Read (FiniteCodeAt)
open Callee.Read (CallCertificateAt ChildCertificate PendingAt AccessEffect)
open OpenCall (callExpr overwrite)
open PhaseScheduler.Peer (Keeps StablePermit)

theorem overwrite_keeps_iff {p : Sparse.Place} {state : Sparse.State}
    {loc : Location} {value : Sparse.Scalar} :
    Keeps p state (overwrite state loc value) ↔ p.location ≠ loc ∨ state.heap p.location = some value := by
  by_cases equal : p.location = loc
  · simp only [equal, ne_eq, not_true_eq_false, false_or]
    exact ⟨fun kept => (by simpa [overwrite, equal] using kept.heap.symm),
      fun h => ⟨by simp [overwrite, equal, h], rfl⟩⟩
  · exact ⟨fun _ => .inl equal, fun _ => ⟨by simp [overwrite, equal], rfl⟩⟩

theorem preserve_peer_permits {m : Model} {t s t' s' : Sparse.State}
    (effect : AccessEffect m.allowed m.scalarRel t s t' s')
    {p : Sparse.Place} (target : StablePermit p t) (source : StablePermit p s) :
    StablePermit p t' ∧ StablePermit p s' := by
  cases effect with
  | pure => exact ⟨target, source⟩
  | store => exact ⟨overwrite_permit target _ _, overwrite_permit source _ _⟩

theorem advance {m : Model} {depth : Bool} {name : String} {places : Sparse.Place → Prop}
    {argT argS : Source.Result} {restT restS eT eS : Source.Expr} {t s : Sparse.State}
    {view : HeapletView} {frame : Sparse.State → Sparse.State → Prop}
    (known : name = "f" ∨ name = "g")
    (tables : CallCertificateAt m.targetProgram m.sourceProgram name places m.allowed m.scalarRel depth)
    (child : depth = true → ChildCertificate m.targetProgram m.sourceProgram places m.allowed m.scalarRel)
    (codeT : FiniteCodeAt depth restT) (codeS : FiniteCodeAt depth restS)
    (runT : restT.toResult = none) (runS : restS.toResult = none)
    (world : StateRel m.scalarRel view m.owners t s)
    (ready : ReadSites places view m.owners m.loc t s)
    (writes : ∀ p, m.allowed p → Callee.PublicStore view m.owners m.loc t s p)
    (held : frame t s)
    (transport : ∀ {p v w oldT oldS}, m.allowed p → m.scalarRel v w →
      t.heap p.location = some oldT → s.heap p.location = some oldS →
      frame (overwrite t p.location v) (overwrite s p.location w))
    (pending : PendingAt places m.allowed m.scalarRel depth name argT argS eT eS) :
    CallAdvance m (PendingAt places m.allowed m.scalarRel depth name argT argS) frame restT restS eT eS t s := by
  obtain ⟨nextT, nextS, t', s', target, unique, source, after, effect, _⟩ :=
    Callee.Read.body_stepAt known tables child codeT codeS world ready writes pending
  refine ⟨nextT, nextS, t', s', target, fun actual => unique
    ((Scheduled.activation_step_iff ⟨_, _, target⟩).mpr actual), source, ?_, ?_⟩
  · cases after with
    | running body => exact .same (.body body)
    | resumed => rw [asThread, runT, asThread, runS]; exact .done
  · cases effect with
    | pure => exact ⟨held, fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    | @store p v w allowed values =>
      obtain ⟨_, atT⟩ := Option.isSome_iff_exists.mp (writes p allowed).allocatedT
      obtain ⟨_, atS⟩ := Option.isSome_iff_exists.mp (writes p allowed).allocatedS
      refine ⟨transport allowed values atT atS, ?_⟩
      intro peer policy
      have apart : peer.location ≠ p.location :=
        fun same => policy.callees p allowed (congrArg Prod.fst same)
      exact ⟨overwrite_keeps_iff.mpr (.inl apart), overwrite_keeps_iff.mpr (.inl apart)⟩

theorem caller {m : Model} {depth : Bool} {placesF placesG : Sparse.Place → Prop} (programs : ProgramsAt m placesF placesG depth) :
    Caller m (PhaseAt m placesF placesG depth) := by
  apply Readers.callerUsing
  refine ⟨fun p hp => (programs.storeSite p hp).protectedBlock, programs.zero, .dispatch, ?_, ?_⟩
  · intro _ _ _ _ held pending
    exact advance (Or.inl rfl) programs.f programs.childF (Scheduled.Read.after_f_codeAt depth _ _ _ true)
      (Scheduled.Read.after_f_codeAt depth _ _ _ false) rfl rfl held.held.world.framed.related held.f held.held.world.writes held
      (fun {p} _ _ _ _ allowed values atT atS =>
        Readers.overwrite_reserved_sites (programs.storeSite p allowed) values atT atS held) pending
  · intro _ _ _ _ held pending _
    exact advance (Or.inr rfl) programs.g programs.childG (Scheduled.Read.after_g_codeAt depth _ _ true)
      (Scheduled.Read.after_g_codeAt depth _ _ false) rfl rfl held.held.world.framed.related held.g held.held.world.writes held
      (fun {p} _ _ _ _ allowed values atT atS =>
        Readers.overwrite_active_sites (programs.storeSite p allowed) values atT atS held) pending

private theorem source_dispatch {m : Model} {depth : Bool} {placesF placesG : Sparse.Place → Prop}
    (programs : ProgramsAt m placesF placesG depth) {name : String} {fn : OpenCall.Function} {arg : Source.Result}
    (installed : m.sourceProgram name = some fn) (code : FiniteCodeAt depth (callExpr name arg)) :
    FiniteCodeAt depth (fn.apply arg) := by
  have preserves {name : String} {places : Sparse.Place → Prop}
      (pair : CallCertificateAt m.targetProgram m.sourceProgram name places m.allowed m.scalarRel depth)
      (atName : m.sourceProgram name = some fn) :=
    let ⟨_, _, bodies⟩ := pair.related fn atName
    (Callee.Read.body_codeAt (bodies arg arg) id).2
  cases depth
  · have possible : name = "f" ∨ name = "g" := by
      simpa only [callExpr, FiniteCodeAt, Expr.val.injEq, List.cons.injEq,
        Sparse.Scalar.function.injEq, and_true] using code.1
    rcases possible with rfl | rfl
    · exact preserves programs.f installed
    · exact preserves programs.g installed
  · have possible : (name = "f" ∨ name = "g") ∨ name = "h" := by
      simpa only [callExpr, FiniteCodeAt, Expr.val.injEq, List.cons.injEq,
        Sparse.Scalar.function.injEq, and_true] using code.1
    rcases possible with (rfl | rfl) | rfl
    · exact preserves programs.f installed
    · exact preserves programs.g installed
    · exact (programs.childF rfl).sourceCode _ _ installed

theorem admission {m : Model} {depth : Bool} {placesF placesG : Sparse.Place → Prop} {spin : Sparse.Place} {v w : Sparse.Scalar}
    (programs : ProgramsAt m placesF placesG depth) : CallerAdmission m (Peers m.scalarRel spin v w) (CallerCodeAt depth) := by
  have closes {e : Source.Expr} {s s' : Sparse.State} {next : Thread}
      (code : FiniteCodeAt depth e) (step : Scheduled.Step m.sourceProgram s e next s') :
      ∀ out, next = .inl out → FiniteCodeAt depth out :=
    Scheduled.Read.finite_closesAt (fun _ _ _ => source_dispatch programs) code step
  refine ⟨?_, Loop.caller_closesUsing closes, Loop.caller_safeUsing closes⟩
  intro _ _ _ lookup _ expr found
  have eq := Sum.inl.inj (Option.some.inj (lookup.symm.trans found))
  subst expr
  exact ⟨Scheduled.Read.outer_call_code depth (Or.inl rfl) m.argFS,
    Scheduled.Read.after_f_codeAt depth _ _ _ false⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies
