module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64OfferRun.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.I64NegDispatchActual.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.I64NormalizedAdapter.Thms
@[expose] public section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param
namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

private theorem i64CastOfferNone_run_local
    (refs : List (String × String × Bool))
    (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (st : State) (b : BitVec 64)
    (lo lop li lc : Loc) :
    let offer : ElabM (Option TypedInstr × Unit) :=
      forIn (configWith refs false).lanes (none, ()) (fun (l : ElabLane) _acc => do
        if let some r ← l.run (hooksOf (configWith refs false) rec chk)
            (i64LitAt b lo lop li lc) then
          return .done (some r, ())
        else
          return .yield (none, ()))
    offer.run env st = .ok ((none, ()), st) := by
  dsimp
  exact i64CastOfferNone refs rec chk env st b lo lop li lc

theorem i64CastElabDescWith
    (refs : List (String × String × Bool))
    (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (s s1 : State) (v' : TypedInstr) (v : InferredType)
    (b : BitVec 64) (lo lop li lc : Loc)
    (hrec : ((rec (intLitAt64 b lo lop li)).run env).run s = .ok (v', s1))
    (hcell : v'.info.cells = #[1])
    (hv : v = .number ∨ v = .largeInt)
    (hstore : s1.store = { nodes := #[.root (.valtype ⟨.i64, none⟩), .root v] }) :
    ((elabDescWith (configWith refs false) rec chk (i64LitAt b lo lop li lc)).run env).run s =
      .ok (.mk (.cast v' (.ascribed .i64)) ⟨#[2], lc⟩ {},
        { s1 with store := { s1.store with nodes :=
          #[.root (.valtype ⟨.i64, none⟩), .root (.valtype ⟨.i64, none⟩),
            .root (.valtype ⟨.i64, none⟩)] } }) := by
  unfold elabDescWith
  simp only [i64LitAt, Instr.desc, ReaderT.run, StateT.run, ReaderT.bind, StateT.bind, bind]
  let loop : ElabM (Option TypedInstr × Unit) :=
    forIn (configWith refs false).lanes (none, ()) (fun (l : ElabLane)
      (_acc : Option TypedInstr × Unit) => do
        if let some r ← l.run (hooksOf (configWith refs false) rec chk)
            (.mk (.cast (intLitAt64 b lo lop li) (.ascribed .i64)) lc {}) then
          return .done (some r, ())
        else
          return .yield (none, ()))
  have hlo : loop.run env s = .ok ((none, ()), s) := by
    dsimp [loop]
    change ((forIn (configWith refs false).lanes (none, ()) (fun (l : ElabLane)
      (_acc : Option TypedInstr × Unit) => do
        if let some r ← l.run (hooksOf (configWith refs false) rec chk)
            (i64LitAt b lo lop li lc) then
          return .done (some r, ())
        else
          return .yield (none, ())) env).run s) = .ok ((none, ()), s)
    exact i64CastOfferNone_run_local refs rec chk env s b lo lop li lc
  change (loop.run env s).bind _ = _
  rw [hlo]
  simp only [Except.bind]
  simp only [ReaderT.bind, StateT.bind, bind]
  have hrec' : rec (intLitAt64 b lo lop li) env s = .ok (v', s1) := hrec
  rw [hrec']
  simp only [Except.bind]
  have hone : one v' env s1 = .ok (1, s1) := by
    unfold one
    simp [hcell, pure, ReaderT.pure, StateT.pure, Except.pure]
  rw [hone]
  have hnum := i64CastNumericContinuation env s1 v' lc v hcell hv hstore
  simp only [ReaderT.run, StateT.run, ReaderT.bind, StateT.bind, bind] at hnum
  rw [hone] at hnum
  simp only [Except.bind] at hnum
  convert hnum using 1; simp only [Instr.info, Instr.hints]

theorem i64Cast_negative_dispatch
    (refs : List (String × String × Bool)) (fuel : Nat)
    (env : ModuleEnv) (s : State) (b : BitVec 64)
    (lo lop li lc : Loc) (hneg : b.toInt < 0)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.i64, none⟩)] }) :
    ((elabAt (configWith refs false) (fuel + 3) (i64LitAt b lo lop li lc)).run env).run s =
      .ok (.mk (.cast
        (.mk (.unOp ⟨.neg, lop⟩
          (.mk (.int (toString (-b.toInt).toNat)) ⟨#[1], li⟩ {})) ⟨#[1], lo⟩ {})
        (.ascribed .i64)) ⟨#[2], lc⟩ {},
        { s with store := { s.store with nodes :=
          #[.root (.valtype ⟨.i64, none⟩), .root (.valtype ⟨.i64, none⟩),
            .root (.valtype ⟨.i64, none⟩)] } }) := by
  obtain ⟨v, hvstr, hv, hrun⟩ := negative_i64_operand_dispatch (configWith refs false) fuel env s b lo lop li hneg hs
  let j : TypedInstr := .mk (.unOp ⟨.neg, lop⟩
      (.mk (.int (toString (-b.toInt).toNat)) ⟨#[1], li⟩ {})) ⟨#[1], lo⟩ {}
  let s1 : State := { s with store := { nodes := #[.root (.valtype ⟨.i64, none⟩), .root v] } }
  have hrun' : ((elabAt (configWith refs false) (fuel + 2) (intLitAt64 b lo lop li)).run env).run s = .ok (j, s1) := by
    simpa [j, s1, hs] using hrun
  have hcast := i64CastElabDescWith refs (elabAt (configWith refs false) (fuel + 2))
    (elabCheckedAt (configWith refs false) (fuel + 2)) env s s1 j v b lo lop li lc hrun' rfl hv (by
      dsimp [s1])
  simpa [elabAt, j, s1, hs] using hcast
end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
