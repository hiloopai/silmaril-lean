module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeCode

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Lower

theorem binop_intBinOp (o : Silmaril.Wasm.IntBinOp) (op : BinOp)
    (hop : Convert.intBinOp o = some op) (t : Silmaril.Wasm.IntType) :
    Lower.binop op (ival t) = .ok (.binOp (tnum t o)) := by
  cases o <;> simp [Convert.intBinOp] at hop <;> subst hop <;> cases t <;>
    first | rfl | (rename_i s; cases s <;> rfl)

theorem lowerAt_typedAt_code (lanes : List Lower.LowerLane) (T : Typing) (st : LState)
    (t : Silmaril.Wasm.IntType)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) :
    ∀ (n : Nat) (e : OpTree) (i : Instr Loc) (c : Nat), e.depth < n → e.Shaped i →
    e.TypedInt T t i c → e.NoHints i →
    ((Lower.lowerAt lanes n (e.typedAt i c)).run T).run st = .ok (e.tcode t, st) := by
  intro n
  induction n with
  | zero => intro e _ _ hd; omega
  | succ n ih =>
    intro e i c hd hs hty hh
    cases hs with
    | param k x info hints hx =>
      have hw' : st.locals.lookup x.desc = some (Convert.localName k.val) := hx ▸ hloc k
      simp only [OpTree.NoHints] at hh
      simp only [OpTree.typedAt, Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Instr.hints,
        Lower.attachHintsLast, hh]
      simp [ReaderT.run, StateT.run, read, MonadReader.read,
        MonadReaderOf.read, ReaderT.read, readThe, Lower.liftE, pure, ReaderT.pure,
        StateT.pure, StateT.get, Except.pure, Except.bind, bind, ReaderT.bind,
        StateT.bind, StateT.get, get, getThe, MonadStateOf.get, liftM, monadLift,
        MonadLift.monadLift, MonadLiftT.monadLift, hw', OpTree.tcode]
    | bin o a b op ia ib info hints hop ha hb =>
      obtain ⟨hv, hta, htb⟩ := hty
      obtain ⟨hh, hha, hhb⟩ := hh
      simp only [OpTree.depth] at hd
      have ea := ih a ia c (by omega) ha hta hha
      have eb := ih b ib (c + a.leaves) (by omega) hb htb hhb
      simp only [ReaderT.run, StateT.run] at ea eb
      simp only [OpTree.typedAt, Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Instr.hints,
        Lower.attachHintsLast, hh]
      have hbo := binop_intBinOp o op.desc hop t
      cases t <;>
      simp_all [ReaderT.run, StateT.run, read, MonadReader.read,
        MonadReaderOf.read, ReaderT.read, readThe, Lower.liftE, pure, ReaderT.pure,
        StateT.pure, Except.pure, Except.bind, bind, ReaderT.bind, StateT.bind,
        Lower.operandType, OpTree.tcode, ival]

theorem mapM_singleton (f : TypedInstr → LowerM (List Target.TInstr)) (x : TypedInstr)
    (T : Typing) (st : LState) (r : List Target.TInstr)
    (h : ((f x).run T).run st = .ok (r, st)) :
    (([x].mapM f).run T).run st = .ok ([r], st) := by
  simp only [ReaderT.run, StateT.run] at h
  simp [List.mapM_cons, List.mapM_nil, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, h]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeCode
