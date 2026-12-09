module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElab.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.GlobalStep.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeBodyTotal.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElab.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowerTotal

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

private theorem checkValues_i32 (h : Hooks) (loc : Loc) (v r : Cell) (env : ModuleEnv)
    (s : State) (hr : s.store.get r = .valtype i32) (hv : s.store.get v = .valtype i32) :
    ((checkValues h loc #[v] #[r]).run env).run s = .ok ((), s) := by
  simp [checkValues, checkWith, check, getT, hr, hv, forIn, ForIn.forIn,
    bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, ReaderT.run, StateT.run, ValType.same, i32]

/-- The result check consumes the singleton typing and preserves its store. -/
private theorem elabBody (fr : List (String × String × Bool)) (env : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : e.Shaped i) (loc : Loc) (r : Cell) (s : State)
    (hs : LocalsTyped s i32) (hd : StoreDesc s.store) (hr : s.store.get r = .valtype i32) :
    ∃ s', ((elabFuncWithBody (configWith fr false) [.i32] [i] loc none #[r]).run env).run s =
        .ok ([e.typedAt i s.store.nodes.size], s') ∧
      s'.store.nodes.size = s.store.nodes.size + e.cells ∧ StoreInv s'.store s.store.nodes.size i32 := by
  let label : LabelInfo := ⟨none, some #[r], [], false⟩
  obtain ⟨st', hseq, hsz, hinv, hag⟩ := seqWith_sTree_total fr env hsh
    { s with labels := label :: s.labels } (fun k => hs k) hd
  simp only at hsz hinv hag
  simp only [elabFuncWithBody, withLabel, mkHooks, hooksOf]
  simp only [ReaderT.run, StateT.run, label, Decompile.Convert.numType] at hseq
  have hres := Lower.GlobalStep.resolveValType_i32 loc env s
  simp only [ReaderT.run, StateT.run] at hres
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, Functor.map, StateT.map,
    hres, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, pure, Except.pure, Option.map, ReaderT.run, StateT.run]
  rw [hseq]
  -- The shaped statement has a result cell, so there is no divergent block to retag.
  have hret : ∀ b,
      retagLastBlock [e.typedAt i s.store.nodes.size] #[e.cell s.store.nodes.size] b #[r] = false := by
    intro b
    simp [retagLastBlock, divergentInferredBlock, STree.typedAt_cells hsh]
  have hrlt := lt_size_of_get s.store r _ hr
  have hr' : st'.get r = .valtype i32 := by
    rw [← get_prefix s.store st' hd r hrlt (Nat.lt_of_lt_of_le hrlt (by omega))
      (fun j hj => (hag j (Nat.lt_of_le_of_lt hj hrlt)).symm)]
    exact hr
  have hv := STree.get_cell e st' s.store.nodes.size _ hinv hsz
  simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind, StateT.modifyGet,
    List.tail_cons, ReaderT.pure, ReaderT.bind, hret, Bool.false_eq_true, ↓reduceIte,
    Array.size_singleton, List.length_singleton, beq_self_eq_true]
  have hcv := checkValues_i32 (mkHooks (configWith fr false)) loc (e.cell s.store.nodes.size)
    r env { s with store := st', seqUninit := s.uninit, reachable := true, blockArgs := #[] } hr' hv
  simp only [ReaderT.run, StateT.run, mkHooks, hooksOf, Option.map] at hcv
  rw [hcv]
  exact ⟨_, rfl, hsz, hinv⟩

/-- Production function elaboration reserves cells 0–2 for the two locals and result. -/
theorem elabFunction (fr : List (String × String × Bool)) (env : ModuleEnv) (ls : BoundLocs)
    {e : STree} {i : Instr Loc} (hsh : e.Shaped i) :
    ∃ st, Elab.run env (elabFuncWith (configWith fr false) ((boundSigAt .i32 ls).params.map (·.desc))
        (boundSigAt .i32 ls).results [i] ls.fnField none) = .ok ([e.typedAt i 3], st) ∧
      st.nodes.size = 3 + e.cells ∧ StoreInv st 3 i32 := by
  have hres := fun l s => Lower.GlobalStep.resolveValType_i32 l env s
  simp only [ReaderT.run, StateT.run] at hres
  simp only [boundSigAt, List.map_cons, List.map_nil, Decompile.Convert.numType,
    Elab.run, elabFuncWith, withScope, List.forIn_cons, List.forIn_nil, List.mapM_cons,
    List.mapM_nil, bind, ReaderT.bind, StateT.bind, Except.bind, hres, fresh, bindLocal, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, pure, ReaderT.pure, StateT.pure,
    Except.pure, ReaderT.run, StateT.run, Store.make]
  simp only [Array.size_push, Array.size_empty, Nat.zero_add, Nat.reduceAdd]
  let entryNode : Node := .root (.valtype i32)
  let entry : State :=
    { store := { nodes := ((#[].push entryNode).push entryNode).push entryNode }
      locals := [(Decompile.Convert.localName 1, ⟨1, ls.x1⟩),
                 (Decompile.Convert.localName 0, ⟨0, ls.x0⟩)]
      returns := #[2] }
  have hloc : LocalsTyped entry i32 := by
    rintro ⟨_ | _ | k, hk⟩
    · have hzero : Decompile.Convert.localName 0 = "x_0" := by
        simp only [Decompile.Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
          Nat.toDigits_zero]
        rfl
      have hone : Decompile.Convert.localName 1 = "x_1" := by
        simp only [Decompile.Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
          Nat.toDigits_of_lt_base (show 1 < 10 by decide), Nat.digitChar_eq_one.mpr rfl]
        rfl
      exact ⟨⟨0, ls.x0⟩, by simp [entry, hzero, hone]; rfl, rfl, by simp [entry]⟩
    · exact ⟨⟨1, ls.x1⟩, by simp [entry], rfl, by simp [entry]⟩
    · omega
  have hdesc : StoreDesc entry.store := by
    intro c d h
    have hc : c < 3 := lt_of_getElem?_some h
    rcases c with _ | _ | _ | c
    · simp [entry, entryNode] at h
    · simp [entry, entryNode] at h
    · simp [entry, entryNode] at h
    · exact absurd hc (Nat.not_lt.mpr (Nat.le_add_left 3 c))
  obtain ⟨s', hbody, hsz, hinv⟩ := elabBody fr env hsh ls.fnField 2 entry hloc hdesc rfl
  simp only [ReaderT.run, StateT.run, entry, entryNode, i32] at hbody
  rw [hbody]
  exact ⟨_, rfl, hsz, hinv⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowerTotal
