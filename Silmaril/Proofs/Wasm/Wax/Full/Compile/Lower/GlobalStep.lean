module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.GlobalStep.Defs

set_option linter.unusedSimpArgs false

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.GlobalStep

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Elab

theorem resolveValType_i32 (l : Loc) (env : ModuleEnv) (s : Elab.State) :
    ((resolveValType l .i32).run env).run s = .ok (⟨.i32, none⟩, s) := by
  simp [resolveValType, resolveValType.go, read, MonadReader.read, MonadReaderOf.read,
    ReaderT.read, readThe, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure,
    StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift]
  rfl

theorem lowerField_global_i32 (f : Located (ModuleField Loc)) (l : Loc) (n : Ident) (m : Bool)
    (init : Instr Loc) (st : FieldState) (C : FieldCtx)
    (hcond : C.opts.owners = none ∨ Conditions.instrItems init = [])
    (hforms : C.opts.collectForms = false)
    (j : TypedInstr) (s1 : Elab.State)
    (hel : ((elabCheckedWith C.cfg ⟨.i32, none⟩ init).run st.env).run {} = .ok (j, s1))
    (hconst : Check.constant ⟨s1.store, {}⟩ (st.env.globals.map fun (g, m, _) => (g, m)) j =
      .ok ())
    (code : List Target.TInstr) (ls : LState)
    (hlow : ((lowerWith C.lanes j).run ⟨s1.store, C.info⟩).run {} = .ok (code, ls)) :
    lowerField f l (.global n m (some .i32) init []) st C =
      .ok { st with
        env := { st.env with globals := st.env.globals ++ [(n.desc, m, .i32)] }
        defined := st.defined ++ [((n.desc, m, .i32), C.path)]
        out := st.out ++ [.global (some n.desc) (globalType C.info.remap m .i32) code []]
        prov := st.prov ++ [.leaf C.run] } := by
  rw [lowerField]
  have hc : (C.opts.owners.isSome && !(Conditions.instrItems init).isEmpty) = false := by
    rcases hcond with h | h <;> simp [h]
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hforms, Bool.false_and, Elab.run, liftDiag]
  have hconst' : Check.constant ⟨s1.store, {}⟩ (st.env.globals.map fun x => (x.1, x.2.1)) j =
      .ok () := by
    rw [← hconst]
  have hres := resolveValType_i32 f.loc st.env {}
  simp only [ReaderT.run, StateT.run] at hel hlow hres
  simp [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, hres, hel, get, getThe, MonadStateOf.get,
    MonadState.get, StateT.get, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
    hconst', hlow, guardedExportFields, exports, Except.map, Except.mapError]


end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.GlobalStep
