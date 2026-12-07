module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.GlobalStep.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.GlobalStep

@[expose] public section

/-! # The `.global` step of production field lowering: theorems

`lowerField_global_i32`: production `Lower.lowerField` on a global annotated `i32`, with no
attributes, for any name, mutability, initializer and field context. The step is determined by
three production results on the initializer: checked elaboration against `i32` from the empty
elaboration state, `Check.constant` on the elaborated node, and `lowerWith` from the empty
lowering state. The output appends the global to the environment and to `defined`, and emits one
`.global` field with the lowered code and one provenance leaf.

Two side conditions remove production branches this step does not cover: the owner-scope
rejection of a conditional initializer (`hcond`) and the conditional-alias form collection
(`hforms`). `Check.constant` is `partial` and stays a premise.

**Not covered:** whether elaboration, `Check.constant` or lowering succeed on a given
initializer, annotations other than `i32`, export attributes, and the first (globals-only) pass's
use of the result. -/

namespace Silmaril.Wasm.Wax.Full.Lower.GlobalStep

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem resolveValType_i32 (l : Loc) (env : ModuleEnv) (s : Elab.State) :
    ((resolveValType l .i32).run env).run s = .ok (⟨.i32, none⟩, s) :=
  Proofs.Wasm.Wax.Full.Compile.Lower.GlobalStep.resolveValType_i32 l env s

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
        prov := st.prov ++ [.leaf C.run] } :=
  Proofs.Wasm.Wax.Full.Compile.Lower.GlobalStep.lowerField_global_i32 f l n m init st C hcond
    hforms j s1 hel hconst code ls hlow

end Silmaril.Wasm.Wax.Full.Lower.GlobalStep
