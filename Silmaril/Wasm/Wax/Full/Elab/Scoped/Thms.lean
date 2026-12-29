module

public import Silmaril.Wasm.Wax.Full.Elab.Scoped.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped.Function

@[expose] public section

/-! # Production elaboration of scoped i32 statements

The hypothesis is a derivation on the source AST. The result satisfies the same scope
rules on typed syntax. Erasing the annotations recovers the input exactly, including
identifiers, spans, hints and loop labels. The dispatcher induction uses nesting depth
and includes the syntax-derived fallback. There is no caller budget or depth cap.

These are void bodies with character literals and local reads as operands. The proofs
stop at the typed body and inference store. They do not cover parsing, owner replay,
module assembly, Wasm validation or execution. -/

namespace Silmaril.Wasm.Wax.Full.Elab.Scoped

variable {Γ Δ : List String} {is : List (Instr Loc)}

/-- A fresh sequence restores the entry locals, labels, return cells and other
state fields. Only the inference store can grow. -/
theorem elabSeqWith_body (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (src : Body Γ is Δ) (s : State) (ctx : Context Γ s)
    (reach : s.reachable = true) (holes : s.holes = []) (args : s.blockArgs = #[])
    (init : s.uninit = []) (prev : s.seqUninit = []) :
    ∃ ts st, elabSeqWith (configWith fr cd) is env s =
        .ok ((ts, #[], true), { s with store := st }) ∧
      Body Γ ts Δ ∧ Instr.mapInfoList Annot.loc ts = is ∧ Extends s.store st :=
  Proofs.Wasm.Wax.Full.Elab.Scoped.seq fr cd env src s ctx reach holes args init prev

/-- The ordinary function entry used by module lowering, including parameter
binding, the optional function label and the result check. -/
theorem elabFuncWith_body (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (ps : List (Option Ident × ValType)) (types : ∀ p ∈ ps, p.2 = .i32)
    (src : Body (names ps) is Δ) (loc : Loc) (label : Option Label) :
    ∃ ts st, Elab.run env (elabFuncWith (configWith fr cd) ps [] is loc label) = .ok (ts, st) ∧
      Body (names ps) ts Δ ∧ Instr.mapInfoList Annot.loc ts = is ∧ Extends {} st :=
  Proofs.Wasm.Wax.Full.Elab.Scoped.function fr cd env ps types src loc label

end Silmaril.Wasm.Wax.Full.Elab.Scoped
