module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Structured.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Structured.Function

@[expose] public section

/-! # Production lowering of structured typed bodies

For every registered environment, `Step` and `Body` give success at arbitrary nesting depth
and predict the final list of local keys. The label stack and return depth are restored.
The proof uses the registered dispatcher's unfolding equation at each node. It permits
allocation and shadowing even in nested scopes and makes no assumption about the spelling
chosen by the fresh-label or local-name allocator. In particular, the proof works for
any list returned by the partial helper `labelsIn` and does not prove its termination.

At function entry only the names of the parameters are needed. For any admitted body the
only remaining error in `lowerFuncWith` is an invalid inline export. No premise runs the
elaborator, lowerer, or compiler. This starts at typed syntax and does not establish that a
source elaborates, or that the resulting text module resolves or validates. -/

namespace Silmaril.Wasm.Wax.Full.Lower.Structured

variable {T : Typing} {Γ Δ : List String}

theorem lowerWith_step (L : GC.LEnv) {i : TypedInstr} (ok : Step T Γ i Δ)
    (s : LState) (hs : s.locals.map Prod.fst = Γ) :
    ∃ code t, ((lowerWith (lanesWith L) i).run T).run s = .ok (code, t) ∧
      t.locals.map Prod.fst = Δ ∧ t.labels = s.labels ∧ t.retLabel = s.retLabel := by
  obtain ⟨c, t, he, hk, hl, hr, _⟩ :=
    Proofs.Wasm.Wax.Full.Compile.Lower.Structured.stepRuns L ok s hs
  exact ⟨c, t, he, hk, hl, hr⟩

theorem lowerWith_body (L : GC.LEnv) {is : List TypedInstr} (ok : Body T Γ is Δ)
    (s : LState) (hs : s.locals.map Prod.fst = Γ) :
    ∃ codes t, ((is.mapM (lowerWith (lanesWith L))).run T).run s = .ok (codes, t) ∧
      t.locals.map Prod.fst = Δ ∧ t.labels = s.labels ∧ t.retLabel = s.retLabel := by
  obtain ⟨cs, t, he, hk, hl, hr, _⟩ :=
    Proofs.Wasm.Wax.Full.Compile.Lower.Structured.bodyRuns L ok s hs
  exact ⟨cs, t, he, hk, hl, hr⟩

/-- The same allocated locals and flattened code work for every attribute list. -/
theorem lowerFuncWith_body (L : GC.LEnv) (T : Typing) (name : Ident) (typ : Option Ident)
    (sign : Option FuncType) (label : Option Label) {is : List TypedInstr}
    (ok : Body T (parameters sign) is Δ) :
    ∃ locals code, ∀ attrs, lowerFuncWith (lanesWith L) T name typ sign is attrs label = (do
      let ns ← exports name.desc attrs
      let tu : Target.TTypeUse :=
        (typ.map (index T.info.remap), sign.map (funcType T.info.remap))
      pure (.func (some name.desc) tu locals code ns (compilationPriority attrs))) :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Structured.function L T name typ sign label ok

theorem lowerFuncWith_success_iff (L : GC.LEnv) (T : Typing) (name : Ident) (typ : Option Ident)
    (sign : Option FuncType) (attrs : List Attribute) (label : Option Label)
    {is : List TypedInstr} (ok : Body T (parameters sign) is Δ) :
    (∃ f, lowerFuncWith (lanesWith L) T name typ sign is attrs label = .ok f) ↔
      ValidExports attrs :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Structured.success_iff L T name typ sign attrs label ok

theorem lowerFuncWith_error_iff (L : GC.LEnv) (T : Typing) (name : Ident) (typ : Option Ident)
    (sign : Option FuncType) (attrs : List Attribute) (label : Option Label)
    {is : List TypedInstr} (ok : Body T (parameters sign) is Δ) (msg : String) :
    lowerFuncWith (lanesWith L) T name typ sign is attrs label = .error msg ↔
      exports name.desc attrs = .error msg :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Structured.error_iff L T name typ sign attrs label ok msg

end Silmaril.Wasm.Wax.Full.Lower.Structured
