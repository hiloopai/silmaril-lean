module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Calls.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Calls

public section

/-! # The calls lane: laws

* **Dispatch soundness.** `classify` picks a direct call only for a module function that
  no local shadows, and `call_indirect` through a declared element type only for a
  table that no local shadows. The elaborator records the choice in the typed tree
  (a name carries no cells), and the lowering's `classifyTyped` emits `call` only for a
  callee without cells.
* **`call_ref` vs `call_indirect`.** A callee that is not a table access lowers to
  `call_ref`. A table access lowers to `call_indirect`, and its type use keeps the form
  it was written in: named `(type $ft)` or an inline signature.
* **Losslessness.** The tail form `return_call*` keeps every immediate (`callForm?`
  inverts `returnForm?`). Hints keep their values: under an injective name remap,
  equal lowered hints come from equal source hints. A call-target hint that passes the
  placement check is on an indirect call.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.Calls

open Target Elab.Calls

theorem classify_direct {ι : Type} {s : Scope} {c : Instr ι} {f : Ident}
    (h : classify s c = .direct f) :
    c.desc = .get f ∧ s.isFunc f.desc = true ∧ s.isLocal f.desc = false :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Calls.classify_direct h

theorem classify_tableNamed {ι : Type} {s : Scope} {c : Instr ι} {tab ft : Ident}
    {idx : Instr ι} (h : classify s c = .tableNamed tab idx ft) :
    s.isLocal tab.desc = false ∧ ∃ n, s.table? tab.desc = some ⟨n, .type_ ft⟩ :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Calls.classify_tableNamed h

/-- The lowering emits `call $f` only for a `.get f` callee that the elaborator left
without cells, that is, a function name rather than a value. -/
theorem classifyTyped_direct {t : Typing} {c : TypedInstr} {f : Ident}
    (h : classifyTyped t c = .direct f) : c.desc = .get f ∧ c.info.cells = #[] :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Calls.classifyTyped_direct h

/-- A local shadows a function: the call goes through the local's reference. -/
theorem classify_get_local {ι : Type} {s : Scope} {x : Ident} {info : ι} {hs : Hints}
    (h : s.isLocal x.desc = true) : classify s (.mk (.get x) info hs) = .ref := by
  simp [classify, Instr.desc, h]

theorem callOp_ref {ι : Type} {r : String → String} {ty : Option ValType} {i : TInstr}
    (h : callOp (ι := ι) r ty .ref = .ok i) : ∃ ft, i = .callRef ft := by
  simp only [callOp] at h; split at h <;> simp_all <;> exact ⟨_, h.symm⟩

theorem callOp_tableNamed {ι : Type} (r : String → String) (ty : Option ValType) (tab ft : Ident)
    (idx : Instr ι) : callOp r ty (.tableNamed tab idx ft) =
      .ok (.callIndirect (index r tab) (some (index r ft), none)) := rfl

theorem callOp_tableCast {ι : Type} (r : String → String) (ty : Option ValType) (tab ft : Ident)
    (idx : Instr ι) (n : Bool) : callOp r ty (.tableCast tab idx n ft) =
      .ok (.callIndirect (index r tab) (some (index r ft), none)) := rfl

theorem callOp_tableInline {ι : Type} (r : String → String) (ty : Option ValType) (tab : Ident)
    (idx : Instr ι) (n : Bool) (sign : FuncType) : callOp r ty (.tableInline tab idx n sign) =
      .ok (.callIndirect (index r tab) (none, some (funcType r sign))) := rfl

theorem callForm?_returnForm? {i j : TInstr} (h : returnForm? i = some j) :
    callForm? j = some i :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Calls.callForm?_returnForm? h

theorem returnForm?_injective {i i' j : TInstr} (h : returnForm? i = some j)
    (h' : returnForm? i' = some j) : i = i' :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Calls.returnForm?_injective h h'

/-- `become` replaces exactly the call instruction by its tail form. -/
theorem tailOf_call {pre : List TInstr} {c r : TInstr} (h : returnForm? c = some r) :
    tailOf (pre ++ [c]) = pre ++ [r] := by
  simp [tailOf, h]

/-- The dispatcher's hint mapping (`Lower.lowerHints`, used by `attachHintsLast`) is
lossless under an injective name remap: equal lowered hints come from equal values. -/
theorem lowerHints_values {r : String → String} (hr : Function.Injective r) {h₁ h₂ : Hints}
    (h : Lower.lowerHints r h₁ = Lower.lowerHints r h₂) : hintValues h₁ = hintValues h₂ :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Calls.lowerHints_values hr h

/-- A call-target hint that passes the placement check sits on `call_ref`,
`call_indirect` or their tail forms. -/
theorem checkCarrier_targets {h : Hints} {code : List TInstr} {last : TInstr}
    (hc : checkCarrier h code = .ok ()) (ht : h.targets.isSome) (hl : code.getLast? = some last) :
    targetsCarrier last = true :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Calls.checkCarrier_targets hc ht hl

end Silmaril.Wasm.Wax.Full.Lower.Calls
