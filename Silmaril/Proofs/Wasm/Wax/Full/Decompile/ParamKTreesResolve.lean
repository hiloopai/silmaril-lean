module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Defs
import Std.Data.String.ToNat

@[expose] public section

/-! # Proofs: production resolution and Bridge of the lowered direct call

* `funcName_inj`: the names `f_i` are distinct (`Nat.repr_injective`).
* `fnSpace_hits` and `resolve_fnSpace`: in the space `[f_0, …, f_(n-1)]`, `$f_j` has exactly one
  binding, `j`, when `j < n`, and none otherwise.
* `instr_tcall` and `toCoreInstr_call`: production `Resolve.instr` and `Bridge.toCoreInstr` on the
  call.
* `callsOk_call` and `resolve_bridge_call`: the bounds come from `callsOk` and the function count.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesResolve

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem funcName_inj {i j : Nat} (h : Convert.funcName i = Convert.funcName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [Convert.funcName, String.toList_append] at h1
  have h2 : (toString i).toList = (toString j).toList := by simpa using h1
  exact Nat.repr_injective (String.toList_inj.mp h2)

theorem fnSpace_hits (j : Nat) : ∀ n : Nat,
    (((fnSpace n).toList.zipIdx.filter (·.1 == some (Convert.funcName j))).map (·.2)) =
      if j < n then [j] else []
  | 0 => by simp [fnSpace]
  | n + 1 => by
    have ih := fnSpace_hits j n
    simp only [fnSpace, List.toList_toArray] at ih ⊢
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.filter_append, List.map_append,
      ih]
    simp only [List.map_cons, List.map_nil, List.length_map, List.length_range, List.zipIdx_cons,
      List.zipIdx_nil, zero_add, List.filter_cons, List.filter_nil]
    by_cases hj : j < n
    · have hne : Convert.funcName n ≠ Convert.funcName j := fun h => by
        have := funcName_inj h; omega
      simp [hj, hne, show j < n + 1 by omega]
    · by_cases hjn : j = n
      · subst hjn; simp
      · have hne : Convert.funcName n ≠ Convert.funcName j := fun h => hjn (funcName_inj h).symm
        simp [hj, hne, show ¬ j < n + 1 by omega]

/-- **The namespace lookup**: `$f_j` resolves to `j` exactly when `j < n`. -/
theorem resolve_fnSpace {n j : Nat} (h : j < n) :
    (fnSpace n).resolve "function" (.id (Convert.funcName j)) = .ok j := by
  simp only [Resolve.Space.resolve, fnSpace_hits j n, h, ↓reduceIte]
  rfl

theorem resolve_fnSpace_ge {n j : Nat} (h : n ≤ j) :
    (fnSpace n).resolve "function" (.id (Convert.funcName j)) =
      .error s!"unknown function ${Convert.funcName j}" := by
  simp only [Resolve.Space.resolve, fnSpace_hits j n, show ¬ j < n by omega, ↓reduceIte]
  rfl

/-- **Resolve the call**: in any environment whose function space is `fnSpace n`, production
`Resolve.instr` maps `call $f_j` to `call j` for `j < n`, leaving the type-use state unchanged. -/
theorem instr_tcall {env : Resolve.Env} (ls : Resolve.Labels) (st : Resolve.TypeUses) {n j : Nat}
    (hf : env.funcs = fnSpace n) (h : j < n) :
    (Resolve.instr env ls (tcall j)).run st = .ok (.call j, st) := by
  simp only [tcall, Resolve.instr, Resolve.instr.lift, Resolve.plain, Resolve.plain.fn, hf,
    resolve_fnSpace h]
  rfl

/-- **Bridge the call**: production `Bridge.toCoreInstr` maps `call j` to the Core call of
function `Convert.idx j` for `j < 2 ^ 32`. -/
theorem toCoreInstr_call {j : Nat} (h : j < 2 ^ 32) :
    Bridge.toCoreInstr (.call j) = .ok (.call ⟨Convert.idx j⟩) := by
  have hi : Convert.idx j = ⟨j, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
  simp only [Bridge.toCoreInstr, Bridge.toCoreIdx, h, ↓reduceDIte, hi]
  rfl

theorem toCoreInstr_call_ge {j : Nat} (h : 2 ^ 32 ≤ j) :
    Bridge.toCoreInstr (.call j) = .error (.range "function index" j) := by
  simp only [Bridge.toCoreInstr, Bridge.toCoreIdx, show ¬ j < 2 ^ 32 by omega, ↓reduceDIte]
  rfl

/-- `callsOk` at a call node: the target exists at the caller's width. -/
theorem callsOk_call {t : Silmaril.Wasm.IntType} {ws : List Silmaril.Wasm.IntType} {j : Nat}
    {a b : KTree t} (h : (KTree.call j a b).callsOk ws = true) :
    ws[j]? = some t ∧ j < ws.length ∧ a.callsOk ws = true ∧ b.callsOk ws = true := by
  simp only [KTree.callsOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1, (List.getElem?_eq_some_iff.mp h1).1, h2, h3⟩

/-- **The call, resolved and bridged**: a call node of a function of `fs` that satisfies
`callsOk`, in a module of fewer than `2 ^ 32` functions whose function space is `fnSpace`. -/
theorem resolve_bridge_call {fs : List (String × KFn)} (hlen : fs.length < 2 ^ 32)
    {t : Silmaril.Wasm.IntType} {j : Nat} {a b : KTree t}
    (hc : (KTree.call j a b).callsOk (fs.map fun q => q.2.1) = true) {env : Resolve.Env}
    (hf : env.funcs = fnSpace fs.length) (ls : Resolve.Labels) (st : Resolve.TypeUses) :
    (Resolve.instr env ls (tcall j)).run st = .ok (.call j, st) ∧
      Bridge.toCoreInstr (.call j) = .ok (.call ⟨Convert.idx j⟩) := by
  obtain ⟨-, hj, -, -⟩ := callsOk_call hc
  simp only [List.length_map] at hj
  exact ⟨instr_tcall ls st hf hj, toCoreInstr_call (by omega)⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesResolve
