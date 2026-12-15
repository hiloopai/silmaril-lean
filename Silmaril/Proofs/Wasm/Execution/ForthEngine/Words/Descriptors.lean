module

public import Silmaril.Wasm.Execution.ForthEngine.Words.Defs
public import Silmaril.Wasm.Execution.Core.Instantiation

/-! Import indices and closed scalar signatures for a variable-arity dictionary. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Words.Proofs

open Validation

private theorem subst_i32s (n : Nat) (σ : Subst) :
    (Ty.ofList (List.replicate n Ty.i32)).subst σ = Ty.ofList (List.replicate n Ty.i32) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, Ty.ofList_cons, Ty.subst, ih]
    rfl

private theorem lift_group (sig : Signature) :
    liftRec sig.recType = .group (.cons (.sub true .nil
      (Ty.funcOf (List.replicate sig.inputs .i32) (List.replicate sig.outputs .i32))) .nil) := by
  simp [Signature.recType, Signature.funcType, liftRec, liftSub, liftComp, liftResult,
    Ty.funcOf, liftVal, Ty.i32]

theorem expand (sig : Signature) :
    Expand sig.defined (Ty.funcOf (List.replicate sig.inputs .i32) (List.replicate sig.outputs .i32)) := by
  apply Expand.iff.mpr
  simp [DefType.expand?, Signature.defined, lift_group, unrolldt, unrollrt, Ty.subs,
    Ty.funcOf, Ty.subst, subst_i32s, Ty.body]

private theorem allocated_one (sig : Signature) (acc : List DefType) :
    (rolldt acc.length (liftRec sig.recType)).map (·.substAll (acc.map .dt)) = [sig.defined] := by
  simp [Signature.defined, rolldt, rollrt, lift_group, Ty.subs, Ty.length, Ty.funcOf,
    Ty.substAll, Ty.subst, subst_i32s]

private theorem allocated_words (ws : Table) (acc : List DefType) :
    (types ws).foldl
      (fun ds rt => ds ++ (rolldt ds.length (liftRec rt)).map (·.substAll (ds.map .dt))) acc =
      acc ++ ws.map (·.sig.defined) := by
  induction ws generalizing acc with
  | nil => simp [types]
  | cons d rest ih =>
    rw [show types (d :: rest) = d.sig.recType :: types rest from rfl, List.foldl_cons,
      allocated_one, ih]
    simp

theorem allocTypes_eq (ws : Table) : Core.allocTypes (types ws) = ws.map (·.sig.defined) :=
  allocated_words ws []

theorem types_length (ws : Table) : (types ws).length = ws.length := by
  simp [types]

theorem imports_length (ws : Table) (base : Nat) :
    (imports ws base).length = ws.length := by
  simp [imports]

variable {ws : Table} {i : Nat} {d : Descriptor}

theorem types_getElem? (hd : ws[i]? = some d) :
    (types ws)[i]? = some d.sig.recType := by
  simp [types, hd]

theorem imports_getElem? (base : Nat) (hd : ws[i]? = some d) :
    (imports ws base)[i]? = some ⟨d.moduleName, d.exportName, .func (typeIdx (base + i))⟩ := by
  simp [imports, List.getElem?_zipIdx, hd, Descriptor.importAt]

theorem check_ok_iff (ws : Table) (reserved : List String) (base : Nat) :
    check ws reserved base = .ok () ↔
      base + ws.length < 2 ^ 32 ∧
      (∀ d ∈ ws, d.sig.inputs < 2 ^ 32 ∧ d.sig.outputs < 2 ^ 32) ∧
      (∀ d ∈ ws, d.name ≠ "" ∧ ∀ c ∈ d.name.toList, c.isWhitespace = false) ∧
      (∀ d ∈ ws, d.key ∉ reserved.map String.toLower) ∧
      (ws.map Descriptor.key).Nodup ∧ (ws.map Descriptor.external).Nodup := by
  simp [check, ite_eq_iff]

theorem indices_of_check {reserved : List String} {base : Nat}
    (ok : check ws reserved base = .ok ()) (hi : i < ws.length) :
    (idx i).toNat = i ∧ (typeIdx (base + i)).toNat = base + i := by
  have h := (check_ok_iff ws reserved base).mp ok |>.1
  simp only [idx, typeIdx, Idx.toNat, Fin.val_ofNat]
  exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩

private theorem allocated_prefix (pre post : List RecType) :
    Core.allocTypes pre <+: Core.allocTypes (pre ++ post) := by
  induction post using List.reverseRecOn with
  | nil => simp
  | append_singleton post rt ih =>
    apply ih.trans
    rw [← List.append_assoc]
    simp only [Core.allocTypes, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact List.prefix_append _ _

theorem allocTypes_getElem? (pre post : List RecType) (hd : ws[i]? = some d) :
    (Core.allocTypes (pre ++ types ws ++ post))[(Core.allocTypes pre).length + i]? =
      some d.sig.defined := by
  obtain ⟨tail, ht⟩ := allocated_prefix (pre ++ types ws) post
  have hp : Core.allocTypes (pre ++ types ws) = Core.allocTypes pre ++ ws.map (·.sig.defined) := by
    simp only [Core.allocTypes, List.foldl_append, allocated_words]
  have hi := (List.getElem?_eq_some_iff.mp hd).1
  rw [← ht, hp, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  rw [Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hi)]
  simp [hd]

end Silmaril.Wasm.Execution.ForthEngine.Words.Proofs
