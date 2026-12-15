module

public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.Prefix
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.Table
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.State

/-! # Every-run initialization of every imported provider slot -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
open Core

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H}
  {s : Store H} {mi : ModuleInst} {f : Frame} {n i a : Nat} {b : Bool}

private theorem bind {ta : Nat} {ti : TableInst} (ht : s.table? f ⟨0⟩ = some (ta, ti))
    (fits : i < 2 ^ 32) (hi : i < ti.refs.length) (ha : f.module.funcs[i]? = some a) (rest : List Admin) :
    Forced P host ⟨s, f, expression (bindSlot i) ++ rest⟩
      ⟨s.setTable ta { ti with refs := ti.refs.set i (.func a) }, f, rest⟩ := by
  let v := BitVec.ofNat 32 i
  have num : v.toNat = i := Nat.mod_eq_of_lt fits
  have hidx : f.module.funcs[(provider i).toNat]? = some a := by rw [provider_idx fits, ha]
  have ref := head (host := host) (P := P) (args := []) (vs := [.i32 v])
    (i := .refFunc (provider i)) (rest := .plain (.tableSet ⟨0⟩) :: rest)
    (by simp [SingleThreaded.Det.famOf]) trivial (.reference (.refFunc (s := s) hidx))
  have write := head (host := host) (P := P) (args := [.i32 v, .ref (.func a)]) (vs := [])
    (i := .tableSet ⟨0⟩) (rest := rest) (by decide) trivial
    (.table (.setVal (a := .i32) (i := v) ht (num ▸ hi)))
  have both : Forced P host ⟨s, f, expression (bindSlot i) ++ rest⟩
      ⟨s.setTable ta { ti with refs := ti.refs.set v.toNat (.func a) }, f, rest⟩ := ref.trans write
  rwa [num] at both

private theorem loop (h : Rep s mi n b) (hf : f.module = mi) (k : Nat) (hk : k ≤ n)
    (rest : List Admin) :
    Forced P host ⟨s, f, expression ((List.range k).flatMap bindSlot) ++ rest⟩
      ⟨s.setTable (address mi) (partialTable mi n b k), f, rest⟩ := by
  induction k generalizing rest with
  | zero =>
    rw [initial, put_same h.lookup]
    exact .refl
  | succ k ih =>
    have hi : k < n := hk
    have hit := List.getElem?_eq_getElem (hi.trans_le h.imports)
    have ht := put_table h.localTable (List.getElem?_eq_some_iff.mp h.lookup).1 hf (partialTable mi n b k)
    have one := bind (P := P) (host := host) ht (hi.trans h.fits)
      (by rw [partialLength h]; exact hi) (by rw [hf]; exact hit) rest
    rw [put_twice, partialStep h hi hit] at one
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, expression, List.map_append,
      List.append_assoc]
    exact (ih hi.le _).trans one

theorem initialize_forced (h : Rep s mi n b) (hf : f.module = mi) (ty : TypeIdx) :
    Forced P host ⟨s, f, expression (Register.initialize n ty).body⟩
      ⟨installed s mi n, f, [constI32 0]⟩ := by
  have run := loop (P := P) (host := host) h hf n (Nat.le_refl n) [constI32 0]
  rw [finalTable h] at run
  change Forced P host ⟨s, f, expression ((List.range n).flatMap bindSlot ++ [.intConst .i32 0])⟩ _
  rw [expression, List.map_append]
  exact run

end Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
