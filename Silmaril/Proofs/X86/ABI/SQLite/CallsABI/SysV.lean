module

public import Silmaril.X86.ABI.SQLite.CallsABI.Defs

public section
namespace Silmaril.Proofs.X86.ABI.SQLite.CallsABI

open Silmaril.SSA.SQLite.CallsABI Silmaril.SSA.SQLite.CallsABI.X64
open Silmaril.X86 (Reg)
open Silmaril.X86.ABI Silmaril.Machine.SystemV.Abi

theorem unpack_pack (t : Ty) (x : t.Val) : unpack t (pack t x) = x := by
  cases t <;> rfl

theorem unpack_pack_args (ts : List Ty) (a : Vals ts) :
    unpackArgs ts (packArgs ts a) = a := by
  induction ts with
  | nil => cases a; rfl
  | cons t ts ih =>
    obtain ⟨x, xs⟩ := a
    exact congrArg₂ Prod.mk (unpack_pack t x) (ih xs)

theorem unpack_pack_ret (o : Option Ty) (r : Result o) :
    unpackRet o (packRet o r) = r := by
  cases o with
  | none => cases r; rfl
  | some t => exact unpack_pack t r

private theorem tag_eq (t : Ty) (v : (sysvTy t).Value) :
    tag t = (sysvTy t).shape.tagsOf v := by
  cases t <;> rfl

private theorem argTags_eq (ts : List Ty) (v : SysV.Values (ts.map sysvTy)) :
    argTags ts = SysV.tagsOf (ts.map sysvTy) v := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨x, xs⟩ := v
    exact congrArg₂ Prod.mk (tag_eq t x) (ih xs)

private theorem retTags_eq (o : Option Ty) (r : SysV.ResultType (o.map sysvTy)) :
    retTags o = SysV.resultTags (o.map sysvTy) r := by
  cases o with
  | none => rfl
  | some t => exact tag_eq t r

theorem observe_sysv {env : Env} (site : Site env) (links : Bindings)
    {call : Ffi.Call} {final : Ffi.State} {writes : Ffi.Footprint} {apart : Nat → Nat → Prop}
    {a : site.decl.sig.Args} {r : site.decl.sig.Ret}
    (abi : site.decl.abi = .sysv64)
    (target : links.address? site.decl.target = some call.entry)
    (pre : SysV.Precondition (sysvSig site.decl.sig) (sysvArgs _ a) call apart)
    (post : SysV.Postcondition (sysvSig site.decl.sig) (sysvRet _ r) call final writes) :
    observeSysV? site links call final = some (a, r) := by
  let s := site.decl.sig
  have args : SysV.readArguments (sysvSig s) call (argTags s.params) () =
      some (sysvArgs s a) := by
    rw [argTags_eq _ (packArgs _ a)]
    exact SysV.precondition_reads _ _ _ _ pre
  have result : SysV.readReturn (sysvSig s) call final (retTags s.result) =
      some (sysvRet s r) := by
    rw [retTags_eq _ (packRet _ r)]
    exact SysV.postcondition_reads _ _ _ _ _ post
  obtain ⟨_, entry⟩ := pre
  obtain ⟨_, _, ret, _⟩ := post
  unfold observeSysV?
  dsimp only [s] at args result
  simp [abi, target, entry.pc, ret.pc, args, result, sysvArgs, sysvRet,
    unpack_pack_args, unpack_pack_ret]

theorem sysv_frame {s : Sig} {r : s.Ret} {call : Ffi.Call} {final : Ffi.State}
    {writes : Ffi.Footprint}
    (post : SysV.Postcondition (sysvSig s) (sysvRet s r) call final writes)
    (storage : call.resultStorage = none) :
    Ffi.Return call final ∧ Ffi.Frame writes call final ∧
    ∀ reg, reg ≠ .rsp → clobber .sysv64 reg = false →
      final.machine.core.read reg = call.initial.machine.core.read reg := by
  have keep := SysV.post_preserves _ _ _ _ _ post
  obtain ⟨p, _, ret, _, _, frame⟩ := post
  refine ⟨ret, ?_, keep⟩
  simpa [storage, SysV.Plan.resultWrites] using frame

theorem sysv_target {env : Env} (site : Site env) (links : Bindings)
    {call : Ffi.Call} {final : Ffi.State} {x : site.decl.sig.Args × site.decl.sig.Ret}
    (ok : observeSysV? site links call final = some x) :
    site.decl.abi = .sysv64 ∧ links.address? site.decl.target = some call.initial.machine.core.rip ∧
      final.machine.core.rip = call.exit := by
  simp [observeSysV?, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨⟨⟨abi, addr⟩, pc⟩, ret⟩, _⟩ := ok
  exact ⟨abi, pc.symm ▸ addr, ret⟩

theorem agrees_iff {W E : Type} [DecidableEq E] [DecidableEq W] (s : Sig) (f : Summary s W E)
    (a : s.Args) (w : W) (tr : List E) (w' : W) (obs : Option (s.Args × s.Ret)) :
    agrees s f a w tr w' obs = true ↔
      ∃ r, obs = some (a, r) ∧ (Contract.ofSummary f).run a w tr r w' := by
  cases obs with
  | none => simp [agrees]
  | some x =>
    obtain ⟨actual, r⟩ := x
    simp [agrees, and_assoc]

end Silmaril.Proofs.X86.ABI.SQLite.CallsABI
