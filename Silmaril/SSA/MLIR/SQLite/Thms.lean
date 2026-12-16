module

public import Silmaril.SSA.MLIR.SQLite.Defs
public import Silmaril.SSA.MLIR.SQLite.Pure.Thms
public import Silmaril.SSA.SimpleProfiles.Thms
import Silmaril.Proofs.SSA.MLIR.SQLite.Ordered

/-! Rewrites from ordered MLIR blocks to the shared SSA profiles.
Equality of request trees retains every continuation, including those for
replies that the wrapper ignores. -/

public section

namespace Silmaril.MLIR.SQLite

open Arith (Env)
open Silmaril.SSA.SQLite
open Silmaril.SSA.SimpleProfiles

/-- Resolve a branch only for the given input. This preserves the ordered
tree at *every* fuel, even when there is no returned value. -/
theorem specialize_run {d L Γ Δ} (cfg : CF.Ordered.Cfg (Body d) L Γ Δ) (x : Env Γ) (k : Nat) :
    run (specialize cfg x) k x = run cfg k x :=
  Proofs.specialize_run cfg x k

/-- Eliminate the diamond and its join. Nothing is read on the null edge. -/
theorem field_run (t : CallsABI.Ty) (off : Nat) (fallback : t.Val) (p : BitVec 64) (k : Nat) :
    run (fieldCfg t off fallback) (k + 3) (.cons p .nil) =
      (if p = 0#64 then .done fallback else readField t p off).bind
        (fun v => .done (some (.cons v .nil))) :=
  Proofs.field_run t off fallback p k

/-- Fusing the copy preserves read-before-write even for overlapping windows. -/
theorem copyOut_run (t : CallsABI.Ty) (src dst : Nat) (status : BitVec 32)
    (p out : BitVec 64) (k : Nat) :
    run (copyOut t src dst status) (k + 1) (.cons p (.cons out .nil)) =
      (readField t p src).bind (fun v => (writeField t out dst v).bind
        (fun _ => .done (some (.cons status .nil)))) := rfl

/-- Fuse a call and void return. The admitted site, arguments and effect remain. -/
theorem discard_run {Γ calls} (s : CallsABI.Site calls)
    (vs : MLIR.Pure.Operands Γ (s.decl.sig.params.map width)) (input : Env Γ) (k : Nat) :
    run (discard s vs) (k + 1) input =
      (invoke s (args s.decl.sig.params (vs.eval input))).bind
        (fun _ => .done (some .nil)) := rfl

/-- The finite-return observation forgets only the reply. -/
theorem discard_calls {Γ calls W E} (s : CallsABI.Site calls) (m : CallsABI.Model W E)
    (vs : MLIR.Pure.Operands Γ (s.decl.sig.params.map width)) (input : Env Γ) (k : Nat)
    (w w' : W) (tr : List E) :
    (run (discard s vs) (k + 1) input).runCalls m w tr (some .nil) w' ↔
      ∃ r, s.call m (args s.decl.sig.params (vs.eval input)) w tr r w' := by
  rw [discard_run]
  simp [Tree.runCalls, invoke, Tree.bind, CallsABI.Rel.bind, CallsABI.Rel.ret]

/-! Correspondence with the four intrinsic λ_iter terms. -/

theorem version_ssa : Pure.version.run .nil = .ok (.ok (versionBody.tree ()).value) :=
  Pure.version_run

theorem strLength_ssa (p : BitVec 64) (k : Nat) :
    run strLength (k + 3) (.cons p .nil) =
      (lengthBody.tree (p, ())).bind (fun v => .done (some (.cons v .nil))) := by
  rw [length_tree]
  exact field_run .i32 24 0 p k

theorem fileSize_ssa (p out : BitVec 64) (k : Nat) :
    run fileSize (k + 1) (.cons p (.cons out .nil)) =
      (fileSizeBody.tree (p, out, ())).bind (fun v => .done (some (.cons v .nil))) := by
  rw [fileSize_tree]
  exact copyOut_run .i64 24 0 0 p out k

theorem mutexEnter_ssa (p : BitVec 64) (k : Nat) :
    run mutexEnter (k + 1) (.cons p .nil) =
      (enterBody.tree (p, ())).bind (fun _ => .done (some .nil)) := by
  rw [enter_tree]
  exact discard_run CallsABI.lockSite (.cons .here .nil) (.cons p .nil) k

theorem mutexEnter_calls {W E} (m : CallsABI.Model W E) (p : BitVec 64)
    (w w' : W) (tr : List E) :
    (run mutexEnter 1 (.cons p .nil)).runCalls m w tr (some .nil) w' ↔
      ∃ r, CallsABI.lockSite.call m (p, ()) w tr r w' :=
  discard_calls (Γ := [i64]) CallsABI.lockSite m (.cons .here .nil) (.cons p .nil) 0 w w' tr

/-- A certificate for *these* pointer values and grants, uniformly in the
stored value and heap. Even an aliasing load cannot be removed if denied.
The store and its permission check survive the rewrite. -/
@[expose] def forward? (g : Grants) (t : CallsABI.Ty) (a b : Nat) (p q : BitVec 64) :
    Option { dst : Body memory [i64, i64, width t] [width t] // ∀ (v : t.Val) h,
      let env : Env [i64, i64, width t] := .cons p (.cons q (.cons v .nil))
      ((storeReload t a b).eval env).runMem g h = (dst.eval env).runMem g h } :=
  if ok : p.toNat + a = q.toNat + b ∧ Allowed g.reads t q b then
    some ⟨storeForwarded t a, fun v h =>
      forward (α := Env [width t]) g h t p q a b v (fun x => .done (.cons x .nil)) ok.1 ok.2⟩
  else none

end Silmaril.MLIR.SQLite
