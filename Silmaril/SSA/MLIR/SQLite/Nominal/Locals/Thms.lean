module

public import Silmaril.SSA.MLIR.SQLite.Nominal.Locals.Defs
public import Silmaril.SSA.MLIR.SQLite.Nominal.Thms
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Views.Thms
import Silmaril.Proofs.SSA.MLIR.SQLite.Nominal.Locals.Project

/-! Forward data-pointee erasure without changing ordered MLIR code. -/

public section
namespace Silmaril.MLIR.SQLite.Nominal.Locals

open Silmaril.SSA.SQLite.CallsABI.Nominal (Dialect LocalTy Site View)
open Silmaril.SSA.SimpleProfiles (wrappers)
open Silmaril.MLIR.Pure (Operands)

variable {Γ Δ : List Arith.Width} {d : Dialect} {v : View} {scope : List LocalTy}
variable {site : Site d.body} {xs : Operands Γ (slots site.decl.sig.params)}
variable {next : Body (wrappers d.body.eraseEnv) (results site.erase.decl.sig.result ++ Γ) Δ}
variable {b : Body (wrappers d.body.eraseEnv) Γ Δ}

theorem storage_void (t : LocalTy) : storage t.voidPtr = storage t := Proofs.storage_void t

theorem emit_iff : emit? d v scope site xs next = some b ↔
    Fits d v scope site xs ∧ b = .effect site.erase xs next := by
  unfold emit?
  split <;> simp_all [eq_comm]

/-- Successful emission gives this very request, for every input and reply. -/
theorem emit_tree (ok : emit? d v scope site xs next = some b) (env : Arith.Env Γ) :
    b.eval env = .ask site.erase (args site.erase.decl.sig.params (xs.eval env))
      (fun r => next.eval ((pack site.erase.decl.sig.result r).append env)) := by
  rw [(emit_iff.mp ok).2]
  rfl

theorem project (ok : Fits d .typed scope site xs) :
    Fits d .voidPtr (scope.map LocalTy.voidPtr) site xs :=
  Proofs.project ok

/-- Keep the same site, indices, continuation and lowered program. -/
theorem emit_project (ok : emit? d .typed scope site xs next = some b) :
    emit? d .voidPtr (scope.map LocalTy.voidPtr) site xs next = some b :=
  emit_iff.mpr ⟨project (emit_iff.mp ok).1, (emit_iff.mp ok).2⟩

/-- The earlier atom-only API embeds into any well-formed local dialect
for that body. Apply Request.emit_calls to the resulting block. -/
theorem emit_request {ts : Sorts} (wf : d.WF) (c : Request d.body ts)
    (k : Body (wrappers d.body.eraseEnv) (results c.site.erase.decl.sig.result ++ slots ts) Δ) :
    emit? d .typed (ts.map LocalTy.atom) c.site c.operands k = some (c.emit k) :=
  emit_iff.mpr ⟨Proofs.ofRequest wf c, rfl⟩

open Silmaril.SSA.SQLite.CallsABI.Nominal.Examples in
/-- Synthetic scope with a local predicate and both addresses. Only the
typed view distinguishes which pointer is the actual member. -/
theorem lock_views :
    let d : Dialect := ⟨enter, [sqliteMutexLayout, mutexLayout], true⟩
    let locals := [LocalTy.i1, .atom (.ptr "pthread_mutex_t"), .atom (.ptr "sqlite3_mutex")]
    let member : Operands [MLIR.Pure.i1, i64, i64] [i64] := .cons (.there .here) .nil
    let parent : Operands [MLIR.Pure.i1, i64, i64] [i64] := .cons (.there (.there .here)) .nil
    Fits d .typed locals lockRequest.site member ∧
      ¬ Fits { d with allowI1 := false } .typed locals lockRequest.site member ∧
      ¬ Fits d .typed locals lockRequest.site parent ∧
      Fits d .voidPtr (locals.map LocalTy.voidPtr) lockRequest.site parent :=
  by dsimp only; unfold Fits; decide +kernel

end Silmaril.MLIR.SQLite.Nominal.Locals
