module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.ScopedView.Defs
import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Snapshot.Thms
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.ScopedView.Transfer

@[expose] public section

/-! # Laws of scoped views, and the total-blob and tree adapters -/

namespace Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

variable {σ N : Type}

/-! ## The identity view is the optional-blob `Scope` vocabulary -/

theorem agreeVia_id (S : Scope N) : AgreeVia id S = Store.AgreeOn S := rfl

theorem noExternalWritersVia_id (S : Scope N) :
    NoExternalWritersVia id S = NoExternalWriters S := rfl

theorem quietVia_id (S : Scope N) : QuietVia id S = Quiet S := rfl

theorem immutableVia_id (S : Scope N) : ImmutableVia id S = Immutable S := rfl

/-! ## Generic laws -/

theorem noExternalWritersVia_iff_quiet (obs : σ → Store N) (S : Scope N)
    (env : σ → σ → Prop) : NoExternalWritersVia obs S env ↔ QuietVia obs S env = env :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.noExternalWritersVia_iff_quiet obs S env

theorem quietVia_noExternalWriters (obs : σ → Store N) (S : Scope N) (env : σ → σ → Prop) :
    NoExternalWritersVia obs S (QuietVia obs S env) :=
  fun _ _ h => h.2

theorem immutableVia_end {obs : σ → Store N} {S : Scope N} {env : σ → σ → Prop}
    {step : Step σ N} {s : σ} {tr : Trace N} {t : σ}
    (h : ImmutableVia obs S env step s tr t) : AgreeVia obs S s t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.immutableVia_end h

/-- Global implies per-VFS implies per-path, through any view. -/
theorem immutableVia_anti {obs : σ → Store N} {S S' : Scope N}
    (hS : ∀ n p, S' n p → S n p) {env : σ → σ → Prop} {step : Step σ N} {s : σ}
    {tr : Trace N} {t : σ} (h : ImmutableVia obs S env step s tr t) :
    ImmutableVia obs S' env step s tr t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.immutableVia_anti hS h

/-- Freezing the whole state freezes every scoped view of it. The converse fails for
trees (`Checks`). -/
theorem immutableVia_of_frozen_id (obs : σ → Store N) (S : Scope N) {env : σ → σ → Prop}
    {step : Step σ N} {s : σ} {tr : Trace N} {t : σ} (h : Frozen id env step s tr t) :
    ImmutableVia obs S env step s tr t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.immutableVia_of_frozen_id obs S h

/-- Soundness of the write discipline for any interpreter whose observation
`storeStep` commutes with. -/
theorem immutableVia_of_noWriteAttempts [DecidableEq N] {obs : σ → Store N}
    {g : σ → (o : Op N) → o.Resp × σ}
    (hcomm : ∀ a o, storeStep (obs a) o = ((g a o).1, obs (g a o).2))
    {S : Scope N} {env : σ → σ → Prop} (henv : NoExternalWritersVia obs S env) {s : σ}
    {tr : Trace N} {t : σ} (htr : NoWriteAttempts S tr)
    (h : Run env (Step.ofFun g) s tr t) : ImmutableVia obs S env (Step.ofFun g) s tr t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.immutableVia_of_noWriteAttempts hcomm henv htr h

/-! ## Total blobs -/

theorem agreeVia_ofTotal_iff (S : Scope N) (a b : TotalStore N) :
    AgreeVia Store.ofTotal S a b ↔ ∀ n p, S n p → a n p = b n p :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.agreeVia_ofTotal_iff S a b

theorem immutableVia_ofTotal_of_noWriteAttempts [DecidableEq N] {S : Scope N}
    {env : TotalStore N → TotalStore N → Prop}
    (henv : NoExternalWritersVia Store.ofTotal S env) {s : TotalStore N} {tr : Trace N}
    {t : TotalStore N} (htr : NoWriteAttempts S tr) (h : Run env totalRel s tr t) :
    ImmutableVia Store.ofTotal S env totalRel s tr t :=
  immutableVia_of_noWriteAttempts storeStep_ofTotal henv htr h

/-! ## Trees: path contents, not shape -/

theorem agreeVia_ofTrees_iff (S : Scope N) (a b : N → Tree) :
    AgreeVia Store.ofTrees S a b ↔
      ∀ n p, S n p → (a n).lookup (decodePath p) = (b n).lookup (decodePath p) := Iff.rfl

theorem immutableVia_ofTrees_of_noWriteAttempts [DecidableEq N] {S : Scope N}
    {env : (N → Tree) → (N → Tree) → Prop}
    (henv : NoExternalWritersVia Store.ofTrees S env) {s : N → Tree} {tr : Trace N}
    {t : N → Tree} (htr : NoWriteAttempts S tr) (h : Run env treeRel s tr t) :
    ImmutableVia Store.ofTrees S env treeRel s tr t :=
  immutableVia_of_noWriteAttempts storeStep_ofTrees henv htr h

end Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models
