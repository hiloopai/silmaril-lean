module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Scope.Defs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.Scope.Frame

@[expose] public section

/-! # Scope laws: framing, external writers and immutability -/

namespace Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

variable {N : Type}

theorem agreeOn_iff_restrict_eq (S : Scope N) (s s' : Store N) :
    Store.AgreeOn S s s' ↔ Store.restrict S s = Store.restrict S s' :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.agreeOn_iff_restrict_eq S s s'

theorem agreeOn_global (s s' : Store N) : Store.AgreeOn Scope.global s s' ↔ s = s' :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.agreeOn_global s s'

theorem agreeOn_trans {S : Scope N} {a b c : Store N} (h₁ : Store.AgreeOn S a b)
    (h₂ : Store.AgreeOn S b c) : Store.AgreeOn S a c :=
  fun n p hp => (h₁ n p hp).trans (h₂ n p hp)

/-- Agreement on a scope implies agreement on any smaller scope. -/
theorem agreeOn_anti {S S' : Scope N} (h : ∀ n p, S' n p → S n p) {a b : Store N}
    (hab : Store.AgreeOn S a b) : Store.AgreeOn S' a b :=
  fun n p hp => hab n p (h n p hp)

theorem scope_path_le_vfs (n : N) (p : String) :
    ∀ n' p', Scope.path n p n' p' → Scope.vfs n n' p' := fun _ _ h => h.1

theorem scope_vfs_le_global (n : N) : ∀ n' p', Scope.vfs n n' p' → Scope.global n' p' :=
  fun _ _ _ => trivial

/-- Frame: an operation that is not a write attempt on the scope leaves it unchanged. -/
theorem storeStep_agreeOn [DecidableEq N] (S : Scope N) (s : Store N) (o : Op N)
    (ho : ¬ WritesTo S o) : Store.AgreeOn S s (storeStep s o).2 :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.storeStep_agreeOn S s o ho

/-- Locality: the reply depends only on the file the operation names. -/
theorem storeStep_resp_congr [DecidableEq N] {s s' : Store N} (o : Op N)
    (h : s o.vfsName o.path = s' o.vfsName o.path) :
    (storeStep s o).1 = (storeStep s' o).1 :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.storeStep_resp_congr o h

theorem noExternalWriters_iff_quiet (S : Scope N) (env : Store N → Store N → Prop) :
    NoExternalWriters S env ↔ Quiet S env = env :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.noExternalWriters_iff_quiet S env

theorem quiet_noExternalWriters (S : Scope N) (env : Store N → Store N → Prop) :
    NoExternalWriters S (Quiet S env) :=
  fun _ _ h => h.2

/-- Soundness of the syntactic discipline: no write attempts in the log and no
external writers give effectwise immutability. The converse fails (`Checks`). -/
theorem immutable_of_noWriteAttempts [DecidableEq N] {S : Scope N}
    {env : Store N → Store N → Prop} (henv : NoExternalWriters S env) {s : Store N}
    {tr : Trace N} {t : Store N} (htr : NoWriteAttempts S tr)
    (h : Run env storeRel s tr t) : Immutable S env storeRel s tr t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.immutable_of_noWriteAttempts henv htr h

theorem immutable_end {S : Scope N} {env : Store N → Store N → Prop}
    {step : Step (Store N) N} {s : Store N} {tr : Trace N} {t : Store N}
    (h : Immutable S env step s tr t) : Store.AgreeOn S s t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.immutable_end h

/-- Immutability of a scope gives immutability of every smaller scope: global implies
per-VFS implies per-path. -/
theorem immutable_anti {S S' : Scope N} (hS : ∀ n p, S' n p → S n p)
    {env : Store N → Store N → Prop} {step : Step (Store N) N} {s : Store N}
    {tr : Trace N} {t : Store N} (h : Immutable S env step s tr t) :
    Immutable S' env step s tr t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.immutable_anti hS h

end Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models
