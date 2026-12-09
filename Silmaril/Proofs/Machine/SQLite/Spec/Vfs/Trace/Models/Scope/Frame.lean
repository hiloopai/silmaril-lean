module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Scope.Defs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.Replay.Compose
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.Anchored.Laws

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models

open Relation
open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

variable {N : Type}

theorem agreeOn_iff_restrict_eq (S : Scope N) (s s' : Store N) :
    Store.AgreeOn S s s' ↔ Store.restrict S s = Store.restrict S s' := by
  constructor
  · intro h
    funext q
    exact h _ _ q.2
  · intro h n p hp
    exact congrFun h ⟨(n, p), hp⟩

theorem agreeOn_global (s s' : Store N) : Store.AgreeOn Scope.global s s' ↔ s = s' := by
  constructor
  · intro h
    funext n p
    exact h n p trivial
  · rintro rfl _ _ _
    rfl

theorem agreeOn_trans {S : Scope N} {a b c : Store N} (h₁ : Store.AgreeOn S a b)
    (h₂ : Store.AgreeOn S b c) : Store.AgreeOn S a c :=
  fun n p hp => (h₁ n p hp).trans (h₂ n p hp)

theorem agreeOn_anti {S S' : Scope N} (h : ∀ n p, S' n p → S n p) {a b : Store N}
    (hab : Store.AgreeOn S a b) : Store.AgreeOn S' a b :=
  fun n p hp => hab n p (h n p hp)

theorem storeStep_agreeOn [DecidableEq N] (S : Scope N) (s : Store N) (o : Op N)
    (ho : ¬ WritesTo S o) : Store.AgreeOn S s (storeStep s o).2 := by
  intro n p hp
  cases o with
  | read => simp only [storeStep]; split <;> rfl
  | fileSize => simp only [storeStep]; split <;> rfl
  | write n' p' off d =>
    simp only [storeStep]
    split
    · rfl
    · simp only [Store.set]
      split
      · rename_i h
        obtain ⟨rfl, rfl⟩ := h
        exact absurd hp ho
      · rfl

theorem storeStep_resp_congr [DecidableEq N] {s s' : Store N} (o : Op N)
    (h : s o.vfsName o.path = s' o.vfsName o.path) :
    (storeStep s o).1 = (storeStep s' o).1 := by
  cases o <;> simp only [storeStep, Op.vfsName, Op.path] at h ⊢ <;> rw [h] <;> split <;> rfl

theorem noExternalWriters_iff_quiet (S : Scope N) (env : Store N → Store N → Prop) :
    NoExternalWriters S env ↔ Quiet S env = env := by
  constructor
  · intro h
    funext a b
    exact propext ⟨fun hab => hab.1, fun hab => ⟨hab, h a b hab⟩⟩
  · intro h a b hab
    rw [← h] at hab
    exact hab.2

theorem immutable_of_noWriteAttempts [DecidableEq N] {S : Scope N}
    {env : Store N → Store N → Prop} (henv : NoExternalWriters S env) {s : Store N}
    {tr : Trace N} {t : Store N} (htr : NoWriteAttempts S tr)
    (h : Run env storeRel s tr t) : Immutable S env storeRel s tr t := by
  refine throughout_of_preserved (I := fun x => Store.restrict S x = Store.restrict S s)
    ?_ ?_ rfl h
  · intro a b ha hab
    rw [← ha]
    exact ((agreeOn_iff_restrict_eq S a b).1 (henv a b hab)).symm
  · intro a e b he ha hab
    rw [← ha]
    have hb : b = (storeStep a e.op).2 := (congrArg Prod.snd hab).symm
    subst hb
    exact ((agreeOn_iff_restrict_eq S _ _).1 (storeStep_agreeOn S a e.op (htr e he))).symm

theorem immutable_end {S : Scope N} {env : Store N → Store N → Prop}
    {step : Step (Store N) N} {s : Store N} {tr : Trace N} {t : Store N}
    (h : Immutable S env step s tr t) : Store.AgreeOn S s t :=
  (agreeOn_iff_restrict_eq S s t).2 (frozen_end h).symm

theorem immutable_anti {S S' : Scope N} (hS : ∀ n p, S' n p → S n p)
    {env : Store N → Store N → Prop} {step : Step (Store N) N} {s : Store N}
    {tr : Trace N} {t : Store N} (h : Immutable S env step s tr t) :
    Immutable S' env step s tr t := by
  unfold Immutable Frozen
  refine throughout_mono_pred (I := fun x => Store.restrict S x = Store.restrict S s) ?_ h
  intro x hx
  exact (agreeOn_iff_restrict_eq S' x s).1
    (agreeOn_anti hS ((agreeOn_iff_restrict_eq S x s).2 hx))

theorem run_quiet_iff {S : Scope N} {env : Store N → Store N → Prop}
    (h : NoExternalWriters S env) {step : Step (Store N) N} {s : Store N} {tr : Trace N}
    {t : Store N} : Run (Quiet S env) step s tr t ↔ Run env step s tr t := by
  rw [(noExternalWriters_iff_quiet S env).1 h]

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models
