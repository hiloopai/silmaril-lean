module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.ScopedView.Defs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.Anchored.Laws
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.Scope.Frame

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

variable {σ N : Type}

theorem immutableVia_end {obs : σ → Store N} {S : Scope N} {env : σ → σ → Prop}
    {step : Step σ N} {s : σ} {tr : Trace N} {t : σ}
    (h : ImmutableVia obs S env step s tr t) : AgreeVia obs S s t :=
  (agreeOn_iff_restrict_eq S (obs s) (obs t)).2
    (frozen_end (view := fun x => Store.restrict S (obs x)) h).symm

theorem immutableVia_anti {obs : σ → Store N} {S S' : Scope N}
    (hS : ∀ n p, S' n p → S n p) {env : σ → σ → Prop} {step : Step σ N} {s : σ}
    {tr : Trace N} {t : σ} (h : ImmutableVia obs S env step s tr t) :
    ImmutableVia obs S' env step s tr t := by
  unfold ImmutableVia Frozen
  refine throughout_mono_pred
    (I := fun x => Store.restrict S (obs x) = Store.restrict S (obs s)) ?_ h
  intro x hx
  exact (agreeOn_iff_restrict_eq S' _ _).1
    (agreeOn_anti hS ((agreeOn_iff_restrict_eq S _ _).2 hx))

/-- Transfer of the soundness of the write discipline along an observation that
`storeStep` commutes with. -/
theorem immutableVia_of_noWriteAttempts [DecidableEq N] {obs : σ → Store N}
    {g : σ → (o : Op N) → o.Resp × σ}
    (hcomm : ∀ a o, storeStep (obs a) o = ((g a o).1, obs (g a o).2))
    {S : Scope N} {env : σ → σ → Prop} (henv : NoExternalWritersVia obs S env) {s : σ}
    {tr : Trace N} {t : σ} (htr : NoWriteAttempts S tr)
    (h : Run env (Step.ofFun g) s tr t) : ImmutableVia obs S env (Step.ofFun g) s tr t := by
  refine throughout_of_preserved
    (I := fun x => Store.restrict S (obs x) = Store.restrict S (obs s)) ?_ ?_ rfl h
  · intro a b ha hab
    rw [← ha]
    exact ((agreeOn_iff_restrict_eq S _ _).1 (henv a b hab)).symm
  · intro a e b he ha hab
    rw [← ha]
    have hb : b = (g a e.op).2 := (congrArg Prod.snd hab).symm
    subst hb
    have hobs : obs (g a e.op).2 = (storeStep (obs a) e.op).2 := by rw [hcomm]
    rw [hobs]
    exact ((agreeOn_iff_restrict_eq S _ _).1 (storeStep_agreeOn S (obs a) e.op (htr e he))).symm

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

variable {σ N : Type}

theorem noExternalWritersVia_iff_quiet (obs : σ → Store N) (S : Scope N)
    (env : σ → σ → Prop) : NoExternalWritersVia obs S env ↔ QuietVia obs S env = env := by
  constructor
  · intro h
    funext a b
    exact propext ⟨fun hab => hab.1, fun hab => ⟨hab, h a b hab⟩⟩
  · intro h a b hab
    rw [← h] at hab
    exact hab.2

theorem immutableVia_of_frozen_id (obs : σ → Store N) (S : Scope N) {env : σ → σ → Prop}
    {step : Step σ N} {s : σ} {tr : Trace N} {t : σ} (h : Frozen id env step s tr t) :
    ImmutableVia obs S env step s tr t := by
  unfold ImmutableVia Frozen
  exact throughout_mono_pred (I := fun x => id x = id s) (fun x hx => by
    simp only [id] at hx
    rw [hx]) h

theorem agreeVia_ofTotal_iff (S : Scope N) (a b : TotalStore N) :
    AgreeVia Store.ofTotal S a b ↔ ∀ n p, S n p → a n p = b n p := by
  constructor
  · intro h n p hp
    exact Option.some.inj (h n p hp)
  · intro h n p hp
    exact congrArg some (h n p hp)

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models
