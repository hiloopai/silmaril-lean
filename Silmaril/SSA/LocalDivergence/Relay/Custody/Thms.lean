module

public import Silmaril.SSA.LocalDivergence.Relay.Custody.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Owned.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Custody

/-!
# Excluding other holders of a relay credential

In Neel Krishnaswami's pool calculus, agreement and goodness identify
the deposit at a free certificate lock. This deposit and the worker's
retained half account for the entire credential throughout collection.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Pool SepAlg

variable {X : Type} {σ : Config X} {g p z : PartR} {s y : ℤ} {c : Credit} {v : Code X}
  {e : Slot ℤ} {k : Phase}

/-- No other slot has a share of a whole cell owned by the thread.
This applies in particular to the certificate lock during collection. -/
theorem full_excludes {b : Bool} {f : Formula} (hf : FitsAt sem σ g z)
    (ht : σ.pool.val s = some (v, p)) (hp : Sub (cell World y (LCell.full b f)) p)
    (hne : e ≠ .thr s) : (σ.part g e).2.2.1.val y = none :=
  Proofs.Custody.full_excludes hf ht hp hne

/-- Before the fork, the parent's whole credential rules out every deposit.
Here `.blocked` specifies an empty set of exceptions, regardless of the parent's tree. -/
theorem seal_custody (hp : Sub (sealPart y c 0) p)
    (hf : FitsAt sem σ g z) (ht : σ.pool.val s = some (v, p)) :
    Custody σ g s y c .blocked :=
  Proofs.Custody.full (by simp) hp hf ht

/-- A worker keeps sole custody except for the current certificate deposit. -/
theorem Owned.custody {w : Worker} {i : ℕ} (ho : Owned w i k p)
    (hf : FitsAt sem σ g z) (ht : σ.pool.val s = some (v, p)) :
    Custody σ g s w.id w.credit k :=
  Proofs.Custody.owned ho hf ht

theorem Custody.slot_full (h : Custody σ g s y c .blocked) (hne : e ≠ .thr s) :
    (σ.part g e).2.2.1.val y = none :=
  h.slot hne (by simp)

theorem Custody.env (h : Custody σ g s y c k) : g.2.2.1.val y = none :=
  h.slot (e := .env) (by simp) (by simp)

theorem Custody.other {t : ℤ} (h : Custody σ g s y c k)
    (ht : σ.pool.val t = some (v, p)) (hne : t ≠ s) : p.2.2.1.val y = none := by
  have hn := h.slot (e := .thr t) (by simpa using hne) (by simp)
  rwa [Cfg.part_thr_of ht] at hn

end SSA.LocalDivergence.Relay
