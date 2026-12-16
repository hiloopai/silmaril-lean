module

public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageAlloc.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStageClauses.RA.Atomic.StageAlloc

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageAlloc.lean
   Revision ba3d87698082dbf9c06f1f019977db8371870361. See docs/ssa/ssa-v2/krishnaswami-stage-clauses.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : Ref.ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}

/-- A view that has seen the start of a cell is current for it. -/
theorem curC_acell {V : RA.View 𝔸} {l : 𝔸} {c : ACell Fam} (h : c.t0 ≤ V.ts l) :
    CurC V (acell T.Fml l c).1 :=
  proof_curC_acell h

/-- A view that has seen the last message of a history is current for it. -/
theorem curC_hpt {V : RA.View 𝔸} {l : 𝔸} {h : Hist 𝔸} (h1 : h.lastVw ≤ V)
    (h2 : h.lastTs ≤ V.ts l) : CurC V (hpt Fam T.Fml l h).1 :=
  proof_curC_hpt h1 h2

/-- The erasure of the part with one history: the heap with its last value. -/
theorem eraseP_hpt (l : 𝔸) (h : Hist 𝔸) :
    (erasure 𝔸 Fam).eraseP (hpt Fam T.Fml l h) = (ptE T l h.lastVal).1 :=
  proof_eraseP_hpt l h

/-- The erasure of the part with the one message of the value `x`. -/
theorem eraseP_hpt_one (l : 𝔸) (t : ℕ) (ht : 0 < t) (x : Val 𝔸) (W : RA.View 𝔸) :
    (erasure 𝔸 Fam).eraseP (hpt Fam T.Fml l (Hist.one t ht (x, W))) = (ptE T l x).1 :=
  proof_eraseP_hpt_one l t ht x W

/-- **The clause of `alloc_at`.**  The frame gives `Q(w)` and the rest; the part of the thread
splits over it at the view with the new location, and the rest gets the whole cell. -/
theorem aPart_allocAt
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    (aPart T app).OpXAt (allocAtSpec T app happ) True :=
  proof_aPart_allocAt happ

/-- **The clause of `unshare`.**  The frame with `Q(x)` gives the rest; the part of the message
read stays with the thread, and the cell is replaced by a history with the one message. -/
theorem aPart_unshare
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    (aPart T app).OpXAt (unshareSpec T app happ) False :=
  proof_aPart_unshare happ

end RAV.Atomic

end SSA.Designated
