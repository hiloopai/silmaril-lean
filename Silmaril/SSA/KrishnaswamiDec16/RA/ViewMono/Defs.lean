module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Safe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Cur.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ViewMono.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# RA-safety is not monotone in the view, at the RA machine (notes/concurrent/ra/proofs.md (RA-D))

A `write` stores the view of the thread in its message.  So a postcondition that reads the view of
a message, and not the view of the thread, holds after a write from a view and fails after the same
write from a larger view.  Such a postcondition is closed under larger views of the thread.

* `rSafeDF_base`: one unfolding of an action of the model.
* `writeT Fml l v`: the tree `write l v`.
* `lastVwPost l a`: "the view of the last entry of `l` is `0` at `a`".  It does not read the view of
  the thread.
* `rSafeD_writeT`: `write l v` is RA-safe for it from a view that is `0` at `a`.
* `not_rSafeD_writeT`: and from no view that is not.
* `not_rSafeD_view_mono_write`: so RA-safety at `RAV.mach` is not monotone in the view, for a
  postcondition closed under larger views, at a view that is current for the part.

For lifted postconditions RA-safety is the same at all current views (`Over.rSafeD_view`):
`lastVwPost` is not a lift, since it reads a view that the erasure forgets.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Fml : Type} [Nominal 𝔸 Fml]

variable (Fml) in
/-- The action `write l v` of a thread. -/
abbrev writeA (l : 𝔸) (v : Val 𝔸) : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).Act :=
  ⟨.inl SEOpD16.write, (l, v)⟩

variable (Fml) in
/-- The tree `write l v`. -/
noncomputable def writeT (l : 𝔸) (v : Val 𝔸) : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R PUnit :=
  Tree.node (writeA Fml l v) fun r => Tree.ret r

/-- The view of the last entry of `l` is `0` at `a`.  The view of the thread is not read. -/
def lastVwPost (l a : 𝔸) : RPostQ 𝔸 (Mem 𝔸) Fml PUnit :=
  fun _ => {y | ∀ h : Hist 𝔸, y.2.2.1.val l = some ⟨h⟩ → h.lastVw.ts a = 0}

/-- The part with the one entry `(1, v₀, V₀)` at `l`, and no token. -/
noncomputable def onePart (l : 𝔸) (v₀ : Val 𝔸) (V₀ : RA.View 𝔸) : Part 𝔸 (Mem 𝔸) Fml :=
  ((FMap.single l ⟨Hist.one 1 Nat.one_pos (v₀, V₀)⟩ : Mem 𝔸), emp)

end RAV

end SSA
