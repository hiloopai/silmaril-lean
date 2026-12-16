module

public import Silmaril.SSA.RALockTranslation.Lift.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Lift

/-! Whole-tree inclusion in Neel Krishnaswami's local thread machine.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom Machine SepAlg

variable {A W X Srt : Type} {S : ActSig.{0}} {El : Srt → Type}
  [DecidableEq A] [Infinite A] [∀ s, Nominal A (El s)] [NomSepAlg A W]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} [Nominal A X]

omit [DecidableEq A] [Infinite A] in
/-- Renaming commutes with embedding, so no new support is needed. -/
theorem smul_embed (π : FinPerm A) (c : Tree S.R X) :
    π • embed A W El c = embed A W El (π • c) :=
  Proofs.smul_embed π c

omit [DecidableEq A] [Infinite A] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- Lift an action discipline pointwise, on all branches. -/
theorem acts_embed {P : S.Act → Prop} {T : (threadSig A S El W).Act → Prop}
    (hb : ∀ a, P a → T (baseAct A W El a)) {c : Tree S.R X} (hc : Acts P c) :
    Acts T (embed A W El c) :=
  Proofs.acts_embed hb hc

/-- Preserve the shared invariant, changing name set and framed safety of a memory tree. -/
theorem safe_embed {I : Set W} {Q : Finset A → Set (X × W)} {D : Finset A}
    {c : Tree S.R X} {w : W} (h : M.Safe I D c w Q) :
    ((M.withGhost El).withTake El).Safe I D (embed A W El c) w Q :=
  Proofs.safe_embed h

/-- Lift a supported thread built from local base actions, including infinite trees. -/
theorem thread_embed {B : S.Act → Prop} {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    (eqv : M.Equivariant) (w1 : NomSepAlg.W1 A W) (ha : ∀ a, B a → M.LocalAct a)
    (h : M.Thread B c P Q) :
    ((M.withGhost El).withTake El).Thread (TAct El M) (embed A W El c) P Q :=
  Proofs.thread_embed eqv w1 ha h

end SSA.RALockTranslation
