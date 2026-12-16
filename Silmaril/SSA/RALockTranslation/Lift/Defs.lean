module

public import Silmaril.SSA.RARawTriples.Thms

/-! Whole-tree inclusion in Neel Krishnaswami's local thread machine.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom Machine SepAlg

variable {A W X Srt : Type} {S : ActSig.{0}} {El : Srt → Type}
  [DecidableEq A] [Infinite A] [∀ s, Nominal A (El s)] [NomSepAlg A W]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} [Nominal A X]

/-- Ordinary operations, ghost operations, and unrestricted take (§8.7). -/
abbrev threadSig (A : Type) (S : ActSig.{0}) {Srt : Type} (El : Srt → Type)
    (W : Type) [∀ s, Nominal A (El s)] [NomSepAlg A W] :=
  takeSig A (ghostSig A S El W) El W

variable (A W El) in
/-- Embed a base action without changing its arguments or replies. -/
def baseAct (a : S.Act) : (threadSig A S El W).Act := ⟨.inl (.inl a.kind), a.arg⟩

variable (A W El) in
/-- Relabel an entire memory tree, without adding any ghost steps. -/
noncomputable def embed (c : Tree S.R X) : Tree (threadSig A S El W).R X :=
  Tree.mapSig (R := S.R) (baseAct A W El) (fun _ => Equiv.refl _) c

end SSA.RALockTranslation
