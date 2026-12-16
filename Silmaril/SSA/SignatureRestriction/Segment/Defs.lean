module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.Relabel.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Cut.Defs

/-! The exits of a first segment in Neel Krishnaswami's thread semantics. -/

@[expose] public section

namespace SSA.SignatureRestriction

open Nom

universe u

variable {𝔸 F X : Type u} [DecidableEq 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 X] {S U : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U}

/-- A return is unchanged. At a thread boundary relabel the entire suspended
tree, keeping the original finite set as a witness of support. -/
noncomputable def segmentEnd (hf : f.RetBij) : Tree.End 𝔸 F S X → Tree.End 𝔸 F U X
  | .inl x => .inl x
  | .inr t => .inr ⟨Tree.relabel f hf t.1, by
      obtain ⟨A, h⟩ := t.2
      exact ⟨A, Tree.relabel_supports h⟩⟩

end SSA.SignatureRestriction
