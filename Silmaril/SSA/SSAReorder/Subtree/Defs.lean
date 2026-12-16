module

public import Silmaril.SSA.Krishnaswami.Ord.RegRel.Thms

/-! Syntactic content of Neel Krishnaswami's (H3), §4.3. -/

@[expose] public section

namespace SSA.Ord

/-- Strict levels that differ only by the order of children at each node.
One common block and variable renaming generates both instruction lists.
The bijection changes the terminator's labels and the labels available
recursively to each matched pair of children. -/
inductive SiblingPerm {S : Sig} : {Γ K : Ctx S} → Rgn S Γ K → Rgn S Γ K → Prop where
  | level {Γ Γ' K Δ J C C' : Ctx S} (b : Blk S Γ' Δ J) (ρ : Ren Γ' Γ)
      (π : Ren C C') (τ : Ren C' C)
      (left : ∀ ⦃A : S.Ty⦄ (x : Var C A), τ (π x) = x)
      (right : ∀ ⦃A : S.Ty⦄ (y : Var C' A), π (τ y) = y)
      (κ : Ren J (C ++ K)) (κ' : Ren J (C' ++ K))
      (jump : κ' = κ.comp (Ren.appMap K π))
      (w : Blocks S (ext Γ Δ) K C) (w' : Blocks S (ext Γ Δ) K C')
      (kids : ∀ ⦃A : S.Ty⦄ (y : Var C' A),
        SiblingPerm ((w (τ y)).lren (Ren.appMap K π)) (w' y)) :
      SiblingPerm (lvl b ρ C κ w) (lvl b ρ C' κ' w')

end SSA.Ord
