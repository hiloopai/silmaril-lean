module

public import Silmaril.SSA.MixedSafety.Family.Defs
public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.RelabelSound.Defs
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.SafeNames.Defs
import Silmaril.Proofs.SSA.MixedSafety.Family

public section
namespace Silmaril.SSA.MixedSafety

open _root_.SSA SSA.RAV SSA.Nom SSA.SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M F I : Type} [NomSepAlg 𝔸 M] [Nominal 𝔸 F]
  (El : I → Type) [∀ i, Nominal 𝔸 (El i)] (W : Type) [NomSepAlg 𝔸 W]

theorem ghostFamily_equiv {E : XFam 𝔸 S M F} (h : E.Equiv) :
    (ghostFamily El W E).Equiv :=
  Proofs.SSA.MixedSafety.ghostFamily_equiv El W h

omit [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem ghostFamily_names {E : XFam 𝔸 S M F} (h : E.Names) :
    (ghostFamily El W E).Names :=
  Proofs.SSA.MixedSafety.ghostFamily_names El W h

theorem ghostFamily_forget {E : XFam 𝔸 S M F} (h : E.Forget) :
    (ghostFamily El W E).Forget :=
  Proofs.SSA.MixedSafety.ghostFamily_forget El W h

/-- Restriction of the extended clauses along the inclusion loses nothing. -/
theorem pull_ghostFamily (E : XFam 𝔸 S M F) :
    pullFamily (ghostIncl 𝔸 S El W) (ghostFamily El W E) = E := by
  funext k
  change ((E k).map (liftClause El W)).map _ = E k
  cases E k <;> rfl

variable {X : Type} [Nominal 𝔸 X] {N : Machine 𝔸 (S.withView 𝔸) M}
  {sem : RSem 𝔸 M F} {E : XFam 𝔸 S M F}
  {Q : RPostQ 𝔸 M F X} {Z : RPostS 𝔸 M F} {D : Finset 𝔸}
  {V : RA.View 𝔸} {p : Part 𝔸 M F} {k : S.Kind} {v : S.Arg k}
  {d : S.Ret k → SSA.Tree (thrSigF 𝔸 F S).R X}

/-- The ordinary clause in the extended relation. This includes ghost
nodes and leaves the continuation free to execute atomic instructions. -/
theorem base_iff (hk : E k = none) :
    RSafeX N sem E Q Z D V (SSA.Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 F S).Act) d) p ↔
      Supports (↑D : Set 𝔸) (SSA.Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 F S).Act) d : SSA.Tree (thrSigF 𝔸 F S).R X) ∧
      supp (𝔸 := 𝔸) V ⊆ D ∧
      ∀ g m, Join p.1 g m → N.step ⟨k, (v, V)⟩ m ≠ none ∧
        ∀ B b V' m', N.ActStep ⟨k, (v, V)⟩ m B (b, V') m' → Disjoint B D →
          ∃ t, Join t g m' ∧
            RSafeX N sem E Q Z (D ∪ supp m ∪ supp (((b, V'), m') : (S.Ret k × RA.View 𝔸) × M))
              V' (d b) (t, p.2) :=
  Proofs.SSA.MixedSafety.base_iff hk

end Silmaril.SSA.MixedSafety
