module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidInv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolLaws.Thread.PoolValidInv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidInv.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}
  {Post Post' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {t : 𝔸} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

/-- **A tree that is valid on runs gives (R) of each start.** -/
theorem ValidRuns.valid (hW : NomSepAlg.W1 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] {D D₁ : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {q : E.Q} {T : Tbl 𝔸 W Fml}
    {o : Option Fml} (hv : ValidRuns M sem Post Sp D c p) (hD : D ⊆ D₁)
    (hK : Start E D₁ T t p o q) (hSp : StopOk sem Sp o)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) :
    Valid M sem E Post Sp t (D₁, Cfg.one T t c p o, q) :=
  ValidRuns.proof_valid hW hv hD hK hSp hF

/-- **Valid on runs is (R) of each start**, with the support of the tree. -/
theorem validRuns_iff_valid (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} :
    ValidRuns M sem Post Sp D c p ↔ Supports (↑D : Set 𝔸) c ∧
      ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
        (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ → Start E D₁ T t p o q → StopOk sem Sp o →
        Fits sem (Cfg.one T t c p o) (E.part q) →
        Valid M sem E Post Sp t (D₁, Cfg.one T t c p o, q) :=
  ⟨fun hv => ⟨hv.sup, fun _ _ _ _ _ _ _ hD hK hSp hF => hv.valid hW hD hK hSp hF⟩,
    fun h => ⟨h.1, fun _ _ _ _ _ _ _ hD hK hSp hF _ _ _ hr =>
      (h.2 _ _ _ _ _ _ hD hK hSp hF).okAt hr⟩⟩

end Pool

end SSA
