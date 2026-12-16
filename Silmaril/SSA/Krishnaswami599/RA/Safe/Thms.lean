module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Safe.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Safe.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] (MR : Machine 𝔸 (S.withView 𝔸) Mem) {Fml : Type} [Nominal 𝔸 Fml]
  (semR : RSem 𝔸 Mem Fml) {X : Type} [Nominal 𝔸 X]

variable {MR semR}

/-! ## More names known, and weaker postconditions -/

section Weaken

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

/-- One unfolding with more names known and weaker postconditions, for a relation `r` between the
names known before and after, as in `RSafeD.rel`: its proof, cut at the unfolding. -/
theorem RSafeDF.rel_map599 {R R' : RSafeRel 𝔸 S Mem Fml X}
    (r : Finset 𝔸 → Finset 𝔸 → Prop) (hsub : ∀ D₁ D₂, r D₁ D₂ → D₁ ⊆ D₂)
    (hun : ∀ D₁ D₂ s, r D₁ D₂ → r (D₁ ∪ s) (D₂ ∪ s))
    (hins : ∀ D₁ D₂ a, r D₁ D₂ → r (insert a D₁) (insert a D₂))
    (hF : RSafeDF MR semR R Q Sp D V c p) (hD : r D D') (hQ : Q D ⊆ Q' D')
    (hSp : Sp D ⊆ Sp' D')
    (hmain : ∀ D₁ D₂ V' c' p', r D₁ D₂ → R Q Sp D₁ V' c' p' → R' Q' Sp' D₂ V' c' p')
    (hchild : ∀ (Qf : Fml) D₁ D₂ V' c' p', r D₁ D₂ →
      R (fun _ => ∅) (stopPost semR Qf) D₁ V' c' p' →
      R' (fun _ => ∅) (stopPost semR Qf) D₂ V' c' p') :
    RSafeDF MR semR R' Q' Sp' D' V c p :=
  RSafeDF.rel_map r hsub hun hins hF hD hQ hSp hmain hchild

end Weaken

end RAV

end SSA
