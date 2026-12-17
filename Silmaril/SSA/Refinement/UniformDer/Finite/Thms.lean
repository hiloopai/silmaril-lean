module

public import Silmaril.SSA.Refinement.UniformDer.Finite.Defs
import Silmaril.Proofs.SSA.Refinement.UniformDer.Finite

/-!
# The remaining two directions of outer uniformity

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

/-- Naturality moves the common exit inside feedback. -/
theorem round_loop (γ : I.env Γ) (x : I.lab m) :
    (CTm.fix s t).den γ x = Tree.dagger ((withExit s t).den γ) x := Proofs.round_loop γ x

/-- The typed square and typings give the tree-level invariants and
both one-round orders with the actual exit built in. -/
theorem withExit_square (hs : CValidLab L s K)
    (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
    (hh : CValidLab M' h M) (eq : Square (EqSem.pool T he hi hw hl) K M M' t t' h)
    (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m')
    (map : ∀ x, h.den γ x = Tree.ret (τ x)) (mapSupp : FunSupports (↑(supp (𝔸 := A) γ) : Set A) τ) :
    let J := Machine.namesPost (postD M γ o)
    let J' := Machine.namesPost (postD M' γ o)
    let c := (withExit s t).den γ
    let c' := (withExit s t').den γ
    UnifHypRev I.Mt T.sem J J' (supp γ) c c' τ ∧
      ∀ U y p, supp γ ⊆ U → Supports (↑U : Set A) (Tree.ret y : T.Tr (I.lab m)) →
        (y, p) ∈ J U → EquivRev I.Mt T.sem U (Tree.bind (c y) (Tree.rmap τ)) (c' (τ y)) p :=
  Proofs.withExit_square he hi hw hl hs ht ht' hh eq γ o τ map mapSupp

/-- All finite observations transfer to the projected loop, and
all four observations transfer back. This includes the common exit. -/
theorem feedback_partial (pure : h.Pure) (hs : CValidLab L s K)
    (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
    (hh : CValidLab M' h M) (eq : Square (EqSem.pool T he hi hw hl) K M M' t t' h)
    (γ : I.env Γ) (x : I.lab m) (q : LPart A W T.Fml) (had : q ∈ M.at γ x)
    (D : Finset A) (env : supp γ ∪ supp x ⊆ D) (part : supp q.1 ⊆ D) :
    let u := (CTm.fix s t).den γ x
    let v := (h.ssubst (.fix s t')).den γ x
    Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D u v q.1 ∧ Pool.LeRev I.Mt T.sem D v u q.1 :=
  Proofs.feedback_partial he hi hw hl pure hs ht ht' hh eq γ x q had D env part

/-- Exactly the forward divergence and infinite observer traces remain to prove.
This equivalence is for the four-observation calculus, without a deadlock test. -/
theorem feedback_iff_infinite (pure : h.Pure) (hs : CValidLab L s K)
    (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
    (hh : CValidLab M' h M) (eq : Square (EqSem.pool T he hi hw hl) K M M' t t' h) :
    CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      ∀ γ x, ∀ q ∈ M.at γ x, ∀ D : Finset A, supp γ ∪ supp x ⊆ D → supp q.1 ⊆ D →
        Pool.ShowsInfS I.Mt T.sem (fun _ => ∅) D
          ((CTm.fix s t).den γ x) ((h.ssubst (.fix s t')).den γ x) q.1 :=
  Proofs.feedback_iff_infinite he hi hw hl pure hs ht ht' hh eq

end SSA.Designated.Ref.UniformDer
