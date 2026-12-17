module

public import Silmaril.SSA.LoopConversion.Backup.Rule
public import Silmaril.SSA.LoopConversion.Cuts.Defs
public import Silmaril.SSA.Refinement.UniformSwap.Branching.Thms

import Silmaril.Proofs.SSA.LoopConversion.Backup

/-! Exact test for feedback when the conversion may erase a private name. -/

public section
namespace SSA.LoopConversion.Labels
open Nom Designated.SC Designated.Ref
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' z : S.LTy}

variable {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'} {Z : LTyR T.parts Γ z}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}
  {a : CTm T Γ ξ z (.lab m)} {r : CTm T Γ ξ m (.lab z)} {π : CTm T Γ ξ m' (.lab z)}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ b, I.mach.LocalAct b)

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (va : CValidLab Z a J) (vr : CValidLab J r Z)
  (trip : CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) J (a.ssubst r) .stoup J)
  (proj : CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) J' (r.ssubst h) π Z)
  (pure : π.Pure) (sq : UniformDer.Square (PoolOrders.SC.EqSem.pool T he hi hw hl) K J J' t u h)

include he hi hw hl ve vt vu vh va vr trip proj pure

/-- Converted to original on all five tests. Only this direction of the
round comparison is required. The projection can forget names. -/
theorem backup_forward_of_le (cmp : Ordered J (h.ssubst u) (t.ssubst (edge h))) :
    Ordered J (h.ssubst (.fix e u)) (.fix e t) :=
  Proofs.backup_forward_of_le he hw ve vt vu vh va vr hi hl trip proj pure cmp

/-- Original to converted on all five tests, from this direction of the
round comparison and retention of the auxiliary input names. -/
theorem backup_backward_of_le (cmp : Ordered J (t.ssubst (edge h)) (h.ssubst u)) (names : π.KeepsNames Z) :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) :=
  Proofs.backup_backward_of_le he hw ve vt vu vh va vr hi hl trip proj pure cmp names

include sq

/-- From the full round equation, every converted observation is possible
in the original loop. The projection need not preserve names. -/
theorem backup_forward : Ordered J (h.ssubst (.fix e u)) (.fix e t) :=
  Proofs.backup_forward he hw ve vt vu vh va vr hi hl trip proj pure sq

/-- An auxiliary input isolating a forgotten private name is the exact
obstruction to the original equation. The test uses only the original body. -/
theorem backup_iff_no_isolation :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L (.fix e t) (h.ssubst (.fix e u)) J ↔
      ¬ UniformSwap.IsolatedInput Z (.fix e ((r.ssubst t).ssubst (edge a))) π :=
  Proofs.backup_iff_no_isolation he hw ve vt vu vh va vr hi hl trip proj pure sq

/-- With finite internal branching up to renaming, only isolation by
infinitely many marked moves remains. Observer branching is unrestricted. -/
theorem backup_iff_no_marked (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m')) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L (.fix e t) (h.ssubst (.fix e u)) J ↔
      ∀ γ x q y b, q ∈ Z.at γ x → π.den γ x = Tree.ret y →
        b ∈ supp x → b ∉ supp γ ∪ supp y ∪ supp q.1 →
        ¬ Pool.UniformSwap.Signal.marked.isolates I.Mt T.sem
          ((CTm.fix e ((r.ssubst t).ssubst (edge a))).den γ) (supp γ) x q.1 b :=
  Proofs.backup_iff_no_marked he hw ve vt vu vh va vr hi hl trip proj pure sq hf

end SSA.LoopConversion.Labels
