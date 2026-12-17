module

public import Silmaril.SSA.ScriptOffers.Batch.Thms
import Silmaril.Proofs.SSA.ScriptOffers.Landing

/-! Reattach the post-cut target children to a source parent. -/

public section

namespace SSA.Designated.SC.Std.ScriptOffers

open Nom Pool SepAlg ScriptLimit _root_.SSA.ScriptOffers
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

variable {v : Site E X} {w : Query v Z} {a : Reply w d τ} (k : Cut a)
  {σ : Cfg A (model A).sig (Heap A) (thr A).Fml Y}

/-- Every static landing has the knowledge and fit provided by
the actual reachable one. -/
theorem landing_known (e : Entry sc J d τ v) (hd : FunSupports (↑sc : Set A) d)
    (h : a.landing k.pos k.peers k.image k.part k.token σ) :
    Known E (a.cores (k.pos+1)).1 σ k.peers.2.2 ∧ Fits (thr A).sem σ (E.part k.peers.2.2) :=
  Proofs.landing_known k e hd h

omit [Nominal A X] in
/-- Undo the projected collection and switch only the parent.
The selected children still have the target continuation. -/
theorem reattach (h : a.landing k.pos k.peers k.image k.part k.token σ)
    (fit : Fits (thr A).sem σ (E.part k.peers.2.2))
    (ids : (a.cores (k.pos+1)).2.pool.dom ∪ (a.cores (k.pos+1)).2.out.dom ⊆ (a.cores (k.pos+1)).1)
    (side : Peers E) (u : (thr A).Tr Y) (state : side.2.2 = k.peers.2.2)
    (peer : side.1 = (k.peers.1.setThr v.root u k.part).putTok v.root k.token)
    (join : BigJoin (side.1.part (E.part side.2.2)) side.1.slots side.2.1)
    (peers : side.1.pool.dom ∪ side.1.out.dom ⊆ (a.cores (k.pos+1)).1) :
    BRel (thr A).sem E (Tree.go d) ((a.cores (k.pos+1)).withEnv side)
      ((a.cores (k.pos+1)).1, σ.setThr v.root u k.part, k.peers.2.2) :=
  Proofs.reattach k h fit ids side u state peer join peers

omit [Nominal A X] in
/-- A live selected child occurs in the landing and in every
replacement of the parent. Its part and optional token are the
reply's, and its tree is bound to the target continuation. -/
theorem landing_child (h : a.landing k.pos k.peers k.image k.part k.token σ)
    {s : A} {child : (thr A).Tr (Y ⊕ Z)} {p : Owned A}
    (live : (a.cores (k.pos+1)).2.pool.val s = some (child, p)) :
    s ≠ v.root ∧ σ.pool.val s = some (Tree.bind child (Tree.go d), p) ∧
      σ.tok.val s = (a.cores (k.pos+1)).2.tok.val s :=
  Proofs.landing_child k h live

end SSA.Designated.SC.Std.ScriptOffers
