module

public import Silmaril.SSA.KrishnaswamiUnifPrefix.Thread.PoolLate.Defs
import Silmaril.Proofs.SSA.KrishnaswamiUnifPrefix.Thread.PoolLate

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLate.lean
   Revision dc3d317947fdbd82d63c40be66322a379f4c297c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA
open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- The part after a node of the environment has the names of the part before and of the label. -/
theorem EAct.supp_part (hW : NomSepAlg.W1 𝔸 W) {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml}
    {l : Lbl 𝔸 W Fml} (h : EAct sem T g l T' g') : supp g' ⊆ supp g ∪ l.names :=
  EAct.proof_supp_part hW h

/-- **The part after a move that is not quiet has the names of the part before and of the label.**  At
a quiet label the state of the model of the part after is free, and no set of names has it. -/
theorem MvOk.supp_part [Nominal 𝔸 X] (hW : NomSepAlg.W1 𝔸 W) {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (h : MvOk sem g l g') (hl : l ≠ .quiet) :
    supp g' ⊆ supp g ∪ l.names :=
  MvOk.proof_supp_part hW h hl

/-- A support of the part before and of the label supports the part after a move that is not
quiet. -/
theorem MvOk.supports [Nominal 𝔸 X] (hW : NomSepAlg.W1 𝔸 W) {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (h : MvOk sem g l g') (hl : l ≠ .quiet) {s : Finset 𝔸}
    (hg : Supports (↑s : Set 𝔸) g) (hs : Supports (↑s : Set 𝔸) l) : Supports (↑s : Set 𝔸) g' :=
  MvOk.proof_supports hW h hl hg hs

/-- **An environment with bindings has names**, if `E` has, the permutations that fix them keep `Bd`, and
a binding is at a label that is not quiet, to a state that has the names of the state bound and those
that the label gives. -/
theorem Env.Named.late [Nominal 𝔸 X] (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Bd : E.Q → MvLbl 𝔸 W Fml X → E.Q → Prop} (hN : E.Named G)
    (hBd : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ x l y, Bd x l y → Bd (π • x) (π • l) (π • y))
    (hBd' : ∀ x l y, Bd x l y → l ≠ .quiet ∧ ∀ s : Finset 𝔸, G ⊆ s →
      Supports (↑s : Set 𝔸) x → Supports (↑(s ∪ l.given) : Set 𝔸) y) :
    (Env.late sem E Bd).Named G :=
  Env.Named.proof_late hW hsem hN hBd hBd'

/-- An environment with bindings is confined, if `E` is, a binding is at a label that names no name of
`wt`, and it makes `wt` no larger.  At a middle state `wt` is that of the state after. -/
theorem Env.Conf.late [Nominal 𝔸 X] {E : SSA.Pool.Env 𝔸 W Fml X} {wt : E.Q → Finset 𝔸}
    {Bd : E.Q → MvLbl 𝔸 W Fml X → E.Q → Prop} (hC : E.Conf wt)
    (hBd : ∀ x l y, Bd x l y → Disjoint l.names (wt x) ∧ wt y ⊆ wt x) :
    (Env.late sem E Bd).Conf (Sum.elim wt fun x => wt x.1) :=
  Env.Conf.proof_late hC hBd

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

/-- **Confinement.**  Beside an environment that is confined to `wt`, from a state whose names are
known and whose pool has no fault: if the names of `wt` are known, and a set of names known that has
no name of `wt` supports the pool, then so it is after a run.  So the pool has a name of `wt` of the
state of the environment neither in a tree, nor in a part, nor in the table, nor in the outbox. -/
theorem reach_conf (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    {wt : E.Q → Finset 𝔸} (hC : E.Conf wt)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u')
    (hK : Known E u.1 u.2.1 u.2.2) (hS : Sound M sem E u) (hU : wt u.2.2 ⊆ u.1)
    {s : Finset 𝔸} (hsD : s ⊆ u.1) (hσ : Supports (↑s : Set 𝔸) u.2.1)
    (hs : Disjoint s (wt u.2.2)) :
    wt u'.2.2 ⊆ u'.1 ∧ ∃ s' : Finset 𝔸, s' ⊆ u'.1 ∧ Supports (↑s' : Set 𝔸) u'.2.1 ∧
      Disjoint s' (wt u'.2.2) :=
  proof_reach_conf hW hI hM hC hr hK hS hU hsD hσ hs

/-- Beside an environment that is confined to `wt`, after such a run, a move of the environment takes
from the pool no part, and no result, with a name of `wt`. -/
theorem reach_conf_given (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    {wt : E.Q → Finset 𝔸} (hC : E.Conf wt)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u')
    (hK : Known E u.1 u.2.1 u.2.2) (hS : Sound M sem E u) (hU : wt u.2.2 ⊆ u.1)
    {s : Finset 𝔸} (hsD : s ⊆ u.1) (hσ : Supports (↑s : Set 𝔸) u.2.1)
    (hs : Disjoint s (wt u.2.2)) {l : MvLbl 𝔸 W Fml X} {σ'' : Cfg 𝔸 S W Fml X}
    {g g' : Part 𝔸 W Fml} (hmv : Move sem u'.2.1 g l σ'' g') :
    Disjoint l.given (wt u'.2.2) :=
  proof_reach_conf_given hW hI hM hC hr hK hS hU hsD hσ hs hmv

end SC.Pool

end SSA

namespace SSA.Pool.EAct
export _root_.SSA.SC.Pool.EAct (supp_part)
end SSA.Pool.EAct

namespace SSA.Pool.MvOk
export _root_.SSA.SC.Pool.MvOk (supp_part supports)
end SSA.Pool.MvOk

namespace SSA.Pool.Env.Named
export _root_.SSA.SC.Pool.Env.Named (late)
end SSA.Pool.Env.Named
