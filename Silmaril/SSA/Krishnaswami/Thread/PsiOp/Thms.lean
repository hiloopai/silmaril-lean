module

public import Silmaril.SSA.Krishnaswami.Thread.PsiDet.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRo.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Thms
public import Silmaril.SSA.Krishnaswami.Run.Op.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolWeak.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PsiOp

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiOp.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The predicates on segments, of one action (notes/concurrent/model.md 5.8, 5.12)

`Tree.op a` is the tree `a ▹ ret`.  The three predicates on segments hold of it when the step of
`a` is what the predicate says, from the part in every frame.

* `psiDet_op`: the step has one outcome.
* `psiRo_op`: the step has one outcome, with no name made, one result `b` and the state it
  started from.  Then `op a` agrees with `ret b` beside every environment (`agreeAlong_op_ret`):
  a run of `op a` is a run of `ret b` with one step that changes nothing (`AExits.op_ro`), and a
  run of `ret b` from a state whose frame fits the part has room for that step (`AExits.ret_op_ro`).
  The result is the same in every frame.
* `psiNb_op`: the step has an outcome, and the action keeps the frame (`PersAct`).  A run of `op a`
  beside an environment has done the action or not (`ARuns.of_op`).  If not, the frame of the state
  it has come to fits the part (`ARuns.fits`), so the action can be done there, and its result is
  joined with that frame.

Without the frame condition `psiNb_op` is false.  Let the states be the natural numbers with `+`,
and let the step of `a` at `w` be `{ (∗, 0) }`.  It has an outcome at every state.  Beside the
environment with one state, of frame `1`, and no move, `op a` from `0` has the run that does
nothing; it has no step, since `0` is not `h' + 1`; so it does not exit and does not diverge.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W}

/-! ## `Ψ_det` -/

/-- `Ψ_det` of one action: from the part in every frame its step has one outcome. -/
theorem psiDet_op {a : S.Act} {h : W} (D : Finset 𝔸)
    (H : ∀ g w, Join h g w → ∃ o, M.step a w = some {o}) :
    M.psiDet (S.R a) D (Tree.op a) h :=
  psiDet_iff.2 fun g w hj => by
    obtain ⟨o, ho⟩ := H g w hj
    exact oneOut_op ho

/-! ## `Ψ_ro` -/

/-- A step, in a frame, of an action whose one outcome there is its result `b` and the state:
it makes no name, it goes to `ret b`, and the part is the same after it. -/
theorem step_op_ro {a : S.Act} {h g w w' h' : W} {b : S.R a} {B : Finset 𝔸}
    {c' : Tree S.R (S.R a)} (H : M.step a w = some {Res.mk ∅ (b, w)}) (hj : Join h g w)
    (hs : M.Step (Tree.op a) w B c' w') (hj' : Join h' g w') :
    B = ∅ ∧ c' = Tree.ret b ∧ h' = h ∧ w' = w :=
  proof_step_op_ro H hj hs hj'

section Along

variable {E : Env 𝔸 W}

/-- A run to an exit of an action that leaves the state, with one result `b`: it exits at `b`
with its part, it makes no name, and without its step it is a run of `ret b`. -/
theorem AExits.op_ro {a : S.Act} {b : S.R a} {D : Finset 𝔸} {c : Tree S.R (S.R a)} {h h' : W}
    {q q'' : E.Q} {B N : Finset 𝔸} {x : S.R a} (e : M.AExits E D c h q B N x h' q'') :
    c = Tree.op a → (∀ g w, Join h g w → M.step a w = some {Res.mk ∅ (b, w)}) →
      B = ∅ ∧ x = b ∧ h' = h ∧ M.AExits E D (Tree.ret b) h q ∅ N b h q'' :=
  AExits.proof_op_ro e

/-- A run of `ret b`, from a state whose frame fits the part: with the step of the action
first, it is a run of the action. -/
theorem AExits.ret_op_ro {a : S.Act} {b : S.R a} {D : Finset 𝔸} {h w : W} {q q'' : E.Q}
    {N : Finset 𝔸} (H : M.step a w = some {Res.mk ∅ (b, w)}) (hj : Join h (E.frame q) w)
    (e : M.AExits E D (Tree.ret b : Tree S.R (S.R a)) h q ∅ N b h q'') :
    M.AExits E D (Tree.op a) h q ∅ N b h q'' :=
  AExits.proof_ret_op_ro H hj e

end Along

open Classical in
/-- The runs of an action that leaves the state and has one result `b` are runs of `ret b`: its
step is no step of `ret b`. -/
theorem asys_op_ro {E : Env 𝔸 W} {a : S.Act} {h : W} {b : S.R a}
    (H : ∀ g w, Join h g w → M.step a w = some {Res.mk ∅ (b, w)}) :
    Sys.WSim (M.asys E) (M.asys E) (fun (u v : Finset 𝔸 × Tree S.R (S.R a) × W × E.Q) =>
      u.2.2.1 = h ∧ (u.2.1 = Tree.op a ∨ u.2.1 = Tree.ret b) ∧
        v = (u.1, Tree.ret b, h, u.2.2.2))
      (fun u => if u.2.1 = Tree.op a then 1 else 0) :=
  proof_asys_op_ro H

/-- An action that leaves the state and has one result `b` does not diverge at a state. -/
theorem ADiv.not_op_ro {E : Env 𝔸 W} {a : S.Act} {h : W} {b : S.R a}
    (H : ∀ g w, Join h g w → M.step a w = some {Res.mk ∅ (b, w)}) {D : Finset 𝔸} {q : E.Q} :
    ¬ M.ADiv E D (Tree.op a) h q :=
  ADiv.proof_not_op_ro H

/-- An action that leaves the state and has one result `b`, in every frame, agrees with `ret b`
beside every environment. -/
theorem agreeAlong_op_ret {a : S.Act} {h : W} {b : S.R a}
    (H : ∀ g w, Join h g w → M.step a w = some {Res.mk ∅ (b, w)}) :
    M.AgreeAlong (Tree.op a) (Tree.ret b) h :=
  proof_agreeAlong_op_ret H

/-- `Ψ_ro` of one action: from the part in every frame, its step has one outcome, which is the
result `b` and the state, with no name made.  The result is the same in every frame. -/
theorem psiRo_op {a : S.Act} {h : W} {b : S.R a} (D : Finset 𝔸)
    (H : ∀ g w, Join h g w → M.step a w = some {Res.mk ∅ (b, w)}) :
    M.psiRo (S.R a) D (Tree.op a) h :=
  proof_psiRo_op D H

/-! ## `Ψ_nb` -/

/-- A run of one action to a configuration: the action has not been done, and the part is
the same, or it has been done. -/
theorem ARuns.of_op {a : S.Act} {E : Env 𝔸 W} {D : Finset 𝔸} {c c' : Tree S.R (S.R a)}
    {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') :
    c = Tree.op a → (c' = Tree.op a ∧ h' = h ∧ B = ∅) ∨ ∃ b, c' = Tree.ret b :=
  ARuns.proof_of_op r

/-- An action that keeps the frame, and whose step has an outcome in every frame of the state,
is not blocked there: where a run beside an environment has not done the action, the frame
fits the state, the action can be done, and its result is joined with the frame. -/
theorem nbAt_op {a : S.Act} {w : W} (hP : M.PersAct a) (D : Finset 𝔸)
    (H : ∀ g w', Join w g w' → ∃ O, M.step a w' = some O ∧ O ≠ ∅) :
    M.NbAt D (Tree.op a) w :=
  proof_nbAt_op hP D H

/-- `Ψ_nb` of one action that keeps the frame: from the part in every frame its step has an
outcome. -/
theorem psiNb_op {a : S.Act} {h : W} (hP : M.PersAct a) (D : Finset 𝔸)
    (H : ∀ g w, Join h g w → ∃ O, M.step a w = some O ∧ O ≠ ∅) :
    M.psiNb (S.R a) D (Tree.op a) h :=
  proof_psiNb_op hP D H

end Machine

end SSA
