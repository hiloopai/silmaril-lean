module

public import Silmaril.SSA.Refinement.TypedEndpoints.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.TEqChoice.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlongPeak.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms

/-!
# A blocked action in the first segment

New proofs of **Neel Krishnaswami**'s obstruction in *ssa-v2*,
`notes/concurrent/refinement.md` §4.4 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
Use his scheduler and frame comparisons. Persistence extends blocking
at the owned state to every fitting frame.
-/

public section

namespace SSA.Refinement.TypedEndpoints.Proofs

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c d : Tree (thrSigF A F S).R X} {p : Part A W F}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]

variable (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  (hI0 : ∀ a w, M.step a w ≠ some ∅)

open Machine SepAlg

variable (flip : M.Sched) {a : S.Act} {x : X} {h : W}

private theorem blocked_in_frame (pers : M.PersAct a) (blocked : M.step a h = some ∅)
    {g w : W} (j : Join h g w) : M.step a w = some ∅ := by
  have defined : M.step a h ≠ none := by rw [blocked]; exact Option.some_ne_none _
  cases eq : M.step a w with
  | none => exact (pers.safe defined j eq).elim
  | some O =>
    congr 1
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro o mem
    obtain ⟨B, b, y, ⟨O', out, hm, sub, fresh⟩, avoid, _⟩ :=
      (LocalOutcomes.fresh_outcome eq o (supp a)).mp mem
    obtain ⟨v, jv⟩ := pers.frame defined j out hm sub avoid fresh
    obtain ⟨V, he, hv⟩ := pers.move defined j out hm sub avoid fresh jv (join_emp h)
      (join_emp v) (by simp [NomSepAlg.supp_emp])
    rw [Option.some.inj (he.symm.trans blocked)] at hv
    exact hv

include hW hE hI in
theorem blocked_agree (pers : M.PersAct a) (blocked : M.step a h = some ∅)
    (ha : supp a ⊆ s) (hx : supp x ⊆ s) (hh : supp h ⊆ s) :
    M.AgreeNom s (flip.oplus (Tree.node a fun _ => Tree.ret x) (Tree.ret x)) (Tree.ret x) h := by
  let ret : Tree S.R X := Tree.ret x
  let wait := Tree.node a fun _ => ret
  have sr : Supports (↑s : Set A) ret := Tree.supports_ret_iff.mpr ((supp_supports x).mono hx)
  have sw : Supports (↑s : Set A) wait := Tree.supports_node_const ((supp_supports a).mono ha) sr
  have sc := flip.supports_oplus sw sr
  -- Returns bounds completed paths. Here the left arm has no first step.
  have bound : M.Returns h x 1 wait h := by
    unfold wait
    rw [Tree.node_eq_op_bind]
    refine .op (fun _ => id) ?_
    intro g w B y w' v j st _
    obtain ⟨O, _, he, mem, _⟩ := st.node_inv
    rw [Option.some.inj (he.symm.trans (blocked_in_frame pers blocked j))] at mem
    exact mem.elim
  have lower := (bound.refNom hh hx).relHalf hE sr hh
  have idRet : M.RelHalf (fun _ x y _ => x = y) s ret ret h := RelHalf.ret (fun _ _ => rfl)
  apply agreeNom_iff.mpr
  constructor
  · apply RelHalf.refNom hI hW sc sr hh
    apply flip.relHalf_bind
    rintro b (rfl | rfl)
    · rw [flip.pick_l]; exact lower
    · rw [flip.pick_r]; exact idRet
  · apply RelHalf.refNom hI hW sr sc hh
    apply RelHalf.of_step_right _ idRet
    intro g w _
    have e := Tree.node_eq_op_bind flip.ch (flip.pick wait ret)
    have st := flip.step_node (flip.pick wait ret) (s := s) (by rw [e]; exact sc) (.inr rfl) w
    rwa [flip.pick_r, e] at st

end SSA.Refinement.TypedEndpoints.Proofs
