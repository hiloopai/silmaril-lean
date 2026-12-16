module

public import Silmaril.SSA.ThreadLaws.Defs
public import Silmaril.SSA.ThreadLaws.ForkJoin.Thms
import Silmaril.Proofs.SSA.ThreadLaws.Scope
import Silmaril.SSA.Krishnaswami.Conc.Thread.Thms

/-!
# Connecting the path condition to scoped trees and the pinned thread model

Neel Krishnaswami, *SSA v2*, `lean/SSA/Conc/ChildStops.lean` and
`lean/SSA/Thread/PoolLawGoals.lean` at `d313f96b7fd926454ca15d676f23000fc438d9ce`.
The typed proof here factors through `Scoped`. The comparison with `Scoped`
and the check on the nested counterexample are new.
-/

public section

namespace SSA.Pool.ThreadLaws

open Silmaril.SSA.ThreadLaws

variable {𝔸 Fml X : Type} {S : ActSig}

theorem noRet_stopT : Tree.NoRet (Tree.stopT : Tree (thrSigF 𝔸 Fml S).R X) := by
  rw [Tree.stopT_eq]
  exact Tree.noRet_node fun e : PEmpty => e.elim

theorem scoped_childStops {c : Tree (thrSigF 𝔸 Fml S).R X} (hc : Scoped c) :
    Tree.ChildStops c := by
  induction hc with
  | bot => exact Tree.stops_bot
  | ret x => exact Tree.childStops_ret x
  | node hf _ _ ih => exact Tree.childStops_node hf ih
  | fork P Q d _ ih =>
    exact Tree.childStops_fork ih (Tree.noRet_bind d fun _ => noRet_stopT)
  | bind _ _ he hk => exact he.bind hk
  | loop _ y ih => exact Tree.childStops_dagger ih y

theorem stop_not_scoped : ¬ Scoped (Tree.stopT : Tree (thrSigF 𝔸 Fml S).R X) := by
  intro h
  have hf := scoped_form h
  generalize eq : Tree.stopT = c at hf
  rw [Tree.stopT_eq] at eq
  cases hf with
  | bot => exact Tree.bot_ne_node _ _ eq.symm
  | ret x => exact Tree.ret_ne_node _ _ _ eq.symm
  | node _ hn _ => exact hn (congrArg (·.kind) (Tree.node_act_inj eq.symm))
  | fork => cases Tree.node_act_inj eq

theorem nested_not_childStops : ¬ Tree.ChildStops Nested.nestedBody :=
  fun h => (Tree.ChildStops.child h).ne_ret () rfl

end SSA.Pool.ThreadLaws

namespace SSA.Ref.ThreadLaws

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

theorem den_stops {Γ : Ctx S} {l : S.LTy} {m : S.CTy} (t : CTm T Γ l m) (γ : I.env Γ) :
    CSemStops T l m (t.den γ) := by
  cases m with
  | reg => exact Pool.ThreadLaws.scoped_childStops (scoped_region t γ)
  | lab k => exact fun x => Pool.ThreadLaws.scoped_childStops (scoped_label t γ x)

/-- Krishnaswami's `poolLaw_forkJoin` with no nominal instance on the discarded result. -/
theorem join_childStops (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {X Z : Type} [Nominal 𝔸 X] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X) (hc : Tree.ChildStops c) :
    PoolEqT T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r) := by
  intro D p _ hs hs'
  have eq : forkT T P Q c (fun a => joinT T a r) =
      Tree.node (⟨.inr .fork, (P, Q)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        (Pool.fjK (fun e : PEmpty => e.elim) c r) := by
    unfold forkT
    rw [Tree.stopT_eq]
  rw [eq] at hs ⊢
  exact Pool.EquivS.fork_join hW (Model.mt_equivariant hE) T.sem_smul hc hs hs'

end SSA.Ref.ThreadLaws
