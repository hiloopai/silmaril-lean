module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run.Example.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Thms

/-! # Regression: soundness at the repeating and silently divergent loops

- `poll_abortEquiv_pending`: any LetIter program abort-equivalent to the
  compiled `pollG` loop has, under every choice primitive, every history of
  `k` replies `inl ()` followed by a pending `poll ()`.
- `poll_not_abortEquiv_ret`, `spin_not_abortEquiv_ret`: neither the compiled
  `pollG` loop (it has a pending call) nor the compiled `spinG` loop (silent
  divergence, no observation) is abort-equivalent to returning `inl ()`
  immediately. These separations follow from soundness alone.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RunExample

open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (Choice CCall CVal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (obs encEnv TObs)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open LetIter.LocallyNameless (AbortEquiv)

local notation "RT" => Silmaril.Elgot.ITree.Tree (LambdaSSA.Semantics.Interaction.Event PollOp
  (LetCase.Structural.Finite.Stop.PureAtom.RawChoice.RAtom Unit PollOp))
  (Silmaril.Isotope.Value (LetCase.Structural.Finite.Stop.PureAtom.RawChoice.RAtom Unit PollOp))
local notation "X" => (Ty.coprod Ty.unit Ty.empty : Ty Unit)

/-- The environment of the captured `x = ()`. -/
abbrev ρx : BoundEnv (CVal Unit PollOp) (BoundCtx.nil.snoc Ty.unit) :=
  BoundEnv.snoc (fun i => i.elim0) (PUnit.unit : CVal Unit PollOp Ty.unit)

/-- Return `inl ()` at once. -/
abbrev retD {n : Nat} {β : BoundCtx (Ty Unit) n} :
    IDer PollOp (Ctx.nil : Ctx Empty (Ty Unit)) β (.inl .unit : ITm Empty PollOp n) X :=
  .inl .unit

theorem poll_abortEquiv_pending (ch : Choice Unit PollOp) {t : ITm Empty PollOp 1}
    (dt : IDer PollOp (Ctx.nil : Ctx Empty (Ty Unit)) (BoundCtx.nil.snoc Ty.unit) t X)
    (h : AbortEquiv false (Ctx.nil : Ctx Empty (Ty Unit)) (BoundCtx.nil.snoc Ty.unit) (graphTm pollG rowU) t X)
    (ρ : BoundEnv (CVal Unit PollOp) (BoundCtx.nil.snoc Ty.unit)) (k : Nat) :
    (Except.error (⟨.poll, ()⟩ : CCall Unit PollOp), (FreeMonoid.of evInl) ^ k) ∈
      obs X (runTm (LetCase.Structural.Finite.Stop.PureAtom.RawChoice.choicePrimitive false ch) (encEnv ρ) t) := by
  have e : obs X (runTm (LetCase.Structural.Finite.Stop.PureAtom.RawChoice.choicePrimitive false ch) (encEnv ρ)
        (graphTm pollG rowU)) =
      obs X (runTm (LetCase.Structural.Finite.Stop.PureAtom.RawChoice.choicePrimitive false ch) (encEnv ρ) t) :=
    obs_eq_of_abortEquiv (choiceTotal_false ch) pollW.graphD dt h ρ
  rw [← e]
  exact poll_pending ch _ rfl k

theorem poll_not_abortEquiv_ret :
    ¬ AbortEquiv false (Ctx.nil : Ctx Empty (Ty Unit)) (BoundCtx.nil.snoc Ty.unit) (graphTm pollG rowU)
      (.inl .unit) X := fun h => by
  have hp := poll_abortEquiv_pending (fun _ _ => none) retD h ρx 0
  have hp' : ((Except.error (⟨.poll, ()⟩ : CCall Unit PollOp), 1) :
      Except (CCall Unit PollOp) (CVal Unit PollOp X) × _) ∈ obs X (pure (.inl .unit) : RT) := by
    simpa [runTm] using hp
  rcases LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs_pure_iff (A := X) (Sum.inl ()) _ |>.mp hp' with ⟨⟩

theorem spin_not_abortEquiv_ret :
    ¬ AbortEquiv false (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm spinG rowU) (.inl .unit) X :=
  fun h => by
  have e : obs X (runTm (LetCase.Structural.Finite.Stop.PureAtom.RawChoice.choicePrimitive false (fun _ _ => none))
        (encEnv (fun i => i.elim0 : BoundEnv (CVal Unit PollOp) BoundCtx.nil)) (graphTm spinG rowU)) =
      obs X (runTm (LetCase.Structural.Finite.Stop.PureAtom.RawChoice.choicePrimitive false (fun _ _ => none))
        (encEnv (fun i => i.elim0 : BoundEnv (CVal Unit PollOp) BoundCtx.nil)) (.inl .unit : ITm Empty PollOp 0)) :=
    obs_eq_of_abortEquiv (choiceTotal_false (fun _ _ => none)) spinW.graphD retD h (fun i => i.elim0)
  rw [spin_obs] at e
  have hr : ((Except.ok (Sum.inl ()), 1) : Except (CCall Unit PollOp) (CVal Unit PollOp X) × _) ∈
      obs X (runTm (LetCase.Structural.Finite.Stop.PureAtom.RawChoice.choicePrimitive false (fun _ _ => none))
        (encEnv (fun i => i.elim0 : BoundEnv (CVal Unit PollOp) BoundCtx.nil)) (.inl .unit : ITm Empty PollOp 0)) :=
    TObs.ret _ (by simp [runTm]; rfl)
  rw [← e] at hr
  exact hr

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RunExample
