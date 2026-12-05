module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Example

/-! # Proofs: closed polling graphs -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.OneRequestExample

open RunExample (PollOp)
open QuotientExample (oneReq eval_poll poll_visible)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CEvent Choice choiceModel mrun)

local notation "Un" => (Ty.unit : Ty Unit)

/-- On `inl` continue at `t`, on `inr y` exit with `y`. -/
def pollK' {S T : Ty Unit} (t : CVal Unit PollOp T) (_ : CVal Unit PollOp S) (e : CEvent Unit PollOp) :
    CVal Unit PollOp (.coprod (.coprod Un .empty) T) :=
  match (e.reply : PUnit ⊕ PUnit) with
  | .inl _ => .inr t
  | .inr y => .inl (.inl y)

theorem denote_castLTm (M : Isotope.Semantics.InstructionModel (CVal Unit PollOp) PollOp
      (LetCase.Structural.Finite.Stop.PureAtom.CObs Unit PollOp)) {m : Nat} {β : BoundCtx (Ty Unit) m}
    {t t' : LetCase.LocallyNameless.Tm Empty PollOp m} {A : Ty Unit} (e : t = t')
    (d : LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit)) β t A) γ ρ :
    LetCase.LocallyNameless.Derivation.denote (CVal Unit PollOp) M (castLTm e d) γ ρ =
      LetCase.LocallyNameless.Derivation.denote (CVal Unit PollOp) M d γ ρ := by
  subst e
  rfl

theorem denote_castLD (M : Isotope.Semantics.InstructionModel (CVal Unit PollOp) PollOp
      (LetCase.Structural.Finite.Stop.PureAtom.CObs Unit PollOp)) {m : Nat} {β : BoundCtx (Ty Unit) m}
    {t : LetCase.LocallyNameless.Tm Empty PollOp m} (e : (Ty.unit : Ty Unit) = Ty.unit)
    (d : LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit)) β t Ty.unit) γ ρ :
    LetCase.LocallyNameless.Derivation.denote (CVal Unit PollOp) M (castLD e d) γ ρ =
      LetCase.LocallyNameless.Derivation.denote (CVal Unit PollOp) M d γ ρ := rfl

theorem block3_step (j : Fin 3) : PhaseOneStep (false : Bool) (poll3W.block j).letD := by
  fin_cases j
  · refine ⟨oneReq, pollK' (T := .coprod Un (.coprod Un (.coprod Un .empty))) (.inr (.inl ())), fun ch s => ?_⟩
    simp only [mrun, poll3W, pollBlockW, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind, eval_poll]
    refine bind_congr fun y => ?_
    rcases y with u | u <;>
    · simp [denote_castLTm, Fin.last, injLD, LetCase.LocallyNameless.Derivation.denote, denote_castLD]
      rfl
  · refine ⟨oneReq, pollK' (T := .coprod Un (.coprod Un (.coprod Un .empty))) (.inr (.inr (.inl ()))), fun ch s => ?_⟩
    simp only [mrun, poll3W, pollBlockW, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind, eval_poll]
    refine bind_congr fun y => ?_
    rcases y with u | u <;>
    · simp [denote_castLTm, Fin.last, injLD, LetCase.LocallyNameless.Derivation.denote, denote_castLD]
      rfl
  · refine ⟨oneReq, pollK' (T := .coprod Un (.coprod Un (.coprod Un .empty))) (.inl ()), fun ch s => ?_⟩
    simp only [mrun, poll3W, pollBlockW, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind, eval_poll]
    refine bind_congr fun y => ?_
    rcases y with u | u <;>
    · simp [denote_castLTm, Fin.last, injLD, LetCase.LocallyNameless.Derivation.denote, denote_castLD]
      rfl

theorem block1_step (j : Fin 1) : PhaseOneStep (false : Bool) (poll1W.block j).letD := by
  refine ⟨oneReq, pollK' (T := .coprod Un .empty) (.inl ()), fun ch s => ?_⟩
  simp only [mrun, poll1W, pollBlockW, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind, eval_poll]
  refine bind_congr fun y => ?_
  rcases y with u | u <;>
  · simp [denote_castLTm, Fin.last, injLD, LetCase.LocallyNameless.Derivation.denote, denote_castLD]
    rfl

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open LetCase.Structural.Finite.Stop.PureAtom (ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

/-- The converse, instantiated on the two closed graphs: every hypothesis is
discharged on the actual graphs. -/
theorem poll3_poll1_iff_proof :
    RepairedRegionValidity (false : Bool) poll3W.typed.erase poll1W.typed.erase ↔ ∀ ch, ChoiceTotal false ch →
      obs (packedExitType (List.ofFn (fun _ : Fin 1 => Un)))
          ((region (choicePrimitive false ch) (encEnv (env₀ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            poll3G.erase >>= fun out => pure (packedExitValue out.1 out.2) :
              Silmaril.Elgot.ITree.Tree (Event PollOp (RAtom Unit PollOp)) (Silmaril.Isotope.Value (RAtom Unit PollOp)))) =
        obs (packedExitType (List.ofFn (fun _ : Fin 1 => Un)))
          ((region (choicePrimitive false ch) (encEnv (env₀ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            poll1G.erase >>= fun out => pure (packedExitValue out.1 out.2) :
              Silmaril.Elgot.ITree.Tree (Event PollOp (RAtom Unit PollOp)) (Silmaril.Isotope.Value (RAtom Unit PollOp)))) :=
  Witness.regionValidity_iff_obs_oneRequest poll_visible poll3W poll1W _ _ (fun _ => .unit) (fun _ => .unit)
    (i := 0) (a := .unit) rfl (by decide) (.unit) (v := ()) (fun _ => rfl)
    (i' := 0) (a' := .unit) rfl (by decide) (.unit) (v' := ()) (fun _ => rfl) block3_step block1_step

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.OneRequestExample
