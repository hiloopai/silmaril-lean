module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Loop.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.ReqExample.Thms

/-! # Proofs: a reachable loop whose back edge carries a request -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.LoopExample

open LetCase.LocallyNameless (Derivation Refinement)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom (CVal)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa rtrg)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig exitT exitS exitTy dExitT dExitS
  exitT_label_not exitT_exitS_not)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory trun kctx_iff_runs)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)

set_option backward.isDefEq.respectTransparency false

local notation "Q" => LetCase.Ordered.caseTheory (tTheory (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => LetCase.Structural.Finite.Stop.PureAtom.PreProd.PTy.atom ()) (K := Bool)
  (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()))

/-- The live request's label step in the body, natively. -/
theorem body_native_proof {l l' : Lv} (h : l ≤ l') :
    ExitLe Δx (N :: outs) (body l).toSSA (body l').toSSA :=
  FiniteExit.exitLe_of_codeLe (CodeLe.case (.refl _) (CodeLe.br (.inl (.label _ h))) (.refl _))

/-- The packet-only environment of the input context. -/
abbrev toSmall (ρ : BoundEnv (CVal Unit Sig) Δx) : BoundEnv (CVal Unit Sig) Δa :=
  BoundEnv.snoc (fun i => Fin.elim0 i) (ρ 0)

abbrev dSmall (l : Lv) : (sw : Bool) → Derivation Sig Γ₀ Δa (if sw then exitS l else exitT l) exitTy
  | false => dExitT l
  | true => dExitS l

theorem run_small (l : Lv) (sw : Bool) (δ) (ρ : BoundEnv (CVal Unit Sig) Δx) :
    trun δ (dBody l sw) ρ = trun δ (dSmall l sw) (toSmall ρ) := by
  cases sw <;> rfl

theorem toSmall_snoc (ρ' : BoundEnv (CVal Unit Sig) Δa) : toSmall (ρ'.snoc (ρ' 0)) = ρ' := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

/-- Body refinement in the packet context is refinement of the corresponding
input-context terms `exitT`/`exitS`. -/
theorem body_refine_iff (l l' : Lv) (sw sw' : Bool) :
    Refinement TEff.pure Γ₀ Q Δx (written l sw).encode.toLetCase.1 (written l' sw').encode.toLetCase.1 exitTy ↔
      Refinement TEff.pure Γ₀ Q Δa (if sw then exitS l else exitT l) (if sw' then exitS l' else exitT l') exitTy := by
  rw [kctx_iff_runs (dBody l sw) (dBody l' sw'), kctx_iff_runs (dSmall l sw) (dSmall l' sw')]
  simp only [run_small]
  constructor
  · intro h δ ρ'
    have := h δ (ρ'.snoc (ρ' 0))
    rwa [toSmall_snoc] at this
  · intro h δ ρ
    exact h δ (toSmall ρ)

theorem body_strict_proof : ¬ ExitLe Δx (N :: outs) (body .hi).toSSA (body .lo).toSSA := fun h =>
  (body_refine_iff .hi .lo false false).not.mpr exitT_label_not
    ((FiniteExit.exitLe_iff_refine (E := fun _ : Fin 2 => N) (body .hi) (body .lo)).mp h)

theorem body_swap_proof (l l' : Lv) : ¬ ExitLe Δx (N :: outs) (body l).toSSA (swapBody l').toSSA := fun h =>
  (body_refine_iff l l' false true).not.mpr (exitT_exitS_not l l')
    ((FiniteExit.exitLe_iff_refine (E := fun _ : Fin 2 => N) (body l) (swapBody l')).mp h)

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.LoopExample
