module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopTrace.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopTrace

/-! # Contextual-loop adequacy in the canonical trace model

The canonical trace model of `TSig` is the Kleisli category of the
finite-history monad `CObs α Σ' = Tagged (FreeMonoid (CEvent α Σ')) (CCall α Σ')`,
with code values `CVal α Σ'` and any instruction model. Its iteration is the
monad's Elgot iteration (`Kleisli.Type.iterate_of`). In `Tagged` that is the
least fixed point of finite runs (`Tagged.mem_iter`).

- `mem_iter_iff`: the outcomes of `Elgot.iter step a` are exactly the finite
  step traces `LoopRuns step a`: an exit, a pending incomplete observation,
  or a back edge to a new state followed by a finite run. The logs are
  concatenated in execution order.
- **`loop_of`**: the native one-header CFG `cfg (br 0 a) 1 [p]` denotes the
  entry operand's run followed by `Elgot.iter` of the body at the
  **unchanged** ambient environment `ρ`. The iterated state is the packet, as
  the singleton label `labelInject 0 v`, decoded by `singletonLabelPayload`.
  The dispatcher split `labelAppendSplit [A] L` separates the original exits
  from the back edge. The proof uses `denoteSingleCfg`, `caseWithContext_inr`
  and the existing Kleisli computation of `contextualLoop`
  (`contextualLoop_of`).
- **`loopRegion_mem_iff`**: an outcome `(e, w)` of the native loop region at
  `ρ` is exactly one of two things. Either it is a pending outcome of the
  entry operand, or the entry operand returns a packet `v` with log `u`,
  then `LoopRuns (packetStep hp ρ) v e w'`, and `w = u * w'`. Here
  `packetStep` runs the body at `ρ` and `v` and classifies its label into
  an original exit (tag and payload) or the next packet.

Divergence: if every step from a packet takes the back edge, there is no
finite run, hence no outcome; nothing is added for it. No cyclic completeness
is claimed.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open Silmaril.Semantics.NondeterministicTrace
open LambdaSSA.Semantics.Categorical
open LetIter.Semantics.Categorical (TypeModel InstructionModel ofTypeModel)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)

universe u

/-- **Elgot iteration in `Tagged` is exactly finite step traces.** -/
theorem mem_iter_iff {W T A B : Type u} [Monoid W] (step : A → Tagged W T (B ⊕ A)) (a : A)
    (e : Except T B) (w : W) :
    (e, w) ∈ Tagged.outcomes (Silmaril.Elgot.iter step a) ↔ LoopRuns step a e w :=
  mem_iter_iff_proof step a e w

variable {α : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg a₀)))
local notation "MT" => ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))

/-- **The one-header loop in the trace model.** -/
theorem loop_of [InstructionModel JT MT (TSig G gsrc gtrg K P src trg a₀)] {Γ : VCtx (Ty α)} {A : Ty α}
    {L : LCtx (Ty α)} {a : LambdaSSA.Tm (TSig G gsrc gtrg K P src trg a₀)}
    {p : Region (TSig G gsrc gtrg K P src trg a₀)}
    (ha : Tm.HasType Γ a A) (hp : Region.HasType (A :: Γ) p (A :: L)) (ρ : ctxObj MT Γ) :
    kof (denoteRegion JT MT (.cfg (fun _ : Fin 1 => A) (.br (ℓ := 0) rfl ha) (fun _ => hp))) ρ =
      kof (denote JT MT ha) ρ >>= fun v => Silmaril.Elgot.iter (fun x =>
        kof (denoteRegion JT MT hp) (ρ, singletonLabelPayload MT A x) >>= fun t =>
          pure ((Types.binaryCoproductIso _ _).hom (labelAppendSplit MT [A] L t)))
        (labelInject MT 0 (L := [A]) rfl v) :=
  loop_of_proof ha hp ρ

/-- **One-header region adequacy in the trace model.** -/
theorem loopRegion_mem_iff [InstructionModel JT MT (TSig G gsrc gtrg K P src trg a₀)] {Γ : VCtx (Ty α)}
    {A : Ty α} {L : LCtx (Ty α)} {a : LambdaSSA.Tm (TSig G gsrc gtrg K P src trg a₀)}
    {p : Region (TSig G gsrc gtrg K P src trg a₀)}
    (ha : Tm.HasType Γ a A) (hp : Region.HasType (A :: Γ) p (A :: L))
    (ρ : ctxObj MT Γ) (e : Except (CCall α (TSig G gsrc gtrg K P src trg a₀)) (labelObj MT L))
    (w : FreeMonoid (CEvent α (TSig G gsrc gtrg K P src trg a₀))) :
    (e, w) ∈ Tagged.outcomes
        (kof (denoteRegion JT MT (.cfg (fun _ : Fin 1 => A) (.br (ℓ := 0) rfl ha) (fun _ => hp))) ρ) ↔
      (∃ t, e = .error t ∧ (.error t, w) ∈ Tagged.outcomes (kof (denote JT MT ha) ρ)) ∨
        ∃ v u w', (.ok v, u) ∈ Tagged.outcomes (kof (denote JT MT ha) ρ) ∧
          LoopRuns (packetStep hp ρ) v e w' ∧ u * w' = w :=
  loopRegion_mem_iff_proof ha hp ρ e w

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
