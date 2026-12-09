module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Lift.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Defs

/-! # Proofs: compiled validity of one internal writable register -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (Primitive region mapTree mapTransfer liftPrim Event)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv choicePrimitive)

section Lower

universe u v

variable {E : Type u → Type u} {F : Type v} {α : Type u} {V K : Type (u + 1)} [DecidableEq V] [DecidableEq K]
  {n : Nat}

/-- **Lowering the actual mutable run** of a versioned table gives its
elaboration's run under the small primitive. -/
theorem mutable_run_lower_proof (instr : Primitive E F α) (source : CFG V K F) (exits : List K)
    (names : Fin n → V)
    {target : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}
    (accepted : compile source exits names = some target)
    (store : V → Value (ULift.{u + 1} α)) (env : Env α)
    (inputs : ∀ i : Fin n, (env i.val).map ULift.up = store (names i)) :
    mapTree (mapTransfer ULift.down)
        (CFG.Cyclic.run (treeModel (liftPrim ULift.up ULift.down instr)) source store >>=
          fun t => pure (treeExitNumber exits (obs t))) =
      region instr env target.erase := by
  rw [mutable_run_tree (liftPrim ULift.up ULift.down instr) source exits names accepted store
    (fun i => (env i).map ULift.up) inputs, LambdaSSA.Semantics.Interaction.region_lift' instr env _]
  exact LambdaSSA.Semantics.Interaction.mapTree_down_up' _

end Lower

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- The actual mutable choice run is the versioned elaboration's run. -/
theorem choiceRun_eq_versioned {n : Nat} (ch : Choice α Φ) (source : CFG V K Φ) (exits : List K)
    (names : Fin n → V)
    {target : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}
    (accepted : compile source exits names = some target)
    (store : V → Value (ULift.{1} (RAtom α Φ))) (env : LambdaSSA.Semantics.Env (RAtom α Φ))
    (inputs : ∀ i : Fin n, (env i.val).map ULift.up = store (names i)) :
    choiceRun pe ch source exits store = region (choicePrimitive pe ch) env target.erase :=
  mutable_run_lower_proof (choicePrimitive pe ch) source exits names accepted store env inputs

variable [DecidableEq α]

/-- **Compiled validity of one internal writable register.** -/
theorem compiledRegionValidity_iff_choiceObs_register_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (source source' : CFG V K Φ) (exits : List K) (r : V)
    {target : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length 1}
    {target' : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source').blocks.length exits.length 1}
    (accepted : compile source exits (fun _ => r) = some target)
    (accepted' : compile source' exits (fun _ => r) = some target')
    {T : Ty α} (hT : IsEnum T) {D : Fin exits.length → Ty α}
    (w : Witness target ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T) (fun _ => packTy T) D)
    (w' : Witness target' ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T) (fun _ => packTy T) D)
    (hg : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).toList target.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).toList target'.erase
      (List.ofFn D))
    (hpre : ∀ j, prefixOneRequest (target.block j) = true) (hpre' : ∀ j, prefixOneRequest (target'.block j) = true)
    {i : Fin ((CFG.Cyclic.Versioning.compile source).blocks.length + exits.length)}
    {a : LetCase.LocallyNameless.Tm Empty Φ 1} (hentry : target.entry = .br i a)
    (hi : i.val < (CFG.Cyclic.Versioning.compile source).blocks.length) (hfa : opFree a = true)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
      ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T) a (packTy T))
    {i' : Fin ((CFG.Cyclic.Versioning.compile source').blocks.length + exits.length)}
    {a' : LetCase.LocallyNameless.Tm Empty Φ 1} (hentry' : target'.entry = .br i' a')
    (hi' : i'.val < (CFG.Cyclic.Versioning.compile source').blocks.length) (hfa' : opFree a' = true)
    (da' : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
      ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T) a' (packTy T)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      ∀ ρ : BoundEnv (CVal α Φ) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (encEnv ρ 0).map ULift.up = store r → (encEnv ρ 0).map ULift.up = store' r →
        choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch source' exits store' (packedExitType (List.ofFn D)) := by
  have hβ : ∀ j, IsEnum (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).get j) := fun j =>
    match j with
    | ⟨0, _⟩ => hT
  have key := Witness.regionValidity_iff_obs_reparam hvis w w' hg hg' hβ (R₂ := fun _ => T)
    (R₂' := fun _ => T) (fun _ => hT) (fun _ => hT)
    (fun _ => packEnc) (fun _ => packDec) (fun _ => packEncD T) (fun _ => packDecD T) (fun _ => packRet' T)
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => packEnc) (fun _ => packDec) (fun _ => packEncD T) (fun _ => packDecD T) (fun _ => packRet' T)
    (fun _ => rfl) (fun _ => rfl) hpre hpre' hentry hi hfa da hentry' hi' hfa' da'
  have hin : ∀ (ρ : BoundEnv (CVal α Φ) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T))
      (store : V → Value (ULift.{1} (RAtom α Φ))),
      (encEnv ρ 0).map ULift.up = store r → ∀ j : Fin 1, (encEnv ρ j.val).map ULift.up = store r := by
    intro ρ store h j
    match j with
    | ⟨0, _⟩ => exact h
  have e : ∀ ch (ρ : BoundEnv (CVal α Φ) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T))
      (store store' : V → Value (ULift.{1} (RAtom α Φ))),
      (encEnv ρ 0).map ULift.up = store r → (encEnv ρ 0).map ULift.up = store' r →
      (choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch source' exits store' (packedExitType (List.ofFn D)) ↔
        LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs (packedExitType (List.ofFn D))
            ((region (choicePrimitive pe ch) (encEnv ρ) target.erase >>= fun out =>
              pure (packedExitValue out.1 out.2) :
              Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (Value (RAtom α Φ)))) =
          LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs (packedExitType (List.ofFn D))
            ((region (choicePrimitive pe ch) (encEnv ρ) target'.erase >>= fun out =>
              pure (packedExitValue out.1 out.2) :
              Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (Value (RAtom α Φ))))) := by
    intro ch ρ store store' hs hs'
    unfold choiceObs
    rw [choiceRun_eq_versioned ch source exits (fun _ => r) accepted store (encEnv ρ) (hin ρ store hs),
      choiceRun_eq_versioned ch source' exits (fun _ => r) accepted' store' (encEnv ρ) (hin ρ store' hs')]
  rw [key]
  constructor
  · intro h ch htot ρ store store' hs hs'
    exact (e ch ρ store store' hs hs').mpr (h ch htot ρ)
  · intro h ch htot ρ
    let store : V → Value (ULift.{1} (RAtom α Φ)) := fun _ => (encEnv ρ 0).map ULift.up
    exact (e ch ρ store store rfl rfl).mp (h ch htot ρ store store rfl rfl)

/-- **Compiled validity of source-checked one-register tables.** -/
theorem RegTable.compiledRegionValidity_iff_choiceObs_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {exits : List K} {r : V} {T : Ty α} (hT : IsEnum T) {D : Fin exits.length → Ty α}
    (A : RegTable V K α Φ source exits r T D) (B : RegTable V K α Φ source' exits r T D) :
    RepairedRegionValidity pe (LambdaSSA.FiniteCFG.HasType.erase A.w.typed)
        (LambdaSSA.FiniteCFG.HasType.erase B.w.typed) ↔ ∀ ch, ChoiceTotal pe ch →
      ∀ ρ : BoundEnv (CVal α Φ) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (encEnv ρ 0).map ULift.up = store r → (encEnv ρ 0).map ULift.up = store' r →
        choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch source' exits store' (packedExitType (List.ofFn D)) :=
  compiledRegionValidity_iff_choiceObs_register_proof hvis source source' exits r A.accepted B.accepted hT
    A.w B.w _ _ A.hpre B.hpre A.hentry A.entryRow.isLt A.hfa A.da B.hentry B.entryRow.isLt B.hfa B.da

end Silmaril.Isotope.Bridge.NamedFlat
