module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Branch.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Branch.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Rows.Observe
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe

/-! # Proofs: RTL capture-branch forwarding rows and the compiled iff -/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase

universe v w

section Transport

variable {V K : Type w} {F : Type} [DecidableEq V]

/-- **Elaboration transports the source check**: a forwarding terminator
elaborates to open capture-branch code. -/
theorem fwdTree_term {labels : Nat} (index : K → Option (Fin labels)) (C : Finset V) :
    ∀ (τ : CFG.Term V K F) {m : Nat} (d : Nat) (names : Names V m) (f : LambdaSSA.Flat F labels m),
      (∀ κ ∈ C, ∃ k : Fin m, names κ = some k ∧ d < k.val) → fwdSrc C τ = true →
      term index names τ = some f → fwdTree d f = true
  | .br L arg, _, _, names, f, _, hs, ht => by
    cases arg with
    | unit =>
      simp only [term, value, Option.map_some, Option.bind_eq_some_iff, Option.some.injEq] at ht
      obtain ⟨i, -, rfl⟩ := ht
      rfl
    | _ => simp [fwdSrc] at hs
  | .case op x l y r, _, d, names, f, hn, hs, ht => by
    cases op with
    | val v =>
      cases v with
      | var κ =>
        simp only [fwdSrc, Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨⟨⟨⟨hκ, hx⟩, hy⟩, hl⟩, hr⟩ := hs
        obtain ⟨k, hk, hdk⟩ := hn κ hκ
        simp only [term, operand, value, hk, Option.map_some, Option.bind_some, Option.bind_eq_some_iff,
          Option.map_eq_some_iff] at ht
        obtain ⟨l', hl', r', hr', rfl⟩ := ht
        have hn' : ∀ z : V, z ∉ C → ∀ κ ∈ C, ∃ k : Fin _, bindName names z κ = some k ∧ d + 1 < k.val := by
          intro z hz κ' hκ'
          obtain ⟨k', hk', hdk'⟩ := hn κ' hκ'
          have hne : κ' ≠ z := fun e => hz (e ▸ hκ')
          refine ⟨k'.succ, ?_, by simp; omega⟩
          simp [bindName, hne, hk']
        simp only [fwdTree, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hdk, fwdTree_term index C l (d + 1) _ l' (hn' x hx) hl hl'⟩,
          fwdTree_term index C r (d + 1) _ r' (hn' y hy) hr hr'⟩
      | _ => simp [fwdSrc] at hs
    | _ => simp [fwdSrc] at hs

/-- In a block, every capture other than the parameter is a variable older
than the parameter. -/
theorem captureNames_capture {c : Nat} (captures : Fin c → V) (param : V)
    (hp : param ∉ Finset.univ.image captures) :
    ∀ κ ∈ Finset.univ.image captures, ∃ k : Fin (c + 1), captureNames captures param κ = some k ∧ 0 < k.val := by
  intro κ hκ
  have hne : κ ≠ param := fun e => hp (e ▸ hκ)
  obtain ⟨i0, -, rfl⟩ := Finset.mem_image.mp hκ
  have hs : (first captures (captures i0)).isSome := by
    simp only [first, List.find?_isSome]
    exact ⟨i0, List.mem_finRange i0, by simp⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨k.succ, ?_, by simp⟩
  simp [captureNames, bindName, hne, hk]

end Transport

section Table

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α] {c : Nat}
  {e : CFG.Body V K Φ} {b : K × CFG.Block V K Φ} {bs : List (K × CFG.Block V K Φ)}
  {exits : List K} {captures : Fin c → V} {β : BoundCtx (Ty α) c} {D : Fin exits.length → Ty α}

/-- **The elaborated forwarding rows are open capture-branch code.** -/
theorem BranchTable.fwd (T : BranchTable V K α Φ e b bs exits captures β D) (s : Fin (bs.length + 1))
    (hs : T.silent s = true) : fwdTree 0 (T.g.block s) = true := by
  obtain ⟨τ, hb, hsrc⟩ := T.hsrc s hs
  have h := elaborateCaptures_block' T.accepted s
  simp only at h
  rw [hb] at h
  exact fwdTree_term _ _ τ 0 _ _ (captureNames_capture captures _ (T.hparam s hs)) hsrc h

end Table

section Iff

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv choicePrimitive)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {V K : Type 1} [DecidableEq V] [DecidableEq K]
  [DecidableEq α]

/-- **Compiled validity iff for RTL tables with capture-branch forwarding rows.** -/
theorem compiledRegionValidity_iff_choiceObs_branch_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {e e' : CFG.Body V K Φ} {b b' : K × CFG.Block V K Φ} {bs bs' : List (K × CFG.Block V K Φ)} {exits : List K}
    {c : Nat} {captures : Fin c → V} (hinj : Function.Injective captures)
    {β : BoundCtx (Ty α) c} (hβ : ∀ i, IsEnum (β.get i)) (hβc : ∀ i, ∃ A B, β.get i = .coprod A B)
    {D : Fin exits.length → Ty α}
    (T : BranchTable V K α Φ e b bs exits captures β D) (T' : BranchTable V K α Φ e' b' bs' exits captures β D)
    (hro : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) ⟨e, b :: bs⟩)
    (hro' : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) ⟨e', b' :: bs'⟩)
    (hg : LambdaSSA.Region.HasType β.toList T.g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType β.toList T'.g.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store (captures i)) →
        (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store' (captures i)) →
        choiceObs pe ch ⟨e, b :: bs⟩ exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch ⟨e', b' :: bs'⟩ exits store' (packedExitType (List.ofFn D)) := by
  rw [Witness.regionValidity_iff_obs_branch hvis T.w T'.w hg hg' hβ hβc T.hrow T'.hrow T.hunit T'.hunit
    T.fwd T'.fwd T.hspin T'.hspin T.hvisB T'.hvisB T.hentry T.entryRow.isLt T.hv T.hfa T.da
    T'.hentry T'.entryRow.isLt T'.hv T'.hfa T'.da]
  have eq : ∀ ch (ρ : BoundEnv (CVal α Φ) β) store store',
      (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store (captures i)) →
      (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store' (captures i)) →
      (choiceObs pe ch ⟨e, b :: bs⟩ exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch ⟨e', b' :: bs'⟩ exits store' (packedExitType (List.ofFn D)) ↔
        LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs (packedExitType (List.ofFn D))
            ((region (choicePrimitive pe ch) (encEnv ρ) T.g.erase >>= fun out =>
              pure (packedExitValue out.1 out.2) :
              Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (Value (RAtom α Φ)))) =
          LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs (packedExitType (List.ofFn D))
            ((region (choicePrimitive pe ch) (encEnv ρ) T'.g.erase >>= fun out =>
              pure (packedExitValue out.1 out.2) :
              Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (Value (RAtom α Φ))))) := by
    intro ch ρ store store' hs hs'
    unfold choiceObs
    rw [choiceRun_eq_captures ch ⟨e, b :: bs⟩ exits captures T.accepted hro store (encEnv ρ) hs,
      choiceRun_eq_captures ch ⟨e', b' :: bs'⟩ exits captures T'.accepted hro' store' (encEnv ρ) hs']
  constructor
  · intro h ch htot ρ store store' hs hs'
    exact (eq ch ρ store store' hs hs').mpr (h ch htot ρ)
  · intro h ch htot ρ
    exact (eq ch ρ _ _ (storeOf_inputs hinj ρ) (storeOf_inputs hinj ρ)).mp
      (h ch htot ρ _ _ (storeOf_inputs hinj ρ) (storeOf_inputs hinj ρ))

end Iff

end Silmaril.Isotope.Bridge.NamedFlat
