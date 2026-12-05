module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Check.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Typed.Check
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Typed

/-! # Proofs: checked one-register sources have typed versioned elaborations -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (packTy Body Witness castLD)
open SSA.FiniteSum (append)

universe w

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]
  {source : CFG V K Φ} {r : V}

/-- **The compiled block is typed**, injections checked against declarations. -/
theorem compileBlock_typedD (S : RegSource V K Φ source r) (exits : List K) (T : Ty α)
    (D : Fin exits.length → Ty α) (ann : V → Option (Ty α)) (b : CFG.Block V K Φ) (hp : b.param ≠ r)
    (hb : regBlockTypedD source exits r T D ann b = true) :
    bodyTypedD (fun q => regDecl r T ann q.1) (labelJump (regLabelTy source exits T D))
      (TyCtx.set (fun _ => none) (b.param, 0) (packTy T)) (CFG.Cyclic.Versioning.compileBlock source b).body =
        true := by
  have hslots : CFG.Cyclic.Versioning.slots source b = [r] := by
    simp [CFG.Cyclic.Versioning.slots, S.hregs, Ne.symm hp]
  simp only [CFG.Cyclic.Versioning.compileBlock, CFG.Cyclic.Versioning.compileBlockWith, hslots,
    unpackBody_single]
  have hcur : ∀ x A, regCtx b.param r T x = some A →
      (TyCtx.set (TyCtx.set (TyCtx.set (TyCtx.set (TyCtx.set (fun _ => none) (b.param, 0) (packTy T))
        (b.param, 1) .unit) (b.param, 2) (.product T .unit)) (r, 2 + 1) T) (r, 2 + 2) .unit)
        (x, Version.unpackCur [r] (Version.setv (fun _ => 0) b.param 1) 2 x) = some A := by
    intro x A hx
    simp only [regCtx, TyCtx.set] at hx
    by_cases hxp : x = b.param
    · subst hxp
      simp only [↓reduceIte, Option.some.injEq] at hx
      subst hx
      simp [TyCtx.set, Version.unpackCur, Version.setv, hp]
    · by_cases hxr : x = r
      · subst hxr
        simp only [hxp, ↓reduceIte, Option.some.injEq] at hx
        subst hx
        simp [TyCtx.set, Version.unpackCur, Version.setv]
      · simp [hxp, hxr] at hx
  have hv := body_version_typedD (regLabelTy source exits T D) (CFG.Cyclic.Versioning.destinations source)
    (regDecl r T ann) b.body (CFG.Cyclic.Versioning.registers source) _ (2 + 2 * [r].length)
    (regCtx b.param r T) _
    (b' := CFG.Cyclic.Versioning.versionBody b.body (CFG.Cyclic.Versioning.destinations source)
      (CFG.Cyclic.Versioning.registers source) (Version.unpackCur [r] (Version.setv (fun _ => 0) b.param 1) 2)
      (2 + 2 * [r].length)) hcur hb (by unfold CFG.Cyclic.Versioning.versionBody; exact (Option.some_get _).symm)
  simp only [bodyTypedD, opTy, valTy, TyCtx.set, ↓reduceIte, packTy]
  simpa using hv

/-- **Every row of a checked source's versioned elaboration is typed.** -/
theorem compile_block_typedD (S : RegSource V K Φ source r) (exits : List K) (T : Ty α)
    (D : Fin exits.length → Ty α) (ann : V → Option (Ty α)) (hty : regTypedD source exits r T D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length 1}
    (accepted : compile source exits (fun _ => r) = some g) (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) :
    Nonempty (Body Φ (append (fun _ => packTy T) D)
      (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).snoc (packTy T)) (g.block j)) := by
  simp only [compile, elaborate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
  obtain ⟨entry, -, blocks, hblocks, rfl⟩ := accepted
  have hj := tabulate_some _ _ hblocks j
  have hlen : j.val < source.blocks.length := by
    have := j.isLt
    simpa [CFG.Cyclic.Versioning.compile] using this
  have hget : (CFG.Cyclic.Versioning.compile source).blocks[j] =
      (source.blocks[j.val].1, CFG.Cyclic.Versioning.compileBlock source source.blocks[j.val].2) := by
    simp only [CFG.Cyclic.Versioning.compile]
    exact List.getElem_map _
  rw [hget] at hj
  have hmem : source.blocks[j.val] ∈ source.blocks := List.getElem_mem _
  have hp := S.hparam _ hmem
  have hb : regBlockTypedD source exits r T D ann source.blocks[j.val].2 = true := by
    simp only [regTypedD, List.all_eq_true] at hty
    exact hty _ hmem
  refine body_typedD (labelIndex (CFG.Cyclic.Versioning.compile source).blocks exits) (append (fun _ => packTy T) D)
    (regLabelTy source exits T D) ?_ (fun q => regDecl r T ann q.1) _ _ _ _ ?_
    (compileBlock_typedD S exits T D ann _ hp hb) hj
  · intro ℓ A i hA hi
    simp only [regLabelTy, hi, Option.map_some, Option.some.injEq] at hA
    exact hA
  · intro x A hx
    simp only [CFG.Cyclic.Versioning.compileBlock, CFG.Cyclic.Versioning.compileBlockWith, TyCtx.set] at hx ⊢
    split at hx
    · rename_i hxe
      subst hxe
      simp only [Option.some.injEq] at hx
      subst hx
      exact ⟨0, by simp [blockNames, bindName], rfl⟩
    · cases hx

/-- **The direct typing witness** of a checked source's versioned elaboration. -/
noncomputable def RegSource.checkedWitness (S : RegSource V K Φ source r) (exits : List K) (T : Ty α)
    (D : Fin exits.length → Ty α) (ann : V → Option (Ty α)) (hty : regTypedD source exits r T D ann = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length 1}
    (accepted : compile source exits (fun _ => r) = some g) :
    Witness g ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T) (fun _ => packTy T) D where
  entry := (congrArg (Body Φ (append (fun _ => packTy T) D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T))
      (Classical.choose_spec (compile_entry S exits accepted))).mpr
    (Body.br _ ⟨_, castLD (SSA.FiniteSum.append_left (fun _ => packTy T) D _).symm (.pair .unit (.pair .bv .unit))⟩)
  block j := Classical.choice (compile_block_typedD S exits T D ann hty accepted j)

section Iff

open LambdaSSA.Region (packedExitType)
open LambdaSSA.Acyclic.FlatLetCase (RepairedRegionValidity)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

variable {V K : Type 1} [DecidableEq V] [DecidableEq K] {ε : Type} [HasEff Φ ε] {pe : ε} {r : V}

/-- **Compiled validity of checked one-register sources.** -/
theorem RegSource.compiledRegionValidity_iff_choiceObs_checked_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} (S : RegSource V K Φ source r) (S' : RegSource V K Φ source' r)
    {exits : List K} {T : Ty α} (hT : LambdaSSA.Acyclic.FlatLetCase.IsEnum T) {D : Fin exits.length → Ty α}
    (ann ann' : V → Option (Ty α))
    (hty : regTypedD source exits r T D ann = true) (hty' : regTypedD source' exits r T D ann' = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length 1}
    {g' : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source').blocks.length exits.length 1}
    (accepted : compile source exits (fun _ => r) = some g) (accepted' : compile source' exits (fun _ => r) = some g')
    (hg : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      ∀ ρ : BoundEnv (CVal α Φ) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (encEnv ρ 0).map ULift.up = store r → (encEnv ρ 0).map ULift.up = store' r →
        choiceObs pe ch source exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch source' exits store' (packedExitType (List.ofFn D)) :=
  compiledRegionValidity_iff_choiceObs_register hvis source source' exits r accepted accepted' hT
    (S.checkedWitness exits T D ann hty accepted) (S'.checkedWitness exits T D ann' hty' accepted') hg hg'
    (compile_prefixOneRequest source exits _ accepted S.hone)
    (compile_prefixOneRequest source' exits _ accepted' S'.hone)
    (Classical.choose_spec (compile_entry S exits accepted)) (Classical.choose (compile_entry S exits accepted)).isLt
    rfl (.pair .unit (.pair .bv .unit))
    (Classical.choose_spec (compile_entry S' exits accepted')) (Classical.choose (compile_entry S' exits accepted')).isLt
    rfl (.pair .unit (.pair .bv .unit))

end Iff

end Silmaril.Isotope.Bridge.NamedFlat
