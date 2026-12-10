module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Denotation

/-! # Cyclic versioning and the open positional denotation -/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Normalization

open Silmaril.SSA.LambdaRTL
open Silmaril.SSA.LambdaRTL.CFG.Cyclic.LiveOut (attach project)
open Silmaril.Elgot (Iterate LawfulElgotMonad)
open LambdaSSA (FiniteCFG VCtx LCtx)
open LambdaSSA.Semantics
open Interaction.Typed (AtomValues typeModel EncodesEnv)
open LetIter.ProofRelevant.Semantics (InstructionModel)

universe u v
variable {m : Type u → Type u} [Monad m] [Iterate m] [LawfulMonad m] [LawfulElgotMonad m]
  {V K α : Type u} [DecidableEq V] [DecidableEq K] {F : Type v} {n : Nat}
  (zero : Failure m) (raw : Erasure.Primitive m F α)
  {g : CFG V K F} {exits : List K} {names : Fin n → V}

theorem rtlBlocks_eq_run {F : Type u} (op : Erasure.Primitive m F α) (g : CFG V K F)
    (store : V → Value α) : rtlBlocks zero op g exits store = rtlRun zero op g exits store := by
  rw [rtlBlocks, CFG.Cyclic.Adequacy.denoteRTL_eq_run, rtlRun]

theorem namedBlocks_eq_run {F : Type u} (op : Erasure.Primitive m F α) (g : CFG V K F)
    (store : V → Value α) : namedBlocks zero op g exits store = ssaRun zero op g exits store := by
  rw [namedBlocks, CFG.Cyclic.Adequacy.denoteSSA_eq_run, ssaRun]

/-- This leg needs neither elaboration nor typing. -/
theorem version_eq (store : V × Nat → Value α) :
    rtlRun zero raw g exits (fun r => store (r, 0)) =
      ssaRun zero raw (CFG.Cyclic.Versioning.compile g) exits store := by
  rw [ssaRun, ← CFG.Cyclic.Versioning.run_commutes _ ⟨fun _ _ => rfl⟩]
  simp only [rtlRun, map_eq_pure_bind, bind_assoc, pure_bind]

variable {code : FiniteCFG F (CFG.Cyclic.Versioning.compile g).blocks.length exits.length n}

/-- Both runners agree with erased positional interpretation, for every
initial store agreeing with the captured slots. -/
theorem compile_erased (ok : NamedFlat.compile g exits names = some code)
    {store : V → Value α} {env : Env α} (inputs : ∀ i, env i.val = store (names i)) :
    rtlRun zero raw g exits store = Erasure.region zero.bad zero.bad raw env code.erase :=
  (version_eq zero raw (fun p => store p.1)).trans
    (compile_run_erased raw zero.bad zero.bind_eq g exits names ok _ env inputs)

variable {κ : Type u} [AtomValues κ] [HasTy F (Ty κ)] [HasEff F Bool]
attribute [local instance] typeModel
variable {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r r' : LambdaSSA.Region F}
  {M : InstructionModel F (Ty κ) Bool m} {prim : Erasure.Primitive m F (Atoms κ)}

omit [Iterate m] [LawfulMonad m] [LawfulElgotMonad m] in
theorem extendPrimitives_compatible (M : InstructionModel F (Ty κ) Bool m) :
    Compatible M (extendPrimitives zero M) :=
  fun f x => (Silmaril.Isotope.Semantics.encodeValue_injective _ (instrSrc f)).extend_apply _ _ x

/-- The ordered exit and payload together detect equality of the actual
Kleisli arrows, even at empty interfaces. -/
theorem arrow_eq_iff (M N : InstructionModel F (Ty κ) Bool m)
    (h : LambdaSSA.Region.HasType Γ r L) (h' : LambdaSSA.Region.HasType Γ r' L) :
    arrow M h = arrow N h' ↔ ∀ ρ, denoteAt M h ρ = denoteAt N h' ρ :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.arrow_eq_iff M N h h'

theorem denoteAt_eq (compatible : Compatible M prim) (hr : LambdaSSA.Region.HasType Γ r L)
    {ρ : Monadic.Env Γ} {env : Env (Atoms κ)} (encoding : EncodesEnv ρ env) :
    denoteAt M hr ρ = Erasure.region zero.bad zero.bad prim env r := by
  let _ := M
  exact Erasure.denoteRegion_encoded prim zero.bad zero.bad compatible hr ρ env encoding

variable {β : BoundCtx (Ty κ) n} {E : Fin exits.length → Ty κ}
  {R : Fin (CFG.Cyclic.Versioning.compile g).blocks.length → Ty κ}
  {ρ : Monadic.Env β.toList} {env : Env (Atoms κ)} {store : V → Value (Atoms κ)}

/-- Normalizing an arbitrary recursive named graph preserves its denotation
at the open interface. Only primitive compatibility and syntactic admission
are needed in addition to the model laws. -/
theorem compile_denote (compatible : Compatible M prim) (ok : NamedFlat.compile g exits names = some code)
    (typed : code.HasType β R E) (encoding : EncodesEnv ρ env) (inputs : ∀ i, env i.val = store (names i)) :
    rtlRun zero prim g exits store = denoteAt M typed.erase ρ :=
  (compile_erased zero prim ok inputs).trans (denoteAt_eq zero compatible typed.erase encoding).symm

/-- Materializing live-outs before normalization exposes selected final
registers in the exit payload. Admission is for the augmented graph. -/
theorem liveOut_denote (compatible : Compatible M prim) (fields : K → List V)
    {augmented : FiniteCFG F (CFG.Cyclic.Versioning.compile (attach fields g)).blocks.length exits.length n}
    {internal : Fin (CFG.Cyclic.Versioning.compile (attach fields g)).blocks.length → Ty κ}
    (ok : NamedFlat.compile (attach fields g) exits names = some augmented)
    (typed : augmented.HasType β internal E) (encoding : EncodesEnv ρ env)
    (inputs : ∀ i, env i.val = store (names i)) :
    (CFG.Cyclic.run (erasureModel prim zero.bad) g store >>= fun p =>
      pure (treeExitNumber exits (obs (project (erasureModel prim zero.bad) fields p)))) =
      denoteAt M typed.erase ρ := by
  rw [← compile_denote zero compatible ok typed encoding inputs, rtlRun, CFG.Cyclic.LiveOut.run_project]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]

/-- The three independent denotations at any agreeing inputs. The lexical
store may assign arbitrary values to positive input versions. -/
theorem blocks_denote {G : Type u} [HasTy G (Ty κ)] [HasEff G Bool]
    {M : InstructionModel G (Ty κ) Bool m} {op : Erasure.Primitive m G (Atoms κ)}
    {source : CFG V K G} {target : FiniteCFG G (CFG.Cyclic.Versioning.compile source).blocks.length exits.length n}
    {profile : Fin (CFG.Cyclic.Versioning.compile source).blocks.length → Ty κ}
    (compatible : Compatible M op) (ok : NamedFlat.compile source exits names = some target)
    (typed : target.HasType β profile E) (encoding : EncodesEnv ρ env)
    (store : V × Nat → Value (Atoms κ)) (inputs : ∀ i, env i.val = store (names i, 0)) :
    rtlBlocks zero op source exits (fun r => store (r, 0)) = denoteAt M typed.erase ρ ∧
      namedBlocks zero op (CFG.Cyclic.Versioning.compile source) exits store = denoteAt M typed.erase ρ := by
  rw [rtlBlocks_eq_run, namedBlocks_eq_run, ← version_eq]
  exact and_self_iff.mpr (compile_denote zero compatible ok typed encoding inputs)

end Silmaril.Isotope.Bridge.NamedFlat.Normalization
