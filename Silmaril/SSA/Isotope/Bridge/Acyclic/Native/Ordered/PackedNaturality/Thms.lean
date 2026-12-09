module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LetCaseModels.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.PackedNaturality

/-! # Syntactic naturality of the packed LetCase sentence, and the bundled comorphism

**The square** (`packedPair_map`), an equality of LetCase sentences including
their typing derivations:
  `packedPair (mapExit g e) = Pair.map (casePres.map g) (packedPair e)`.
It is assembled from three exact lemmas:
- application and signature-cast agreement (`translate_relabel`, through
  `syntaxOp_castOp_op` and `denote_reduct_relabel`): the refinement
  institution's syntax translation along `casePres.map g` is `relabelOperand g`;
  binders are relabelled structurally, and only applications carry the
  source and target casts of `caseRelabel`;
- pack-encode naturality (`encode_relabelExit`, via `tag_relabelOperand`):
  packing commutes with relabelling;
- compilation naturality (`toLetCase_relabelCode`).

**The bundled comorphism** (`exitRealizedComorphism`). With the square, the
corridors `exitRealizedCorridor` are natural (`exitRealizedCorridor_natural`),
giving an `Inst.CoHom` from the written finite-exit institution to the
realized LetCase institution, over the identity on signatures. Its identity
and composition laws are those of the existing institution functors
(`orderedExitInst`, `realizedInst`); `packedPair_map_id` and
`packedPair_map_comp` state the square's compatibility with them.

The resulting diagram over `InstrSig τ ε` (all comorphisms over the identity):

    orderedExitInstitution ── exitRealizedComorphism ──▶ realizedInstitution
             │                                                 ▲
     exitPack/NativeComorphism                         forgetComorphism
             ▼                                                 │
    orderedRegionInstitution                      letCaseRefinementInstitution

The non-posetal quotient and single-fixed-`J` reflection are not addressed.
-/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered

open CategoryTheory CategoryTheory.Limits
open Silmaril.Logic.Institution (Inst Room)
open LambdaSSA.Acyclic (Code FiniteExit Operand)

variable {τ ε : Type} [TypeFormers τ] {P Q S : InstrSig τ ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- **Application and signature-cast agreement**: the LetCase syntax translation
of the refinement institution along `casePres.map g` is `relabelOperand g`. -/
theorem translate_eq_relabelOperand (g : P ⟶ Q) {n : Nat} {β : BoundCtx τ n} {A : τ}
    (x : LetCase.LocallyNameless.Models.Carrier P.Instr Γ₀ ⟨n, β, A⟩) :
    ((Refinement.PSig.translate (casePres.map g)).map (i := ⟨n, β, A⟩) x : Operand Q.Instr β A) =
      relabelOperand g x :=
  translate_relabel g x

/-- **Pack-encode naturality.** -/
theorem relabelExit_encode (g : P ⟶ Q) {L : LambdaSSA.LCtx τ} {n : Nat} {β : BoundCtx τ n}
    (c : FiniteExit P.Instr L β) : (relabelExit g c).encode = relabelCode g c.encode :=
  encode_relabelExit g c

/-- Compilation naturality, on terms and derivations. -/
theorem relabelCode_toLetCase_eq (g : P ⟶ Q) {n : Nat} {β : BoundCtx τ n} {A : τ}
    (c : Code P.Instr β A) : (relabelCode g c).toLetCase = relabelOperand g c.toLetCase :=
  toLetCase_relabelCode g c

/-- **The syntactic naturality square of the packed LetCase sentence.** -/
theorem packedPair_map (g : P ⟶ Q) (e : ExitInequality P) :
    packedPair (mapExit g e) = Refinement.Pair.map (casePres.map g) (packedPair e) :=
  packedPair_map_proof g e

/-- The square at the identity is the identity on both sides. -/
theorem packedPair_map_id (e : ExitInequality P) :
    packedPair (mapExit (𝟙 P) e) = packedPair e ∧
      Refinement.Pair.map (casePres.map (𝟙 P)) (packedPair e) = packedPair e := by
  refine ⟨by rw [mapExit_id], ?_⟩
  rw [casePres.map_id]
  exact Refinement.Pair.map_id _

/-- The square at a composite pastes the two squares. -/
theorem packedPair_map_comp (f : P ⟶ Q) (g : Q ⟶ S) (e : ExitInequality P) :
    packedPair (mapExit (f ≫ g) e) =
      Refinement.Pair.map (casePres.map g) (Refinement.Pair.map (casePres.map f) (packedPair e)) := by
  rw [mapExit_comp, packedPair_map, packedPair_map]

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]

/-- **Naturality of the written-exit corridor into realized LetCase models.** -/
theorem exitRealizedCorridor_natural (g : P ⟶ Q) :
    exitCorridor (J := J) g ≫ exitRealizedCorridor Q = exitRealizedCorridor P ≫ realizedCorridor g :=
  Room.hom_ext (funext fun e => congrArg (fun φ => [φ]) (packedPair_map g e))
    (packed_discrete_functor_ext fun _ => rfl)

/-- **The bundled comorphism** from written finite-exit inequalities to realized
LetCase models: packed LetCase sentences, posetal models forgotten. -/
@[expose] noncomputable def exitRealizedComorphism (τ ε : Type) [TypeFormers τ] :
    Inst.CoHom (orderedExitInstitution J τ ε) (realizedInstitution J τ ε) where
  Φ := 𝟭 _
  ρ := { app := exitRealizedCorridor, naturality := fun _ _ g => exitRealizedCorridor_natural g }

/-- Its component at a composite is the pasting of the components' squares,
through the institution functors' composition laws. -/
theorem exitRealized_natural_comp (f : P ⟶ Q) (g : Q ⟶ S) :
    exitCorridor (J := J) (f ≫ g) ≫ exitRealizedCorridor S =
      exitRealizedCorridor P ≫ realizedCorridor f ≫ realizedCorridor g := by
  rw [exitCorridor_comp, Category.assoc, exitRealizedCorridor_natural, ← Category.assoc,
    exitRealizedCorridor_natural, Category.assoc]

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered
