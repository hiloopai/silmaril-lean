module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Ordered.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Complete.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FiniteExit.Thms
public import Silmaril.SSA.Isotope.Bridge.CaseSSA.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Defs

/-! # Written finite-exit refinement sentences in the ordered refinement institution

The existing ordered refinement institution (`RegionIter.Institution.Ordered`)
has signature category `InstrSig τ ε` (instruction relabellings preserving
sources, targets and effects). Its models are `OrderedRegionModel J P`:
coherent region models with a chosen hom preorder satisfying `Ordered.Laws`.
A model satisfies a native region inequality `r ⊑ s` when
`denoteRegion r ≤ denoteRegion s`.

This module adds written finite-exit sentences to that institution:
- `ExitInequality P`: written acyclic `FiniteExit` code `p ⊑ q` at a
  `NativeIndex` (bound context and ordered exit list `List.ofFn exits`);
- `nativeSentence`: its actual multi-exit regions as a native region
  inequality; `packedSentence`: its packed single-exit encodings (each branch
  tagged by its exit position in the nested sum `packedExitType`) as a native
  region inequality at one exit;
- `relabelExit g`: relabelling written code along a signature map `g`,
  keeping every bound context, exit list and derivation type (`caseRelabel`
  casts each operation's source and target along `g`);
- `orderedExitRoom J P`: the room of written finite-exit inequalities. The
  models are exactly the existing ordered region models
  (`orderedRegionModelCategory J P`); satisfaction is that of the native
  sentence.

For the test signature (`tsig`, at `TEff.pure`):
- `labelHom μ`: the signature map induced by request-label maps
  `μ k : P k → P' k`. It fixes the generators and the test, and preserves
  every source, target and effect;
- `Admissible K`: the restricted model class of `OrderedRegionValidity`
  (LetIter typing coherence, shared tensor comparisons, pure instructions as
  value maps, the primitive label axioms in the model's order).
-/

@[expose] public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered

open CategoryTheory CategoryTheory.Limits
open Silmaril.Logic.Institution (Room)
open LambdaSSA.Acyclic (Code FiniteExit Operand)
open LambdaSSA.Region (packedExitType)
open LetCase.LocallyNameless (Derivation)

variable {τ ε : Type} [TypeFormers τ] {P Q : InstrSig τ ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-! ## Relabelling written code -/

/-- Change the result type of a LetCase derivation along an equality. -/
def caseCast {Φ : Type} [HasTy Φ τ] {n : Nat} {β : BoundCtx τ n}
    {a : LetCase.LocallyNameless.Tm Empty Φ n} {A B : τ} (e : A = B) (d : Derivation Φ Γ₀ β a A) :
    Derivation Φ Γ₀ β a B := e ▸ d

/-- Relabel the instructions of an exact LetCase derivation, at the same bound
context and result type. -/
def caseRelabel (g : P ⟶ Q) : {n : Nat} → {β : BoundCtx τ n} →
    {a : LetCase.LocallyNameless.Tm Empty P.Instr n} → {A : τ} →
    Derivation P.Instr Γ₀ β a A → Derivation Q.Instr Γ₀ β (a.mapInstr g.instr) A
  | _, _, _, _, .fv (x := x) _ => nomatch x
  | _, _, _, _, .bv => .bv
  | _, _, _, _, .op (f := f) ha =>
    caseCast (g.target f) (.op (caseCast (g.source f).symm (caseRelabel g ha)))
  | _, _, _, _, .let₁ ha hb => .let₁ (caseRelabel g ha) (caseRelabel g hb)
  | _, _, _, _, .unit => .unit
  | _, _, _, _, .pair ha hb => .pair (caseRelabel g ha) (caseRelabel g hb)
  | _, _, _, _, .let₂ ha hc => .let₂ (caseRelabel g ha) (caseRelabel g hc)
  | _, _, _, _, .inl ha => .inl (caseRelabel g ha)
  | _, _, _, _, .inr hb => .inr (caseRelabel g hb)
  | _, _, _, _, .case he hl hr => .case (caseRelabel g he) (caseRelabel g hl) (caseRelabel g hr)
  | _, _, _, _, .abort ha => .abort (caseRelabel g ha)

/-- Relabel an operand. -/
def relabelOperand (g : P ⟶ Q) {n : Nat} {β : BoundCtx τ n} {A : τ} (a : Operand P.Instr β A) :
    Operand Q.Instr β A :=
  ⟨a.1.mapInstr g.instr, caseRelabel g a.2⟩

/-- Relabel single-exit written code. -/
def relabelCode (g : P ⟶ Q) : {n : Nat} → {β : BoundCtx τ n} → {A : τ} →
    Code P.Instr β A → Code Q.Instr β A
  | _, _, _, .br a => .br (relabelOperand g a)
  | _, _, _, .let₁ a b => .let₁ (relabelOperand g a) (relabelCode g b)
  | _, _, _, .let₂ a b => .let₂ (relabelOperand g a) (relabelCode g b)
  | _, _, _, .case e l r => .case (relabelOperand g e) (relabelCode g l) (relabelCode g r)
  | _, _, _, .join e b => .join (relabelCode g e) (relabelCode g b)

/-- Relabel written finite-exit code, keeping its exit list and context. -/
def relabelExit (g : P ⟶ Q) {L : LambdaSSA.LCtx τ} : {n : Nat} → {β : BoundCtx τ n} →
    FiniteExit P.Instr L β → FiniteExit Q.Instr L β
  | _, _, .br hi a => .br hi (relabelOperand g a)
  | _, _, .case e l r => .case (relabelOperand g e) (relabelExit g l) (relabelExit g r)
  | _, _, .join a b => .join (relabelCode g a) (relabelExit g b)
  | _, _, .let₂ a b => .let₂ (relabelOperand g a) (relabelExit g b)

/-! ## Sentences and the room -/

/-- A written finite-exit refinement sentence `p ⊑ q`. -/
abbrev ExitInequality (P : InstrSig τ ε) :=
  Σ i : NativeIndex τ, FiniteExit P.Instr (List.ofFn i.exits) i.ctx × FiniteExit P.Instr (List.ofFn i.exits) i.ctx

/-- The actual multi-exit regions, as a native region inequality. -/
def nativeSentence (e : ExitInequality P) : RegionInequality P :=
  ⟨e.1, ⟨e.2.1.toSSA, e.2.1.toSSA_hasType⟩, ⟨e.2.2.toSSA, e.2.2.toSSA_hasType⟩⟩

/-- The single packed exit of an index. -/
def packedIndex (i : NativeIndex τ) : NativeIndex τ :=
  ⟨i.vars, i.ctx, 1, fun _ => packedExitType (List.ofFn i.exits)⟩

/-- The packed single-exit encodings, as a native region inequality. -/
def packedSentence (e : ExitInequality P) : RegionInequality P :=
  ⟨packedIndex e.1, ⟨e.2.1.encode.toSSA 0, e.2.1.encode.toSSA_hasType rfl⟩,
    ⟨e.2.2.encode.toSSA 0, e.2.2.encode.toSSA_hasType rfl⟩⟩

/-- Relabel both sides of a written sentence. -/
def mapExit (g : P ⟶ Q) (e : ExitInequality P) : ExitInequality Q :=
  ⟨e.1, relabelExit g e.2.1, relabelExit g e.2.2⟩

section Room

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]

/-- **Written finite-exit inequalities** in the existing ordered region models:
satisfaction is native satisfaction of the actual multi-exit regions. -/
noncomputable def orderedExitRoom (P : InstrSig τ ε) : Room.{0, 0, 1} where
  Sen := ExitInequality P
  Mod := orderedRegionModelCategory J P
  Sat K e := RegionLe J (ShrinkHoms.fromShrinkHoms K).as (nativeSentence e)

end Room

/-! ## The test signature -/

section TSig

open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff TP tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy PrSig)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α}
  {src trg : K → Ty α} {a₀ : α}

/-- The test signature as an object of the signature category. -/
abbrev tsig (G : Type) (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) (a₀ : α) : InstrSig (Ty α) TEff :=
  InstrSig.mk (TSig G gsrc gtrg K P src trg a₀)

/-- Reindex request labels; generators and the test are fixed. -/
def labelInstr {P P' : K → Type} (μ : ∀ k, P k → P' k) :
    TSig G gsrc gtrg K P src trg a₀ → TSig G gsrc gtrg K P' src trg a₀
  | .gen g => .gen g
  | .prim (.inl k) p => .prim (.inl k) (μ k p)
  | .prim (.inr u) p => .prim (.inr u) p

/-- **The signature map of a request-label reindexing**: sources, targets and
effects are preserved, generators and the test are fixed. -/
def labelHom {P P' : K → Type} (μ : ∀ k, P k → P' k) :
    tsig G gsrc gtrg K P src trg a₀ ⟶ tsig G gsrc gtrg K P' src trg a₀ where
  instr := labelInstr μ
  source f := by cases f with | gen => rfl | prim k p => cases k <;> rfl
  target f := by cases f with | gen => rfl | prim k p => cases k <;> rfl
  effect f := by cases f with | gen => rfl | prim k p => cases k <;> rfl

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]

open LetIter.Semantics.Categorical (denote TypingCoherent)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open scoped MonoidalCategory

/-- **The admissible models** at the test signature: the model class of
`OrderedRegionValidity`, restricted to one fixed `J`. -/
structure Admissible {P : K → Type} [∀ k, Preorder (P k)]
    (M : OrderedRegionModel J (tsig G gsrc gtrg K P src trg a₀)) : Prop where
  coherent : letI := M.model.instructions
    TypingCoherent (ν := Empty) J M.model.types (TSig G gsrc gtrg K P src trg a₀)
  shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
    Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e
  pure : ∀ f : TSig G gsrc gtrg K P src trg a₀, IsPure TEff.pure f →
    ∃ p : M.model.types.obj (instrSrc f) ⟶ M.model.types.obj (instrTrg f),
      (letI := M.model.instructions
       LetIter.Semantics.Categorical.InstructionModel.denote (J := J) (M := M.model.types) f) = J.map p
  sound : letI := M.order.ord
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : ITm Empty (TSig G gsrc gtrg K P src trg a₀) m} {B : Ty α},
      LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
        (src := src) (trg := trg) (a₀ := a₀)) γ x y B →
      ∀ (dx : IDer (TSig G gsrc gtrg K P src trg a₀) (Ctx.nil : Ctx Empty (Ty α)) γ x B)
        (dy : IDer (TSig G gsrc gtrg K P src trg a₀) (Ctx.nil : Ctx Empty (Ty α)) γ y B),
        (letI := M.model.instructions; denote J M.model.types dx) ≤
          (letI := M.model.instructions; denote J M.model.types dy)

end TSig

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered
