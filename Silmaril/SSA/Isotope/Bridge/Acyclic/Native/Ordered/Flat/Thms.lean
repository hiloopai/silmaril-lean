module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FixedJ.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Categorical.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Native.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Flat

/-! # Native ordered validity of checked acyclic flat tables at their original exits

The flat tables here are the checked captured positional tables
`Positional.Capture.Table Φ β L n`. Each is a native λSSA CFG
`p.toSSA i a = .cfg (br i a) (n + 1) blocks`. Its typed rows read the shared
ambient context `β` and their newest packet, and jump or case to local rows
or to outward exits at their original positions in `L`. `Table.check` ranks
**all** rows (every local cycle is rejected, reachable or not), and
`p.toFiniteExit ok i a : FiniteExit Φ L β` is the structured realization,
unfolding the ranked rows. Joins are duplicated.

**Model-wise order agreement** (any signature over `τ`, any coherent strong
Elgot Freyd model with central unit and hom preorder `Ordered.Laws`):

- `Table.denote_le_iff_finiteExit`: the native flat arrows are ordered exactly
  when the structured `FiniteExit` arrows are. They are equal
  (`Table.toFiniteExit_denote`);
- `Table.denote_le_iff_letCase`: the native flat arrows are ordered exactly
  when the packed LetCase arrows of `p.toLetCase ok i a` are. The explicit
  maps are those of `Table.toLetCase_denote`: the context comparison
  `contextMap M β` (an isomorphism) and the exit map `labelInject 0 ≫
  unpackLabelExit` (with retraction `packLabelExit ≫ singletonLabelPayload`).

**Completeness at the original flat interface** (`TSig`, `TEff.pure`, exits
`L = List.ofFn E`, payload types may repeat):

- `Table.exitLe_iff_finiteExit`: native ordered replay `ExitLe` between the
  original flat regions is `ExitLe` between their structured realizations.
  This is a genuine native statement: `Table.toFiniteExit_replay` is a native
  replay (`WithBoundEntryEta.Eqv`, once-bound CFG η and local branch β) from
  each original flat region to its realization, at the original exits;
- `Table.valid_iff_finiteExit` / `Table.fixed_valid_iff_finiteExit`: native
  ordered validity of the flat regions is that of their realizations, over
  every functor or at one fixed functor, type model and order;
- **`Table.exitLe_iff_valid`**: `ExitLe` between the original flat regions is
  exactly their native ordered validity (`FiniteExit.exitLe_iff_valid` of
  #8569, carried by the replay and the model-wise equality);
- `Table.exitLe_iff_refine`: exactly compiled refinement of the packed LetCase
  terms `p.toLetCase ok i a`. This is translated LetCase derivability, not a
  native flat rewrite. The native statement is `ExitLe`;
- `Table.exitLe_iff_traceValid` (#8603): exactly validity at the one fixed
  `JT`, `MT`, `traceHomPreorder`;
- `Table.exitLe_of_codeLe`: native ordered replay of the packed structured
  encodings gives native `ExitLe` between the original flat regions.

Scope: captured positional tables with the global rank check, `TSig`,
`TEff.pure`. Not covered: the reachable-only checker `FlatLetCase.entryCheck`
on `FiniteCFG` rows with `let`/`let₂` bodies. Its `compileReachable` emits
packed single-exit code, and only erased-tree agreement with the original
`g.erase` is established (`compileReachable_tree`). Transporting this result
there needs a categorical (or native-replay) agreement between `g.erase` at
`List.ofFn D` and `unpackLink (List.ofFn D) ((compileReachable w r).guardedSSA
0)`. Cyclic flat tables and mutable RTL are out of scope.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open Positional.Capture (Table)
open Region (packedExitType)
open LambdaSSA.Semantics.Categorical (denoteRegion RegionTypingCoherent)
open LetIter.Semantics.Categorical (TypeModel InstructionModel ofTypeModel)
open LetIter.Semantics.Categorical.Ordered (Laws)
open LetIter.Semantics.Categorical.Ordered.TraceModel (traceHomPreorder)
open LetCase.LocallyNameless (Refinement)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)

section Model

universe u v x y h k

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {V : Type x} {C : Type y} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] (M : TypeModel τ V) [InstructionModel J M Φ]
  [RegionTypingCoherent (Φ := Φ) J M] [∀ X Y : C, Preorder (X ⟶ Y)]
  {d : Nat} {β : BoundCtx τ d} {L : LCtx τ} {n n' : Nat}

/-- **Flat order is structured order**, model by model. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.Positional.Capture.Table.denote_le_iff_finiteExit
    (p : Table Φ β L n) (q : Table Φ β L n') (ok : p.check = true) (ok' : q.check = true)
    (i : Fin (n + 1)) (a : Operand Φ β (p.types i)) (j : Fin (n' + 1)) (b : Operand Φ β (q.types j)) :
    denoteRegion J M (p.toSSA_hasType i a) ≤ denoteRegion J M (q.toSSA_hasType j b) ↔
      denoteRegion J M (p.toFiniteExit ok i a).toSSA_hasType ≤
        denoteRegion J M (q.toFiniteExit ok' j b).toSSA_hasType := by
  rw [p.toFiniteExit_denote J M ok i a, q.toFiniteExit_denote J M ok' j b]

/-- **Flat order is packed LetCase order**, model by model, through the
explicit context comparison and exit decoding of `Table.toLetCase_denote`. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.Positional.Capture.Table.denote_le_iff_letCase
    (laws : Laws C) (p : Table Φ β L n) (q : Table Φ β L n') (ok : p.check = true) (ok' : q.check = true)
    (i : Fin (n + 1)) (a : Operand Φ β (p.types i)) (j : Fin (n' + 1)) (b : Operand Φ β (q.types j)) :
    denoteRegion J M (p.toSSA_hasType i a) ≤ denoteRegion J M (q.toSSA_hasType j b) ↔
      LetCase.Semantics.Categorical.denote J M (p.toLetCase ok i a).2 ≤
        LetCase.Semantics.Categorical.denote J M (q.toLetCase ok' j b).2 :=
  table_denote_le_iff_letCase_proof J M laws p q ok ok' i a j b

end Model

variable {α : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "Q" => LetCase.Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg a₀)))
local notation "MT" => ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))

variable {d : Nat} {β : BoundCtx (Ty α) d} {k : Nat} {E : Fin k → Ty α} {n n' : Nat}

omit [∀ k, Preorder (P k)] in
/-- The native replay from an original flat table to its structured
realization, in the closure of native ordered replay. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.Positional.Capture.Table.pureReplay_finiteExit {L : LCtx (Ty α)}
    (p : Table Σ' β L n) (ok : p.check = true) (i : Fin (n + 1)) (a : Operand Σ' β (p.types i)) :
    PureReplayEqv TEff.pure β.toList (p.toSSA i a) (p.toFiniteExit ok i a).toSSA L :=
  (p.toFiniteExit_replay ok i a).mapSeed (fun h => Or.inl (Or.inl h))

/-- **Native flat replay is structured replay**: `ExitLe` between the
original flat regions is `ExitLe` between their structured realizations. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.Positional.Capture.Table.exitLe_iff_finiteExit
    (p : Table Σ' β (List.ofFn E) n) (q : Table Σ' β (List.ofFn E) n') (ok : p.check = true)
    (ok' : q.check = true) (i : Fin (n + 1)) (a : Operand Σ' β (p.types i)) (j : Fin (n' + 1))
    (b : Operand Σ' β (q.types j)) :
    ExitLe β (List.ofFn E) (p.toSSA i a) (q.toSSA j b) ↔
      ExitLe β (List.ofFn E) (p.toFiniteExit ok i a).toSSA (q.toFiniteExit ok' j b).toSSA :=
  ⟨fun h => (ExitLe.eqv (Positional.Capture.Table.pureReplay_finiteExit p ok i a).symm).trans
      (h.trans (ExitLe.eqv (Positional.Capture.Table.pureReplay_finiteExit q ok' j b))),
    fun h => (ExitLe.eqv (Positional.Capture.Table.pureReplay_finiteExit p ok i a)).trans
      (h.trans (ExitLe.eqv (Positional.Capture.Table.pureReplay_finiteExit q ok' j b).symm))⟩

/-- Native ordered replay of the packed structured encodings gives native
ordered replay between the original flat regions. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.Positional.Capture.Table.exitLe_of_codeLe
    (p : Table Σ' β (List.ofFn E) n) (q : Table Σ' β (List.ofFn E) n') (ok : p.check = true)
    (ok' : q.check = true) (i : Fin (n + 1)) (a : Operand Σ' β (p.types i)) (j : Fin (n' + 1))
    (b : Operand Σ' β (q.types j))
    (h : CodeLe (p.toFiniteExit ok i a).encode (q.toFiniteExit ok' j b).encode) :
    ExitLe β (List.ofFn E) (p.toSSA i a) (q.toSSA j b) :=
  (Positional.Capture.Table.exitLe_iff_finiteExit p q ok ok' i a j b).mpr (FiniteExit.exitLe_of_codeLe h)

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] in
/-- Fixed-functor validity of the flat tables is that of their realizations. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.Positional.Capture.Table.fixed_valid_iff_finiteExit
    (p : Table Σ' β (List.ofFn E) n) (q : Table Σ' β (List.ofFn E) n') (ok : p.check = true)
    (ok' : q.check = true) (i : Fin (n + 1)) (a : Operand Σ' β (p.types i)) (j : Fin (n' + 1))
    (b : Operand Σ' β (q.types j))
    (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
    (M : TypeModel (Ty α) V) (ord : ∀ X Y : C, Preorder (X ⟶ Y)) :
    FixedInterpretationValidity TEff.pure R J M ord (p.toSSA_hasType i a) (q.toSSA_hasType j b) ↔
      FixedInterpretationValidity TEff.pure R J M ord (p.toFiniteExit ok i a).toSSA_hasType
        (q.toFiniteExit ok' j b).toSSA_hasType :=
  table_fixed_valid_iff_proof J M ord p q ok ok' i a j b

/-- Validity of the flat tables is validity of their realizations. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.Positional.Capture.Table.valid_iff_finiteExit
    (p : Table Σ' β (List.ofFn E) n) (q : Table Σ' β (List.ofFn E) n') (ok : p.check = true)
    (ok' : q.check = true) (i : Fin (n + 1)) (a : Operand Σ' β (p.types i)) (j : Fin (n' + 1))
    (b : Operand Σ' β (q.types j)) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R (p.toSSA_hasType i a) (q.toSSA_hasType j b) ↔
      Morphism.SSAIter.OrderedRegionValidity TEff.pure R (p.toFiniteExit ok i a).toSSA_hasType
        (q.toFiniteExit ok' j b).toSSA_hasType :=
  table_valid_iff_proof p q ok ok' i a j b

/-- **Completeness at the original flat interface**: native ordered replay
between two checked flat tables is exactly native ordered validity of their
original regions at the original outward exits. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.Positional.Capture.Table.exitLe_iff_valid
    (p : Table Σ' β (List.ofFn E) n) (q : Table Σ' β (List.ofFn E) n') (ok : p.check = true)
    (ok' : q.check = true) (i : Fin (n + 1)) (a : Operand Σ' β (p.types i)) (j : Fin (n' + 1))
    (b : Operand Σ' β (q.types j)) :
    ExitLe β (List.ofFn E) (p.toSSA i a) (q.toSSA j b) ↔
      Morphism.SSAIter.OrderedRegionValidity TEff.pure R (p.toSSA_hasType i a) (q.toSSA_hasType j b) :=
  (Positional.Capture.Table.exitLe_iff_finiteExit p q ok ok' i a j b).trans
    (((p.toFiniteExit ok i a).exitLe_iff_valid _).trans (p.valid_iff_finiteExit q ok ok' i a j b).symm)

/-- `ExitLe` between flat tables is compiled refinement of their packed LetCase
terms (translated derivability, not a native flat rewrite). -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.Positional.Capture.Table.exitLe_iff_refine
    (p : Table Σ' β (List.ofFn E) n) (q : Table Σ' β (List.ofFn E) n') (ok : p.check = true)
    (ok' : q.check = true) (i : Fin (n + 1)) (a : Operand Σ' β (p.types i)) (j : Fin (n' + 1))
    (b : Operand Σ' β (q.types j)) :
    ExitLe β (List.ofFn E) (p.toSSA i a) (q.toSSA j b) ↔
      Refinement TEff.pure Γ₀ Q β (p.toLetCase ok i a).1 (q.toLetCase ok' j b).1
        (packedExitType (List.ofFn E)) :=
  (Positional.Capture.Table.exitLe_iff_finiteExit p q ok ok' i a j b).trans ((p.toFiniteExit ok i a).exitLe_iff_refine _)

/-- `ExitLe` between flat tables is validity at the one fixed `JT`, `MT`,
`traceHomPreorder`. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.Positional.Capture.Table.exitLe_iff_traceValid
    (p : Table Σ' β (List.ofFn E) n) (q : Table Σ' β (List.ofFn E) n') (ok : p.check = true)
    (ok' : q.check = true) (i : Fin (n + 1)) (a : Operand Σ' β (p.types i)) (j : Fin (n' + 1))
    (b : Operand Σ' β (q.types j)) :
    ExitLe β (List.ofFn E) (p.toSSA i a) (q.toSSA j b) ↔
      FixedInterpretationValidity TEff.pure R JT MT (fun X Y => traceHomPreorder X Y)
        (p.toSSA_hasType i a) (q.toSSA_hasType j b) :=
  (Positional.Capture.Table.exitLe_iff_finiteExit p q ok ok' i a j b).trans
    (((p.toFiniteExit ok i a).exitLe_iff_traceValid _).trans
      (p.fixed_valid_iff_finiteExit q ok ok' i a j b JT MT _).symm)

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
