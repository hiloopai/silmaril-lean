module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.SrcRow.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Branch.Defs

/-! # RTL source tables with capture-branch forwarding rows

**The forwarding row check** (`fwdSrc C τ`), on RTL terms. A forwarding row
is a terminator built from:
- `br L ()`, a unit jump to a block or an ordered exit;
- `case κ x { τ₁ } y { τ₂ }`, where `κ` is a capture (in `C`) and the arm
  binders `x`, `y` are not captures.

It contains no request, assignment or other operation.

**A branch table** (`BranchTable`) certifies a written RTL table
`⟨e, b :: bs⟩` for #8195's capture converse. It records:
- the computed capture-exposing elaboration `g` (`accepted`);
- block parameter types `R`, and a silent/visible split;
- forwarding rows, checked on source syntax (`hsrc`, `hparam`), with `unit`
  parameters;
- visible rows, checked one-request on the elaboration (`hvisB`);
- the typing check `Body.check?` on every elaborated block (`hcheck`), which
  produces the witness (`BranchTable.w`). No SSA witness is written by hand;
- a visible entry with an operation-free argument;
- the spin choice per valuation (`hspin`). This is a decidable property of
  each normalized table.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA (diverges)
open SSA.FiniteSum (append)
open LetCase.Structural.Finite.Stop.PureAtom (CVal)
open Silmaril.Isotope.Semantics (BoundEnv)

universe v w

variable {V K : Type w} {F : Type v}

/-- **A capture-branch forwarding terminator**, on RTL syntax. -/
def fwdSrc [DecidableEq V] (C : Finset V) : CFG.Term V K F → Bool
  | .br _ .unit => true
  | .case (.val (.var κ)) x l y r =>
      decide (κ ∈ C) && decide (x ∉ C) && decide (y ∉ C) && fwdSrc C l && fwdSrc C r
  | _ => false

variable [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α] {c : Nat}

variable (V K α Φ) in
/-- **A source-certified RTL table with capture-branch forwarding rows.** -/
structure BranchTable (e : CFG.Body V K Φ) (b : K × CFG.Block V K Φ) (bs : List (K × CFG.Block V K Φ))
    (exits : List K) (captures : Fin c → V) (β : BoundCtx (Ty α) c) (D : Fin exits.length → Ty α) where
  R : Fin (bs.length + 1) → Ty α
  g : LambdaSSA.FiniteCFG Φ (bs.length + 1) exits.length c
  accepted : elaborateCaptures (⟨e, b :: bs⟩ : CFG V K Φ) exits captures = some g
  silent : Fin (bs.length + 1) → Bool
  spin : Fin (bs.length + 1)
  hunit : ∀ s, silent s = true → R s = .unit
  hsrc : ∀ s, silent s = true →
    ∃ τ, (b :: bs)[s].2.body = .term τ ∧ fwdSrc (Finset.univ.image captures) τ = true
  hparam : ∀ s, silent s = true → (b :: bs)[s].2.param ∉ Finset.univ.image captures
  hvisB : ∀ j, silent j = false → oneRequestBlock (g.block j) = true
  hcheck : ∀ j, (Body.check? (append R D) (β.snoc (R j)) (g.block j)).isSome
  hrow : ∀ j, IsEnum (R j)
  entryRow : Fin (bs.length + 1)
  entryArg : LetCase.LocallyNameless.Tm Empty Φ c
  hentry : g.entry = .br (Fin.castAdd exits.length entryRow) entryArg
  hv : silent entryRow = false
  da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β entryArg (R entryRow)
  hfa : opFree entryArg = true
  hspin : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ c', diverges ((g.bsubst (valσ β ρ)).branchNorm silent) silent c' = true →
    diverges ((g.bsubst (valσ β ρ)).branchNorm silent) silent spin = true

/-- **The witness, computed by the typing check.** -/
def BranchTable.w {e : CFG.Body V K Φ} {b : K × CFG.Block V K Φ} {bs : List (K × CFG.Block V K Φ)}
    {exits : List K} {captures : Fin c → V} {β : BoundCtx (Ty α) c} {D : Fin exits.length → Ty α}
    (T : BranchTable V K α Φ e b bs exits captures β D) : Witness T.g β T.R D where
  entry := (congrArg (Body Φ (append T.R D) β) T.hentry).mpr
    (Body.br _ ⟨T.entryArg, castLD (SSA.FiniteSum.append_left T.R D T.entryRow).symm T.da⟩)
  block j := (Body.check? (append T.R D) (β.snoc (T.R j)) (T.g.block j)).get (T.hcheck j)

end Silmaril.Isotope.Bridge.NamedFlat
