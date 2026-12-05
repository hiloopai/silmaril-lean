module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.SrcRow.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenCert.Defs

/-! # Certifying a written RTL table from its source rows

`OCertGraph.ofSource` is a smart constructor. It builds the open certified
graph (#8104) of an RTL table `⟨e, b :: bs⟩` from:
- one source row per block (`SrcRow`), whose `body` is the block's written
  body (`hbody`), and which passes the source check `wf` at the block's
  parameter (`hwf`);
- the row types `R`, and the explicit intermediate state types inside the
  rows, which are all enumerations;
- the capture-exposing elaboration `g` of the table (`accepted`), and the
  entry's jump.

The certificate of row `j` is the typed elaboration `toORow` of its source
row; it is required to succeed (`hsome`). Its code is `g`'s block `j` by
`SrcRow.toORow_code'` and `elaborateCaptures_block'`. So the graph is
literally the elaboration: `(ofSource …).g = g`.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open SSA.FiniteSum (append)

universe w

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α] {c : Nat}

/-- **Open certified graph of an RTL table, from its source rows.** -/
def OCertGraph.ofSource (e : CFG.Body V K Φ) (b : K × CFG.Block V K Φ) (bs : List (K × CFG.Block V K Φ))
    (exits : List K) (captures : Fin c → V) (β : BoundCtx (Ty α) c) (R : Fin (bs.length + 1) → Ty α)
    (D : Fin exits.length → Ty α) (rows : Fin (bs.length + 1) → SrcRow V K Φ α)
    {g : LambdaSSA.FiniteCFG Φ (bs.length + 1) exits.length c}
    (accepted : elaborateCaptures (⟨e, b :: bs⟩ : CFG V K Φ) exits captures = some g)
    (hbody : ∀ j, (b :: bs)[j].2.body = (rows j).body)
    (hwf : ∀ j, (rows j).wf (Finset.univ.image captures) (b :: bs)[j].2.param = true)
    (hsome : ∀ j, ((rows j).toORow (labelIndex (b :: bs) exits) captures β R D (b :: bs)[j].2.param (R j)).isSome)
    (henum : ∀ j, (rows j).EnumStates) (hrow : ∀ j, IsEnum (R j))
    (entryRow : Fin (bs.length + 1)) (entryArg : LetCase.LocallyNameless.Tm Empty Φ c)
    (hentry : g.entry = .br (Fin.castAdd exits.length entryRow) entryArg)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β entryArg (R entryRow))
    (hfa : opFree entryArg = true) : OCertGraph α Φ β D :=
  let chain := fun j => ((rows j).toORow (labelIndex (b :: bs) exits) captures β R D (b :: bs)[j].2.param (R j)).get
    (hsome j)
  have hblock : ∀ j, g.block j = (chain j).code := fun j => by
    have h : body (labelIndex (b :: bs) exits) (captureNames captures (b :: bs)[j].2.param) (b :: bs)[j].2.body =
        some (g.block j) := elaborateCaptures_block' accepted j
    rw [hbody j,
      SrcRow.toORow_code' _ captures β R D (rows j) _ (R j) (hwf j) (Option.some_get (hsome j)).symm] at h
    exact (Option.some.inj h).symm
  { n := bs.length
    R := R
    g := g
    w :=
      { entry := (congrArg (Body Φ (append R D) β) hentry).mpr
          (Body.br _ ⟨entryArg, castLD (SSA.FiniteSum.append_left R D entryRow).symm da⟩)
        block := fun j => (congrArg (Body Φ (append R D) (β.snoc (R j))) (hblock j)).mpr (chain j).codeW }
    chain := chain
    block := hblock
    one := fun j => SrcRow.toORow_oneRequest' _ captures β R D (rows j) _ (R j) (hwf j)
      (Option.some_get (hsome j)).symm
    enum := fun j => SrcRow.toORow_enum' _ captures β R D (rows j) _ (R j) (henum j) (Option.some_get (hsome j)).symm
    rowEnum := hrow
    entryRow := entryRow
    entryArg := entryArg
    hentry := hentry
    da := da
    hfa := hfa }

variable (V K Φ α) in
/-- **A source-certified RTL table** `⟨e, b :: bs⟩`: everything is stated on
source syntax, except the computed elaboration `g` and the entry's typing. -/
structure SrcTable (e : CFG.Body V K Φ) (b : K × CFG.Block V K Φ) (bs : List (K × CFG.Block V K Φ))
    (exits : List K) (captures : Fin c → V) (β : BoundCtx (Ty α) c) (D : Fin exits.length → Ty α) where
  /-- Block parameter types. -/
  R : Fin (bs.length + 1) → Ty α
  /-- One source row per block. -/
  rows : Fin (bs.length + 1) → SrcRow V K Φ α
  /-- The capture-exposing elaboration. -/
  g : LambdaSSA.FiniteCFG Φ (bs.length + 1) exits.length c
  accepted : elaborateCaptures (⟨e, b :: bs⟩ : CFG V K Φ) exits captures = some g
  hbody : ∀ j, (b :: bs)[j].2.body = (rows j).body
  hwf : ∀ j, (rows j).wf (Finset.univ.image captures) (b :: bs)[j].2.param = true
  hsome : ∀ j, ((rows j).toORow (labelIndex (b :: bs) exits) captures β R D (b :: bs)[j].2.param (R j)).isSome
  henum : ∀ j, (rows j).EnumStates
  hrow : ∀ j, IsEnum (R j)
  entryRow : Fin (bs.length + 1)
  entryArg : LetCase.LocallyNameless.Tm Empty Φ c
  hentry : g.entry = .br (Fin.castAdd exits.length entryRow) entryArg
  da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β entryArg (R entryRow)
  hfa : opFree entryArg = true

/-- The open certified graph of a source-certified table. -/
def SrcTable.cert {e : CFG.Body V K Φ} {b : K × CFG.Block V K Φ} {bs : List (K × CFG.Block V K Φ)}
    {exits : List K} {captures : Fin c → V} {β : BoundCtx (Ty α) c} {D : Fin exits.length → Ty α}
    (T : SrcTable V K α Φ e b bs exits captures β D) : OCertGraph α Φ β D :=
  OCertGraph.ofSource e b bs exits captures β T.R D T.rows T.accepted T.hbody T.hwf T.hsome T.henum T.hrow
    T.entryRow T.entryArg T.hentry T.da T.hfa

end Silmaril.Isotope.Bridge.NamedFlat
