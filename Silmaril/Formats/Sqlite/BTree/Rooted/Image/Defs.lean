module

public import Silmaril.Formats.Sqlite.BTree.Rooted.Defs
public import Silmaril.Formats.Sqlite.BTree.Wire.Local.Defs

/-! Bind the existing tree annotations to a local wire page and complete
overflow reads from the same immutable image. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.BTree.Rooted

open Wire Wire.Tree

namespace Image

/-- Retain the wire spans and attach the entire payload to a spill claim,
as in `Wire.Tree.readPayloadEvidence`. -/
def payload (n : Nat) (v : PayloadView) (full : Integrity.Overflow.Payload) : PayloadEvidence :=
  { kind := v.kind, length := v.length, localLength := v.localLength, localSpan := v.localSpan,
    overflowPointerSpan? := v.overflowPointerSpan?, firstOverflow? := v.firstOverflow?,
    chain? := v.firstOverflow?.map fun first => ⟨n, first, full.pages, full.bytes⟩,
    bytes := full.bytes }

def cell (slot : CellView × Nat) (body : Option PayloadEvidence) : CellEvidence :=
  { index := slot.2, kind := slot.1.kind, span := slot.1.span, headerSpan := slot.1.headerSpan,
    leftChild? := slot.1.leftChild?, rowid? := slot.1.rowid?, payload? := body }

def page (v : PageView) (cells : List CellEvidence) (children : List Nat) : PageEvidence :=
  ⟨v.number, v.kind, v.header, cells, children, v.logical⟩

/-- End offset and first spill ID must agree across the two readers.
In particular no chain can be erased by an absent first-page annotation. -/
def CellAt (image : File.Image) (v : PageView) (slot : CellView × Nat) (e : CellEvidence) : Prop :=
  match slot.1.payload? with
  | none => e = cell slot none
  | some body => ∃ full,
      Integrity.Overflow.PayloadAt (File.View.ofBytes image.source) (overflowGeometry image)
        v.page body.kind body.payloadStart body.length full ∧
      full.stop = body.stop ∧ full.pages.head? = body.firstOverflow? ∧
      e = cell slot (some (payload v.number body full))

def cell? (image : File.Image) (v : PageView) (slot : CellView × Nat) : Option CellEvidence :=
  match slot.1.payload? with
  | none => some (cell slot none)
  | some body => do
    let full ← body.readOverflow? (File.View.ofBytes image.source) (overflowGeometry image) v.page
    if full.stop = body.stop ∧ full.pages.head? = body.firstOverflow? then
      some (cell slot (some (payload v.number body full)))
    else none

end Image

/-- Source-bound annotations in pointer order, including every cell, its
ordinal, both local spans and any chain pages in link order. -/
def ImagePageAt (image : File.Image) (n : Nat) (p : PageEvidence) : Prop :=
  ∃ bytes v cells children,
    image.page? n = some bytes ∧ Local.Reads (.ofImage image) n bytes v ∧
    List.Forall₂ (Image.CellAt image v) v.cells.zipIdx cells ∧
    childrenOf v = some children ∧ p = Image.page v cells children

/-- Pure reference replay for one candidate page. It can materialize every
spill on the page and has no caller resource budget. -/
def imageEvidence? (image : File.Image) (n : Nat) : Option PageEvidence := do
  let localPage ← Local.readImage? image n
  let v := localPage.view
  let cells ← v.cells.zipIdx.mapM (Image.cell? image v)
  let children ← childrenOf v
  return Image.page v cells children

deriving instance DecidableEq for LogicalPage
deriving instance DecidableEq for OverflowEvidence
deriving instance DecidableEq for PayloadEvidence
deriving instance DecidableEq for CellEvidence
deriving instance DecidableEq for PageEvidence

/-- Check a supplied candidate without trusting the recursive assembler.
This strict reference profile re-reads every page and every spill. -/
def checkImage (image : File.Image) (root : Nat) (a : Assembly) : Bool :=
  decide (Layout root a) &&
    a.tree.pagesEvidence.all fun p => decide (imageEvidence? image p.number = some p)

end Silmaril.Formats.Sqlite.BTree.Rooted
