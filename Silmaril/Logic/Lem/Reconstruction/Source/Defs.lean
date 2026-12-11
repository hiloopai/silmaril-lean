module

public import Silmaril.Logic.Lem.Reconstruction.Files
public import Silmaril.Logic.Lem.Surface.Parser.Program.Defs

/-! # Mixed declaration grammar and extrinsic typing in the original input order -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction
open Elaboration

/-- Only the lexer result is operational here. The original source and
all locations are constrained by the complete token grammar. -/
def FileGrammar (src : String × String) (f : Surface.File) : Prop :=
  f.filename = src.1 ∧ f.source = src.2 ∧ f.decls ≠ [] ∧
    ∃ ts, Surface.Lexer.tokenize src.1 src.2 = .ok ts ∧
      Surface.Parser.Series Eq (Surface.Parser.ProgramItem ts) 0 f.decls (ts.size - 1)

def Batch.FromSource {reg w} (b : Batch reg w) (t : Surface.Target) (ss : Sources) : Prop :=
  ∃ fs, List.Forall₂ FileGrammar ss fs ∧ b.Typed t fs

end Silmaril.Logic.Lem.Reconstruction
