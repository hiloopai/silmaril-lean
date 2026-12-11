module

public import Silmaril.Logic.Lem.Reconstruction.Files
public import Silmaril.Logic.Lem.Surface.Lexer.Grammar.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Program.Defs

/-! # Mixed declaration grammar and extrinsic typing in the original input order -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction
open Elaboration

/-- The grammar constrains the original characters, every token and the
located declarations through EOF. No scanner or parser run is assumed. -/
def FileGrammar (src : String × String) (f : Surface.File) : Prop :=
  f.filename = src.1 ∧ f.source = src.2 ∧ f.decls ≠ [] ∧
    ∃ ts : Array Surface.Lexer.Token, Surface.Lexer.ScanSyntax {file := src.1} .adjacent src.2.toList (.ok ts.toList) ∧
      Surface.Parser.Series Eq (Surface.Parser.ProgramItem ts) 0 f.decls (ts.size - 1)

def Batch.FromSource {reg w} (b : Batch reg w) (t : Surface.Target) (ss : Sources) : Prop :=
  ∃ fs, List.Forall₂ FileGrammar ss fs ∧ b.Typed t fs

end Silmaril.Logic.Lem.Reconstruction
