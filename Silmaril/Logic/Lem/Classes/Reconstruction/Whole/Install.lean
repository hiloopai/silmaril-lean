module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Lexical
public import Silmaril.Logic.Lem.Reconstruction.Whole.Union

/-! # Installer callbacks for the common whole-source reader -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole
open Core Elaboration Lem.Reconstruction.Expression
open Lem.Reconstruction.Whole (InstallReaderAt)

variable {t : Surface.Target} {r : Elaboration.Rules} {D : TypeModel}
    (inc : Component (Adapter.rules t) r D)

/-- The expression policy is fixed. Proposals receive the preceding
world and the two equalities threaded by the common reader. -/
def installWith (P : Profile r D)
    (ext : ∀ w hr hd ns ps, Read.Step w ns (P w hr hd ns ps).code (P w hr hd ns ps).ready)
    (fuel := 256) : InstallReaderAt (lawWith inc P) (some r) D :=
  fun {w s d pub} hr hd i =>
    (readWith? inc i.extension s d pub hr hd P (ext w hr hd s.visible) fuel).map
      fun a => ⟨a.2.installation, a.2.matches⟩

def install (fuel := 256) : InstallReaderAt (law inc) (some r) D :=
  installWith inc (classes inc) (fun _ hr hd ns ps => (propose inc hr hd ns ps fuel).step) fuel

def Lexical.install (p : Standard.Prepared t) (fuel := 256) :
    InstallReaderAt (lawWith p.classes (Lexical.profile p)) (some p.rules) p.types :=
  installWith p.classes (Lexical.profile p) (fun _ hr hd ns ps => (Lexical.proposer p hr hd ns ps fuel).step) fuel

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole
