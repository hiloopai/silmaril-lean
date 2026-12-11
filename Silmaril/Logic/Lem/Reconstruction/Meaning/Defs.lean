module

public import Silmaril.Logic.Lem.Reconstruction.Source.Thms
public import Silmaril.Logic.Lem.Standard.Defs

/-! # Recover a Standard development directly from grammatical sources -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction
open Elaboration

/-- Supply a carrier plan, the located files in input order and a typed
candidate in dependency order. The result uses the existing shallow projections
and institutional semantics. No success of type inference is required. -/
def Batch.standard {t ss fs} (p : Standard.Prepared t) (b : Batch [] (World.start p.rules p.types))
    (syntaxOk : List.Forall₂ FileGrammar ss fs) (typed : b.Typed p.rules.target fs) : Standard.Linked t ss :=
  ⟨p, fs, parseSources_iff.mpr syntaxOk, b.recover typed⟩

end Silmaril.Logic.Lem.Reconstruction
