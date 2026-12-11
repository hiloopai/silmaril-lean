module

public import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read

/-! # Checking the remaining foreign premise at a scheduled field site -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Field.Whole
open Core Elaboration
open Reconstruction.Whole (Profile Alignment Reader)
variable {t : Surface.Target}

def supply? (P : Datatype.Adapter.Prepared) (t : Surface.Target) (A : Assignment)
    (w : World) (s : Scope) (p : Publication) :
    (node : Surface.DeclNode) → Option (PLift (IsDirective node ∧ Supplied P t A w s node p))
  | .directive (.asciiRep _ .field ..) => some ⟨.ascii, trivial⟩
  | .directive (.termRep _ .field _ _ (.operator ..))
  | .directive (.termRep _ .field _ _ .undefined) => some ⟨.term, trivial⟩
  | .directive (.termRep _ .field path xs (.replacement ⟨loc, .backend text⟩)) => do
    let q ← (subject P t s path xs (.replacement ⟨loc, .backend text⟩)).toOption
    if pub : p = annotateKey q.key then
      let b ← assign? A w t text q.args.input.result
      return ⟨.term, q, pub, ⟨b⟩⟩
    else none
  | .directive (.termRep _ .field _ _ (.replacement rhs)) =>
    if lem : tokenOnly (.replacement rhs) = false then
      some ⟨.term, by unfold Supplied; split <;> simp_all [tokenOnly]⟩
    else none
  | _ => none

def profile (P : Datatype.Adapter.Prepared) (t : Surface.Target) (A : Assignment) :
    Reconstruction.Whole.Profile :=
  { Profile.ordinary with install := contract P t A }

def alignment (P : Datatype.Adapter.Prepared) (t : Surface.Target) (A : Assignment) :
    Alignment (profile P t A) :=
  ⟨Alignment.ordinary.code, Alignment.ordinary.ok, law P t A⟩

/-- A successful check concerns exactly the supplied installation.
The callback never executes the operand or replaces a projection. -/
def readerWith {P : Datatype.Adapter.Prepared} {r : Rules} (own : Owns P r) (A : Assignment) :
    Reader (alignment P r.target A) (some r) where
  expression := (Reader.ordinary (some r)).expression
  install {w s d p} hr i :=
    (supply? P r.target A w s p d.val).map fun h =>
      ⟨readyAt i.extension hr (own _ _ _ _ _ h.down.1) i.justified h.down.2⟩

def reader (a : Standard.Prepared t) (A : Assignment) : Reader (alignment a.groups t A) (some a.rules) :=
  readerWith (.standard a) A

end Silmaril.Logic.Lem.Directives.Linker.Field.Whole
