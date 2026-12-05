module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt

open Preexec CoreVariadic Silmaril.Logic.Smt

variable {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Core.Dynamics.Env}

abbrev Rows (p : Prepared file conversion fn o ambient) (thread : Nat) := (ids (p.preexec thread)).length

/-- `BodyRead.carrier` fixes the vertex order: initial create, ordinary store,
then load. The ordinary thread tag is shared by the two latter events. -/
def event (p : Prepared file conversion fn o ambient) (thread : Nat) (i : Fin (Rows p thread)) : ConcreteRC11.Event :=
  if i.val = 0 then p.global.event thread .create else
    if i.val = 1 then p.global.event thread .store else p.load.event thread

def span (p : Prepared file conversion fn o ambient) (thread : Nat) (i : Fin (Rows p thread)) : SameLoc.Span :=
  if i.val = 2 then p.span else p.global.span

def sites (p : Prepared file conversion fn o ambient) (thread : Nat) : ScalarRfSmt.Sites (Rows p thread) := fun i =>
  if i.val = 2 then p.site else if i.val = 1 then
    some ⟨.int, p.global.pointer.2.index, p.global.observed.lo, p.global.observed.hi⟩
  else none

/-- A checked numeric same-location matrix. The source-side pointer checks
were already performed by `BodyRead.prepare`. -/
structure Profile (p : Prepared file conversion fn o ambient) (thread : Nat) where
  loc : Cat.Matrix (Rows p thread)
  checked : SameLoc.build (fun i => (event p thread i).form.kind) (span p thread) = some loc

def profile (p : Prepared file conversion fn o ambient) (thread : Nat) : Option (Profile p thread) :=
  match h : SameLoc.build (fun i => (event p thread i).form.kind) (span p thread) with
  | none => none
  | some loc => some ⟨loc, h⟩

def Profile.metadata {p : Prepared file conversion fn o ambient} {thread : Nat} (g : Profile p thread) :
    PreexecSmt.Metadata (p.preexec thread) :=
  ⟨event p thread, g.loc, ⟨fun i => i.val == 0, fun _ _ => false, fun _ => false, fun _ => none, fun _ _ => false⟩⟩

def Profile.fixed {p : Prepared file conversion fn o ambient} {thread : Nat} (g : Profile p thread) :
    WitnessSmt.Fixed (Rows p thread) := g.metadata.fixed ()

/-- Unlike RF choices and clocks this is source data, not assignable by
an SMT model. In particular the unspecified create has no payload. -/
def values (p : Prepared file conversion fn o ambient) (thread : Nat) (z : Int) : ScalarValues (Rows p thread) :=
  ⟨fun i => if i.val = 2 then some z else none,
    fun i => if i.val = 1 then p.global.payload .store else none⟩

/-- The only additional variable is the integer result of the checked load.
The two writes do not get symbolic payload cells. -/
def readName : String := "global_read"
def readDecl : List (String × Ty) := [(readName, .int)]
def declarations (n : Nat) : List (String × Ty) := WitnessSmt.declarations n ++ readDecl

def Sorted (n : Nat) (ρ : Model) : Prop :=
  (declarations n).all (fun d => (ρ d.1).hasSort d.2) = true

def inputs (p : Prepared file conversion fn o ambient) (thread : Nat) (active : Fin (Rows p thread) → Bool) :
    CoreCopySmt.Inputs (Rows p thread) :=
  { CoreCopySmt.Inputs.literals active (values p thread 0) with readResult := fun _ => .var readName }

def Profile.assertions {p : Prepared file conversion fn o ambient} {thread : Nat} (g : Profile p thread) : List Term :=
  WitnessSmt.assertions (ScalarRfSmt.gateFixed (sites p thread) g.fixed) ++
    ScalarRfSmt.rfAssertions (sites p thread) g.fixed (inputs p thread g.fixed.active)

def Profile.script {p : Prepared file conversion fn o ambient} {thread : Nat} (g : Profile p thread) : Script :=
  CatSmt.script (declarations (Rows p thread)) g.assertions

def Profile.Bounded {p : Prepared file conversion fn o ambient} {thread : Nat} (g : Profile p thread)
    (w : WitnessSmt.Choices (Rows p thread)) (z : Int) : Prop :=
  WitnessSmt.Passes (ScalarRfSmt.decodedFixed (sites p thread) g.fixed (values p thread z)) w

def encode {n : Nat} (w : WitnessSmt.Choices n) (z : Int) : Model :=
  fun s => if s = readName then .int z else WitnessSmt.encode w s

def Profile.decodedMetadata {p : Prepared file conversion fn o ambient} {thread : Nat} (g : Profile p thread)
    (z : Int) : PreexecSmt.Metadata (p.preexec thread) :=
  { g.metadata with value := (ScalarRfSmt.decodedFixed (sites p thread) g.fixed (values p thread z)).value }

def Profile.candidate {p : Prepared file conversion fn o ambient} {thread : Nat} (g : Profile p thread)
    (w : WitnessSmt.Choices (Rows p thread)) (z : Int) : ConcreteRC11.Candidate (Rows p thread) :=
  (g.decodedMetadata z).candidate w

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt
