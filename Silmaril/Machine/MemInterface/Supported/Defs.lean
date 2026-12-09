module

public import Silmaril.Machine.MemInterface.Thms
public import Silmaril.Machine.MemInterface.V2.Free.Defs
public import Silmaril.Machine.MemInterface.V2.Restrict.Defs

/-!
# Supported command signatures and translation of requests

A predicate can select a group of opcodes or constrain particular operands. Selection
retains the reply family of the ambient signature. A selected command carries
a proof of support. Selection is static and needs no decision procedure.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface

namespace Interface

open CategoryTheory

/-- The signature of supported commands. -/
def select (I : Interface) (P : I.Cmd → Prop) : Interface :=
  ⟨{c // P c}, fun c => I.Reply c.val⟩

/-- Forget the support proof. Replies travel back unchanged. -/
def inclusion (I : Interface) (P : I.Cmd → Prop) : I.select P ⟶ I :=
  ⟨Subtype.val, fun _ r => r⟩

/-- Send a supported command to a larger family of supported commands. -/
def widen (I : Interface) {P Q : I.Cmd → Prop} (h : ∀ c, P c → Q c) :
    I.select P ⟶ I.select Q :=
  ⟨fun c => ⟨c.val, h c.val c.property⟩, fun _ r => r⟩

end Interface

namespace Supported

open V2.Free V2.StepCat

variable {I J : Interface} {A : Type}

/-- Interpret a request tree using the target's free handler pulled back along
`f`. Each target reply is adapted before the source continuation sees it. -/
def translate (f : Interface.Hom I J) (p : FreeI I A) : FreeI J A :=
  letI := V2.MonadInterface.restrict (M := FreeI J) f
  FreeI.interp p

/-- Sequential execution using the given total deterministic step handler. -/
def run (M : StepModel I) (p : FreeI I A) : M.State → A × M.State :=
  letI : V2.MonadImpl.MonadInterface I (StateM M.State) := ⟨M.toStateM⟩
  FreeI.interp (M := StateM M.State) p

end Supported
end Silmaril.Machine.MemInterface
