module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Operational
public import Silmaril.SSA.IndexedLambdaSSA.Institution.Observations

/-!
# Agreement with the existing native observational institution

All native models are allowed. The scoped institution varies the number
of captures and fixes the opcode alphabet and number of exits.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested.Scopes

open CategoryTheory Silmaril.Logic.Institution
open Silmaril.Isotope.Institution.Observational Silmaril.Isotope.Morphism.SSAIter
open Observations (Scoped scopedSplit)

universe u v w
variable {p : Profile} {Φ : Type u} {l n : Nat} (M : Model.{u,v,w} Φ n)

def written (a : Scoped p Φ l n) : Set (Observation (Jump M.α) M.σ) :=
  let run := (runs M.instr M.faults M.prim).region (envOfBound M.bound) a.val
  {o | o.Holds run.returns run.faults run.diverges}

theorem written_eq (a : Scoped p Φ l n) :
    written M a = ssaBeh l M ((scopedSplit p Φ l n).expand a) := by
  unfold written
  rw [region_eq]
  rfl

/-- Descend the written judgment, identifying only identical expansions. -/
def behaviour (p : Profile) (Φ : Type u) (l : Nat) : Behaviour.{u,v,w} Φ where
  Prog n := (scopedSplit p Φ l n).Classes
  Out := Jump
  beh M := Quotient.lift (written M) fun a b h =>
    (written_eq M a).trans ((congrArg (ssaBeh l M) h).trans (written_eq M b).symm)

theorem behaviour_eq (a : (scopedSplit p Φ l n).Classes) :
    (behaviour p Φ l).beh M a = (Observations.regions p Φ l).beh M a :=
  Quotient.inductionOn a (written_eq M)

theorem sat (s : Silmaril.Logic.Institution.Observational.Sentence (scopedSplit p Φ l n).Classes) :
    ((behaviour p Φ l).room n).Sat (.mk M) s ↔
      ((lambdaSSA Φ l).room n).Sat (.mk M) (s.map (scopedSplit p Φ l n).equiv) := by
  change s.Holds ((behaviour p Φ l).beh M) ↔ _
  rw [funext (behaviour_eq M)]
  cases s <;> rfl

/-- Both equation and refinement sentences round trip. Signature and
model functors are identities, as required by the discrete native rooms. -/
def iso (p : Profile) (Φ : Type u) (l : Nat) :
    Iso (C := CoIns) (behaviour.{u,v,w} p Φ l).inst (lambdaSSA.{u,v,w} Φ l).inst :=
  IndexedProducts.coInsIso (Discrete.natIso fun n => IndexedProducts.roomIso
    (Observations.sentenceEquiv (scopedSplit p Φ l n.as).equiv) (Iso.refl _) (fun m a => (sat m.as a).symm))

end Silmaril.SSA.IndexedLambdaSSA.Nested.Scopes
