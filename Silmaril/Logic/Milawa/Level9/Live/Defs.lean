module

public import Silmaril.Logic.Milawa.Level9.Typed.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Defs

@[expose] public section

namespace Silmaril.Milawa.Level9.Live

open ClauseRewrite.Live (Control urewrite)
open OrderedRewrite (Batch)
open Level1 (Appeal)

structure Computation where
  traces : List Level8.Trace
  steps : Batch

/-- Recompute RW.WORLD-UREWRITE-LIST in forward order, retaining the slow
traces used by the checked builder. -/
def compute (ctx : Context) (worlds : List World) (index : Nat) (theory : String)
    (original : List Term) : Option Computation := do
  let world ← World.resolve ctx index worlds
  if !original.all (Level8.termAtbl ctx) then none else
  let control := Control.fromWorld ctx world theory
  let traces ← original.mapM (fun term => urewrite control world.urwn term true)
  let steps ← Batch.ofList (Typed.forwardSteps traces [] [])
  return ⟨traces, steps⟩

def Computation.claimsGuard (computed : Computation) (ctx : Context) (original result : List Term)
    (goal : Formula) (claims : List Formula) : Bool :=
  match Level8.clause result, Level8.clause result.reverse with
  | some forward, some backward =>
    (Level8.clause original == some goal) &&
      (computed.traces.map (·.header.lhs) == original) &&
      (computed.traces.map (·.header.rhs) == result) && (claims == [forward]) &&
      (computed.steps.goal == goal) && (computed.steps.premises.residual == some backward) &&
      computed.steps.premises.forced.isEmpty && computed.steps.claimGuard ctx [backward]
  | _, _ => false

def claimsGuard (ctx : Context) (worlds : List World) (index : Nat) (theory : String)
    (original result : List Term) (goal : Formula) (claims : List Formula) : Bool :=
  match compute ctx worlds index theory original with
  | none => false
  | some computed => computed.claimsGuard ctx original result goal claims

def Computation.build (computed : Computation) (ctx : Context) (result : List Term)
    (child : Appeal) : Option Appeal :=
  computed.steps.build ctx [Typed.reverseResidual child result []]

end Silmaril.Milawa.Level9.Live
