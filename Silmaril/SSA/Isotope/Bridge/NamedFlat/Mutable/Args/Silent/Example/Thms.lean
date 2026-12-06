module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Silent.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Silent.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Silent.Example

/-! # Regression: a register carried through two silent hops

- `silentS'`, `staleS'`: both tables meet the fragment, from the sources:
  - `A` and `B` are visible and `S1` and `S2` are call-free;
  - the ranking `S1 = 2`, `S2 = 1` certifies the silent routes;
  - the entry `br A p` is visible.
- `silent_typed'`, `stale_typed'`, `silentR_accepted'`, `staleR_accepted'`:
  typed and accepted. Every packet carries the Boolean argument and `a`.
- `silent_contract'`: for every valuation of the entry argument and `a`, the
  compiled graph's two silent hops inline away by a LetIter derivation.
- `silent_stale_iff'`: the compiled iff with silent rows, instantiated. It
  covers both ordered exits `X` and `Y`.
- `choiceObs_silent_ne_stale'`: from `p = a = inl ()`, both runs ask
  `q((inl (), inl ()))`. After the reply `inr ()`, both pass `S1` and `S2`
  with no event. `silentR` then asks `q((inl (), inr ()))` with the `a`
  written at `A`, and `staleR` asks `q((inl (), inl ()))` with the stale
  packet.
- `silent_stale_invalid'`: hence the stale forwarded packet is not
  compiled-valid.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.SilentExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)

def silentS' : SilentSource Reg Reg QS silentR regs (N 10) rank := silentS
def staleS' : SilentSource Reg Reg QS staleR regs (N 10) rank := staleS

theorem silent_typed' : argsTypedD silentR exits regs ptys exitD (fun _ => none) = true := silent_typed
theorem stale_typed' : argsTypedD staleR exits regs ptys exitD (fun _ => none) = true := stale_typed
theorem silentR_accepted' :
    (compile silentR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true :=
  silentR_accepted
theorem staleR_accepted' :
    (compile staleR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true :=
  staleR_accepted

/-- **The derivable contraction of the two silent hops.** -/
theorem silent_contract'
    {g : LambdaSSA.FiniteCFG QS (CFG.Cyclic.Versioning.compile silentR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile silentR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (ρ : BoundEnv (CVal Unit QS) (regsβ ins)) :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (graphTm (g.bsubst (valσ (regsβ ins) ρ)) (argsR silentR regs ptys))
      (graphTm ((g.bsubst (valσ (regsβ ins) ρ)).inlineRowsAll
        (silentOrder (g.bsubst (valσ (regsβ ins) ρ))
          fun j => rank ((CFG.Cyclic.Versioning.compile silentR).blocks[j]).1)) (argsR silentR regs ptys))
      PE :=
  silent_contract accepted ρ

/-- **The compiled iff with two silent hops.** -/
theorem silent_stale_iff'
    {g : LambdaSSA.FiniteCFG QS (CFG.Cyclic.Versioning.compile silentR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QS (CFG.Cyclic.Versioning.compile staleR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile silentR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile staleR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QS) (regsβ ins),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QS)),
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) →
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) →
        choiceObs false ch silentR exits store PE = choiceObs false ch staleR exits store' PE :=
  silent_stale_iff accepted accepted' hg hg'

/-- **The written register is observed after two silent hops.** -/
theorem choiceObs_silent_ne_stale' (ch : Choice Unit QS) :
    choiceObs (false : Bool) ch silentR exits (fun _ => .inl .unit) PE ≠
      choiceObs (false : Bool) ch staleR exits (fun _ => .inl .unit) PE :=
  choiceObs_silent_ne_stale ch

/-- **The stale forwarded packet is not compiled-valid.** -/
theorem silent_stale_invalid'
    {g : LambdaSSA.FiniteCFG QS (CFG.Cyclic.Versioning.compile silentR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QS (CFG.Cyclic.Versioning.compile staleR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile silentR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile staleR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' :=
  silent_stale_invalid accepted accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat.SilentExample
