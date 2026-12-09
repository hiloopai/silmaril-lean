module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentEntry.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentEntry.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentEntry.Example

/-! # Regression: starting silently

- `entryS'`, `staleS'`: both tables meet the fragment, from the sources:
  - the entry `br S0 p` jumps to the silent `S0`, an entry row;
  - `S0` is call-free and jumps only to the visible `A` and `B`;
  - one rank suffices.
- `entry_typed'`, `stale_typed'`, `entryR_accepted'`, `staleR_accepted'`:
  typed and accepted.
- `entry_contract'`: for every valuation of the entry argument and `a`, the
  compiled graph is derivably entered by one jump to a visible block. The
  silent prefix (pure unpacking, the write `a := u`, the branch on `w`) is
  normalized away.
- `entry_stale_iff'`: the compiled iff with a silent entry, instantiated over
  both ordered exits.
- `choiceObs_entry_ne_stale'`: from `p = inr ()` and `a = inl ()`, the silent
  prefix writes `a := inr ()` and branches to `B`. `entryR`'s first request
  is `q((inr (), inr ()))`; `staleR` (no write) asks `q((inr (), inl ()))`.
- `entry_stale_invalid'`: hence dropping the silent write is not
  compiled-valid.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.SilentEntryExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)

def entryS' : SilentEntrySource Reg Reg QE entryR regs (N 10) rank entryRows := entryS
def staleS' : SilentEntrySource Reg Reg QE staleR regs (N 10) rank entryRows := staleS

theorem entry_typed' : argsTypedD entryR exits regs ptys exitD (fun _ => none) = true := entry_typed
theorem stale_typed' : argsTypedD staleR exits regs ptys exitD (fun _ => none) = true := stale_typed
theorem entryR_accepted' :
    (compile entryR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true :=
  entryR_accepted
theorem staleR_accepted' :
    (compile staleR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true :=
  staleR_accepted

/-- **The silent entry contracts to one jump to a visible block.** -/
theorem entry_contract'
    {g : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile entryR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile entryR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (ρ : BoundEnv (CVal Unit QE) (regsβ ins)) :
    ∃ (i : Fin (CFG.Cyclic.Versioning.compile entryR).blocks.length) (v : LetCase.LocallyNameless.Tm Empty QE 0),
      (entryR.blocks[i.val]'(by have := i.isLt; simpa [CFG.Cyclic.Versioning.compile] using this)).2.body.oneRequest =
        true ∧ isVal v = true ∧
      LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
        (graphTm (g.bsubst (valσ (regsβ ins) ρ)) (argsR entryR regs ptys))
        (graphTm ⟨.br (Fin.castAdd exits.length i) v, ((g.bsubst (valσ (regsβ ins) ρ)).inlineRowsAll
          (silentOrder (g.bsubst (valσ (regsβ ins) ρ))
            fun j => rank ((CFG.Cyclic.Versioning.compile entryR).blocks[j]).1)).block⟩ (argsR entryR regs ptys))
        PE :=
  entry_contract accepted ρ

/-- **The compiled iff with a silent entry.** -/
theorem entry_stale_iff'
    {g : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile entryR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile staleR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile entryR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile staleR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QE) (regsβ ins),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QE)),
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) →
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) →
        choiceObs false ch entryR exits store PE = choiceObs false ch staleR exits store' PE :=
  entry_stale_iff accepted accepted' hg hg'

/-- **The argument and the silently written register reach the first
request.** -/
theorem choiceObs_entry_ne_stale' (ch : Choice Unit QE) :
    choiceObs (false : Bool) ch entryR exits (upd (fun _ => .inl .unit) (N 10) (.inr .unit)) PE ≠
      choiceObs (false : Bool) ch staleR exits (upd (fun _ => .inl .unit) (N 10) (.inr .unit)) PE :=
  choiceObs_entry_ne_stale ch

/-- **Dropping the silent write is not compiled-valid.** -/
theorem entry_stale_invalid'
    {g : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile entryR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile staleR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile entryR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile staleR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' :=
  entry_stale_invalid accepted accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat.SilentEntryExample
