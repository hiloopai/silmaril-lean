module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveExt.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveExt.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveExt.Example

/-! # Regression: a selected register that the source never mentions

**The support grows.**
- `c` is untouched by both sources (`ext_untouched'`, `write_untouched'`).
- The sources' support is `a` (`ext_supp'`), and the live-out table's is
  `a, c` (`ext_suppA'`).
- `c` gets its own initial input slot, quantified in the iff.

**Typing by weakening.**
- The sources are typed in their own layout `a` (`ext_typed'`). The
  residual exit invariant checks only `Y`'s selection `a` (`ext_inv'`).
- The live-out table is typed at `a, c` by `attach_typed_ext'`
  (`ext_attach_typed'`). The typings exist (`ext_write_typed'`).

**The supplied value is observed, and only `c`'s.**
- `request_indep'`: for every initial `c`, the run makes the same request
  `q((inl (), inl ()))`.
- `choiceObsLive_c_ne'`: with `p` and `a` fixed, varying `c` changes the
  observation, through `Y`'s exposed `c`.
- `choiceObsLive_ext_ne_write'`: with `c` fixed, the write to the old
  register `a` changes the observation, through `Y`'s exposed `a`.

Together these show that the new slot is not conflated with `a`.

**The iff.** `ext_write_iff'` instantiates the composed iff, with entry
packets in the expanded layout `p, a, c`. `ext_write_invalid'` concludes
that the pair is not compiled-valid.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.LiveExtExample

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic.LiveOut (attach)
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall CEvent Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)
local notation "PL" => packedExitType (List.ofFn (liveD exits exitD fields))

theorem ext_untouched' : Untouched extR (N 8) = true := ext_untouched
theorem write_untouched' : Untouched writeR (N 8) = true := write_untouched
theorem ext_supp' : (CFG.Cyclic.Versioning.registers extR).filter (fun reg => decide (reg ≠ N 10)) =
    regsS.map Prod.fst := ext_supp
theorem write_supp' : (CFG.Cyclic.Versioning.registers writeR).filter (fun reg => decide (reg ≠ N 10)) =
    regsS.map Prod.fst := write_supp
theorem ext_suppA' : (CFG.Cyclic.Versioning.registers (attach (liveNames fields) extR)).filter
    (fun reg => decide (reg ≠ N 10)) = regs.map Prod.fst := ext_suppA

def extL' : LiveSilentSource Reg Reg QE extR regs (N 10) rank entryRows (liveNames fields) := extL
def writeL' : LiveSilentSource Reg Reg QE writeR regs (N 10) rank entryRows (liveNames fields) := writeL

theorem ext_typed' : argsTypedD extR exits regsS ptys exitD (fun _ => none) = true := ext_typed
theorem write_typed' : argsTypedD writeR exits regsS ptys exitD (fun _ => none) = true := write_typed
theorem ext_inv' : liveInvD extR regsS ptys (oldFields extra fields) (fun _ => none) = true := ext_inv
theorem write_inv' : liveInvD writeR regsS ptys (oldFields extra fields) (fun _ => none) = true := write_inv
theorem ext_attach_typed' :
    argsTypedD (attach (liveNames fields) extR) exits regs ptys (liveD exits exitD fields) (fun _ => none) = true :=
  ext_attach_typed
theorem extR_accepted' : (compile (attach (liveNames fields) extR) exits
    (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := extR_accepted
theorem writeR_accepted' : (compile (attach (liveNames fields) writeR) exits
    (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := writeR_accepted

/-- **The prior request does not depend on `c`.** -/
theorem request_indep' (ch : Choice Unit QE) (c₀ : Value (ULift.{1} (RAtom Unit QE))) :
    ((.error ⟨QE.q, ((Sum.inl PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QE (.product UU UU))⟩, 1) :
      Except (CCall Unit QE) (CVal Unit QE PL) × FreeMonoid (CEvent Unit QE)) ∈
      choiceObsLive (false : Bool) ch extR exits (liveNames fields) (upd (fun _ => .inl .unit) (N 8) c₀) PL :=
  request_indep ch c₀

/-- **Varying the new register's initial value changes the observation.** -/
theorem choiceObsLive_c_ne' (ch : Choice Unit QE) :
    choiceObsLive (false : Bool) ch extR exits (liveNames fields) (upd (fun _ => .inl .unit) (N 8) (.inl .unit)) PL ≠
      choiceObsLive (false : Bool) ch extR exits (liveNames fields) (upd (fun _ => .inl .unit) (N 8) (.inr .unit)) PL :=
  choiceObsLive_c_ne ch

/-- **The old register is observed separately.** -/
theorem choiceObsLive_ext_ne_write' (ch : Choice Unit QE) :
    choiceObsLive (false : Bool) ch extR exits (liveNames fields) (upd (fun _ => .inl .unit) (N 8) (.inl .unit)) PL ≠
      choiceObsLive (false : Bool) ch writeR exits (liveNames fields) (upd (fun _ => .inl .unit) (N 8) (.inl .unit)) PL :=
  choiceObsLive_ext_ne_write ch

/-- **The composed iff**, with entry packets in the layout `p, a, c`. -/
theorem ext_write_iff'
    {g : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile (attach (liveNames fields) extR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile (attach (liveNames fields) writeR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) extR) exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) writeR) exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn (liveD exits exitD fields))) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QE) (regsβ (entryIns (N 10) UU (regsS ++ extra))),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QE)),
        StoreMatches (entryIns (N 10) UU (regsS ++ extra)) ρ store →
        StoreMatches (entryIns (N 10) UU (regsS ++ extra)) ρ store' →
        choiceObsLive false ch extR exits (liveNames fields) store PL =
          choiceObsLive false ch writeR exits (liveNames fields) store' PL :=
  ext_write_iff accepted accepted' hg hg'

/-- **The pair is not compiled-valid.** -/
theorem ext_write_invalid'
    {g : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile (attach (liveNames fields) extR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile (attach (liveNames fields) writeR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) extR) exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) writeR) exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn (liveD exits exitD fields))) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' :=
  ext_write_invalid accepted accepted' hg hg'

theorem ext_write_typed'
    {g : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile (attach (liveNames fields) extR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile (attach (liveNames fields) writeR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) extR) exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) writeR) exits (fun i => (ins.map Prod.fst)[i]) = some g') :
    LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn (liveD exits exitD fields)) ∧
      LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn (liveD exits exitD fields)) :=
  ext_write_typed accepted accepted'

end Silmaril.Isotope.Bridge.NamedFlat.LiveExtExample
