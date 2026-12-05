module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.SrcCert.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.SrcCert.Thms

/-! # Regression: the two-request table, certified from source

Every hypothesis is checked on source syntax:
- the rows are the written block bodies (`hbody`, by `rfl`);
- the source check `wf` holds, by `decide`. Capture `x` is never written
  or shadowed, and `twoReqR`'s continuation reads only `p` and `x`;
- the typed elaboration of every row succeeds (`hsome`, by `rfl`);
- the stated state type `unit + unit` and all row types are enumerations.

**Carried data.**
- The certificates' pending counts are the source depths:
  `twoReqT.cert.pending = 1` and `splitT.cert.pending = 0`
  (`twoReqT_pending`, `splitT_pending`, through `cert_pending`).
- Their graphs are the elaborations (`cert_g`).

**The inherited RTL iff** (`twoReq_split_iff_source`) is the source-level
iff on these tables. Validity was derived in #8115. So
`twoReq_split_choiceObs_source` gives equal typed weak observations of the
actual mutable RTL runs. This holds for every total choice, every valuation
of `x`, and every pair of matching stores, and now uses only source
certificates.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.SrcExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.RunExample (PollOp)
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)
open ObserveExample (N)
open CertExample (twoReqR splitR twoReqW splitW capCtx exitD capCtx_enum)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem twoReqT_pending : twoReqT.cert.pending = 1 :=
  (SrcTable.cert_pending twoReqT).trans (by simp [Fin.sum_univ_succ, twoReqT, twoSrc, SrcRow.depth])

theorem splitT_pending : splitT.cert.pending = 0 :=
  (SrcTable.cert_pending splitT).trans (by simp [splitT, splitSrc, SrcRow.depth])

/-- **The source-level RTL iff on the two tables.** -/
theorem twoReq_split_iff_source :
    RepairedRegionValidity (false : Bool) (LambdaSSA.FiniteCFG.HasType.erase twoReqW.typed)
        (LambdaSSA.FiniteCFG.HasType.erase splitW.typed) ↔
      ∀ ch, ChoiceTotal false ch → ∀ ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) capCtx,
        ∀ store store' : ULift.{1} Nat → Value (ULift.{1} (RAtom Unit PollOp)),
          (∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store (![N 7] i)) →
          (∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store' (![N 7] i)) →
          choiceObs false ch twoReqR [N 9] store PE = choiceObs false ch splitR [N 9] store' PE :=
  compiledRegionValidity_iff_choiceObs_source CertExample.poll_visible (fun a b _ => Subsingleton.elim a b)
    capCtx_enum twoReqT splitT CertExample.twoReqR_readOnly' CertExample.splitR_readOnly' _ _

/-- **The actual mutable RTL runs agree**, from source certificates. -/
theorem twoReq_split_choiceObs_source (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch)
    (ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) capCtx)
    (store store' : ULift.{1} Nat → Value (ULift.{1} (RAtom Unit PollOp)))
    (hs : ∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store (![N 7] i))
    (hs' : ∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store' (![N 7] i)) :
    choiceObs false ch twoReqR [N 9] store PE = choiceObs false ch splitR [N 9] store' PE :=
  twoReq_split_iff_source.mp CertExample.twoReq_split_valid' ch htot ρ store store' hs hs'

end Silmaril.Isotope.Bridge.NamedFlat.SrcExample
