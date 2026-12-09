module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.SrcCert.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Thms

/-! # The compiled validity iff from source certificates

A `SrcTable` certifies a written RTL table from its source rows. Its open
certified graph `T.cert` lives on the table's elaboration itself
(`cert_g`, by `rfl`). Its pending count is the sum of the source depths
(`cert_pending`).

**The source-level RTL iff** (`compiledRegionValidity_iff_choiceObs_source`).
Take two source-certified tables with the same captures. Assume:
- the captures are distinct and of enumeration type;
- the capture registers are read-only throughout every run (`ReadOnly`);
- the signature is fully visible.

Then the elaborations' compiled region validity holds iff, for every total
choice, every valuation and any stores matching it at the captures, the
actual mutable RTL runs have equal typed weak observations. This is #8115's
certified RTL iff, with the SSA certificates now supplied by the source
rows. No SSA certificate is written by hand.

**Not covered.** Writable captures, silent blocks, mixed pure signatures,
native RTL validity or refinement, and blocks outside the source row shape:
- requests inside `case` arms;
- continuations that read registers other than their state and the
  captures.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

section Cert

universe w

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α] {c : Nat}
  {e : CFG.Body V K Φ} {b : K × CFG.Block V K Φ} {bs : List (K × CFG.Block V K Φ)} {exits : List K}
  {captures : Fin c → V} {β : BoundCtx (Ty α) c} {D : Fin exits.length → Ty α}

/-- The certificate lives on the table's elaboration. -/
theorem SrcTable.cert_g (T : SrcTable V K α Φ e b bs exits captures β D) : T.cert.g = T.g := rfl

/-- **The pending count is the sum of the source depths.** -/
theorem SrcTable.cert_pending (T : SrcTable V K α Φ e b bs exits captures β D) :
    T.cert.pending = ∑ j, (T.rows j).depth :=
  Finset.sum_congr rfl fun j _ => SrcRow.toORow_depth' _ captures β T.R D _ _ _ (Option.some_get (T.hsome j)).symm

end Cert

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {V K : Type 1} [DecidableEq V] [DecidableEq K]
  [DecidableEq α]

/-- **Compiled validity iff for source-certified multi-request RTL tables.** -/
theorem compiledRegionValidity_iff_choiceObs_source (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {e e' : CFG.Body V K Φ} {b b' : K × CFG.Block V K Φ} {bs bs' : List (K × CFG.Block V K Φ)} {exits : List K}
    {c : Nat} {captures : Fin c → V} (hinj : Function.Injective captures)
    {β : BoundCtx (Ty α) c} (hβ : ∀ i, IsEnum (β.get i)) {D : Fin exits.length → Ty α}
    (T : SrcTable V K α Φ e b bs exits captures β D) (T' : SrcTable V K α Φ e' b' bs' exits captures β D)
    (hro : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) ⟨e, b :: bs⟩)
    (hro' : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) ⟨e', b' :: bs'⟩)
    (hg : LambdaSSA.Region.HasType β.toList T.g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType β.toList T'.g.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store (captures i)) →
        (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store' (captures i)) →
        choiceObs pe ch ⟨e, b :: bs⟩ exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch ⟨e', b' :: bs'⟩ exits store' (packedExitType (List.ofFn D)) :=
  compiledRegionValidity_iff_choiceObs_certified hvis ⟨e, b :: bs⟩ ⟨e', b' :: bs'⟩ exits captures hinj
    T.accepted T'.accepted hro hro' hβ T.cert T'.cert rfl rfl hg hg'

end Silmaril.Isotope.Bridge.NamedFlat
