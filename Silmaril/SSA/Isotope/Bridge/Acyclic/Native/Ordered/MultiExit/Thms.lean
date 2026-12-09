module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExit.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FiniteExit.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExit

/-! # Native ordered replay at finite outward multi-exit interfaces: completeness

For written finite-exit structured λSSA `p q : FiniteExit Σ' L β` over the
test signature `TSig` at `TEff.pure`, with an ordered exit list
`L = List.ofFn E` (any finite length; payload types may repeat or be `empty`;
any bound context `β`):

- `FiniteExit.unpack_roundTrip`: **the native pack/unpack round trip**. The
  actual region `p.toSSA` at `L` is natively equal (`PureReplayEqv`) to its
  packed single-exit encoding `p.encode` (each branch tagged by its exit
  position in the nested sum `packedExitType L`) linked to the native decoder
  CFG (`unpackLink`);
- `ExitLe.sound`: native ordered replay at `L` gives native ordered validity
  of the actual regions (`OrderedRegionValidity` at `L`). An ordered step is
  single-exit `CodeLe` under the decoder, postcomposed in each model with the
  decoding map;
- `FiniteExit.valid_iff_encode`: **model-wise order reflection**. Validity at
  `L` is validity of the packed encodings: in every model the encoding is the
  native arrow followed by the label packing isomorphism
  (`FiniteExit.denote_encode`), and postcomposition with an isomorphism
  reflects the order;
- **`FiniteExit.exitLe_iff_valid`**: native ordered replay between the actual
  regions at `L` is exactly native ordered validity of the written multi-exit
  endpoints. `exitLe_iff_codeLe` / `exitLe_iff_refine`: exactly native ordered
  replay, or compiled refinement, of the packed encodings.

Scope: finite outward exit lists of written acyclic `FiniteExit` code (single
entry, outward exits only), `TSig`, `TEff.pure`. Exit identity is the
position in the list, so two exits of the same payload type are distinct
(`MultiExitExample`). No claim is made about cyclic or non-outward
interfaces, other signatures or other purity tests.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open Region (packedExitType)
open LetCase.LocallyNameless (Refinement)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "Q" => LetCase.Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

variable {n : Nat} {β : BoundCtx (Ty α) n}

omit [∀ k, Preorder (P k)] in
/-- **The native pack/unpack round trip** at the original exit list. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FiniteExit.unpack_roundTrip {L : LCtx (Ty α)} (p : FiniteExit Σ' L β) :
    PureReplayEqv TEff.pure β.toList p.toSSA (unpackLink L (p.encode.guardedSSA 0)) L :=
  unpack_roundTrip_proof p

theorem ExitLe.typed {L : LCtx (Ty α)} {r s : Region Σ'} (h : ExitLe β L r s) :
    Region.HasType β.toList r L ∧ Region.HasType β.toList s L :=
  exitLe_typed h

/-- **Native ordered replay at a finite exit list is sound.** -/
theorem ExitLe.sound {k : Nat} {E : Fin k → Ty α} {r s : Region Σ'} (h : ExitLe β (List.ofFn E) r s)
    (hr : Region.HasType β.toList r (List.ofFn E)) (hs : Region.HasType β.toList s (List.ofFn E)) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R hr hs :=
  exitLe_sound h hr hs

/-- Native ordered replay of the packed encodings replays natively between the
actual regions (through the round trip at both ends). -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FiniteExit.exitLe_of_codeLe {L : LCtx (Ty α)} {p q : FiniteExit Σ' L β}
    (h : CodeLe p.encode q.encode) : ExitLe β L p.toSSA q.toSSA :=
  (ExitLe.eqv p.unpack_roundTrip).trans ((ExitLe.unpack h).trans (ExitLe.eqv q.unpack_roundTrip.symm))

/-- **Model-wise order reflection through the label packing isomorphism.** -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FiniteExit.valid_iff_encode {k : Nat} {E : Fin k → Ty α} (p q : FiniteExit Σ' (List.ofFn E) β) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R p.toSSA_hasType q.toSSA_hasType ↔
      Morphism.SSAIter.OrderedRegionValidity TEff.pure R
        (L := fun _ : Fin 1 => packedExitType (List.ofFn E)) p.encode.endpoint.typed
        q.encode.endpoint.typed :=
  Native.valid_iff_encode p q

/-- **Completeness at finite outward exit lists**: native ordered replay between
the actual multi-exit regions is exactly native ordered validity of the
written multi-exit endpoints. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FiniteExit.exitLe_iff_valid {k : Nat} {E : Fin k → Ty α} (p q : FiniteExit Σ' (List.ofFn E) β) :
    ExitLe β (List.ofFn E) p.toSSA q.toSSA ↔
      Morphism.SSAIter.OrderedRegionValidity TEff.pure R p.toSSA_hasType q.toSSA_hasType :=
  ⟨fun h => h.sound _ _, exitLe_of_valid p q⟩

theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FiniteExit.exitLe_iff_codeLe {k : Nat} {E : Fin k → Ty α} (p q : FiniteExit Σ' (List.ofFn E) β) :
    ExitLe β (List.ofFn E) p.toSSA q.toSSA ↔ CodeLe p.encode q.encode :=
  (p.exitLe_iff_valid q).trans ((p.valid_iff_encode q).trans (CodeLe.iff_valid _ _).symm)

theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FiniteExit.exitLe_iff_refine {k : Nat} {E : Fin k → Ty α} (p q : FiniteExit Σ' (List.ofFn E) β) :
    ExitLe β (List.ofFn E) p.toSSA q.toSSA ↔
      Refinement TEff.pure Γ₀ Q β p.encode.toLetCase.1 q.encode.toLetCase.1 (packedExitType (List.ofFn E)) :=
  (p.exitLe_iff_codeLe q).trans (CodeLe.iff_refine _ _)

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
