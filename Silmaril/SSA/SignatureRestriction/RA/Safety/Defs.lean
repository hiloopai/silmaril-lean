module

public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.RelabelX.Thms
public import Silmaril.SSA.SignatureRestriction.Pool.Thms

/-! Reply names needed by the original continuation after a many-to-one renaming. -/

@[expose] public section

namespace SSA.SignatureRestriction.Viewed

open Nom RAV

variable {𝔸 W F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
  {U : ActSig.{0}} [∀ k, Nominal 𝔸 (U.Ret k)] {k : U.Kind}

/-- The extra action clause can promise that the reply's names are known.
This holds, for instance, for every clause with atom-free replies. -/
def RecordsReply (C : XCl 𝔸 U W F k) : Prop :=
  ∀ {a D V p K}, C.holds a D V p K →
    C.holds a D V p fun D' V' b p' => supp (𝔸 := 𝔸) b ⊆ D' ∧ K D' V' b p'

theorem recordsReply_of_empty (C : XCl 𝔸 U W F k) (hr : ∀ b : U.Ret k, supp (𝔸 := 𝔸) b = ∅) :
    RecordsReply C :=
  fun h => C.mono (fun _ _ b _ hb => ⟨(hr b).trans_le (Finset.empty_subset _), hb⟩) h

end SSA.SignatureRestriction.Viewed
