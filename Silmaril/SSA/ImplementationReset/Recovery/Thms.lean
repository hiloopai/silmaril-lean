module

public import Silmaril.SSA.ImplementationReset.Recovery.Defs
import Silmaril.Proofs.SSA.ImplementationReset.Recovery

/-! Undo a typed reset using stoup-let congruence twice. -/

public section

namespace SSA.Ref.ImplementationReset.Recovery

open Nom ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l}
    {r s : RTm I Γ l .reg} {P : Assn I Γ} {F : Syntax I} {E D : EffAlg I}
    {G : Effects F E D} {U V : Specs I}

/-- A decoder need only be a left inverse relative to this label contract. -/
theorem cancel (w : Recoverable V D L r s P) : Der V D (.eqReg L r s P) :=
  Proofs.cancel w

/-- For example, both exits of a pair can be sent back to the same label.
This decodes an injection, even though the decoder is not invertible. -/
theorem firstExit {a b a' b' : D.E Γ}
    (hr : Der V D (.reg .part L r P a)) (hs : Der V D (.reg .part L s P b))
    (hr' : Der V D (.reg .part (.prod L L) (r.ssubst (.fst .stoup)) P a'))
    (hs' : Der V D (.reg .part (.prod L L) (s.ssubst (.fst .stoup)) P b'))
    (eq : Der V D (.eqReg (.prod L L) (r.ssubst (.fst .stoup)) (s.ssubst (.fst .stoup)) P)) :
    Der V D (.eqReg L r s P) :=
  cancel (.mk (.fst .stoup) (.pair .stoup .stoup) (.fst (.pair .stoup .stoup))
    (.andBeta1 (.fst (.pair .stoup .stoup)) .stoup) hr hs hr' hs' eq)

/-- Recover the exact axiom obligations while retaining all other H1–H3 tests. -/
theorem restore (H : Rules G (withoutAxioms U) V) (ax : Images F D U V) : Rules G U V :=
  Proofs.restore H ax

/-- A sufficient condition on generators for arbitrary derivations, including
typings that themselves depend on equations. No restriction on continuations. -/
theorem preserve (H : Rules G (withoutAxioms U) V) (ax : Images F D U V)
    {j : Judg I E} (d : Der U E j) : Der V D (G.judgement j) :=
  ImplementationMaps.preserve (restore H ax) d

end SSA.Ref.ImplementationReset.Recovery
