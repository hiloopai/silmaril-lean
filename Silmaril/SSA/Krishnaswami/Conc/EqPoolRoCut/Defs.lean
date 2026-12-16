module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolLawComm.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffStd.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffRo.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEqRo.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolRoCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolRoCut.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `discard`, `duplicate`, `commute-ro` for pools, with no hypothesis that is not proved
(notes/concurrent/theorems.md (L3) (c))

The three laws that hold by the effect `ro` (equations.md 4.10), for the pools of two regions.  The
premises are those of validity, not of typing: the read-only region has the effect clause at `ro`
(and, for `discard`, is valid in the total mode), and the two sides are valid.  Nothing here
mentions typing derivations, the laws `CLaw` or the interface of equations; those are in
`Conc/EqPoolRoCutLaw.lean`.

The proof is `Thread/PoolRoCut.lean`: the first segments of the two sides agree along frames with
the same ends, and such trees are equal as pools (`Pool.EquivS.of_cut`).  Equality at a type, the
bridge at thread trees and precise formulas are not used.

* `EffAt.roSeg`: the effect clause at `ro`, with the predicates of the model, says that the first
  segment is read-only and each of its ends is an exit (`EffAt.ro_ends`).
* `CValidRegT.not_diverges_cut`: a region valid in the total mode has a first segment with no run
  that diverges from the part alone.  `discard` uses it: its premise is in the total mode.
* `CRoReg c P`: at each part of `P`, the first segment of the tree of `c` is read-only and each of
  its ends is an exit.
* `CEffReg.roReg`: the effect clause at an effect that has `ro` gives it, with the predicates of
  effects of the model.
* `PoolEqAt.discard`, `PoolEqAt.duplicate`, `PoolEqAt.commuteRo`: the three laws.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy}

/-- The effect clause at `ro`, with the predicates of the model: the first segment is read-only,
and each of its ends is an exit. -/
theorem EffAt.roSeg {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW1 : NomSepAlg.W1 𝔸 W}
    {hL : ∀ a, I.mach.LocalAct a} {L : LTyR T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
    {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (h : EffAt (EffSem.std hE hI hW1 hL) .ro L γ D c q) (hqD : supp q.1 ⊆ D) :
    I.Mt.RoSeg D c q.1.1 :=
  ⟨(Machine.PiSafe.unfold h).seg, fun D' e h' hx => by
    obtain ⟨x, rfl, -⟩ := h.ro_ends hqD D' e h' hx
    exact ⟨x, rfl⟩⟩

/-- A region valid in the total mode: its first segment has no run that diverges from the part
alone. -/
theorem CValidRegT.not_diverges_cut (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {L : LTyR T.parts Γ l} {c : CTm T Γ l .reg} {P : CAssn T Γ}
    (hv : CValidRegT L c P) {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ)
    {D : Finset 𝔸} (hD : supp γ ⊆ D) (hqD : supp q.1 ⊆ D) :
    ¬ I.Mt.Diverges (Tree.cut (c.den γ)) q.1.1 := by
  obtain ⟨m, O, hmO⟩ := exists_allows q.2
  exact Machine.SafeDTot.not_diverges_cut (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
    trivial (hv γ q hq D hD hqD m O hmO) emp q.1.1 (join_emp _)

/-- The region `c` is read-only at each part of `P`: the first segment of its tree has `Ψ_ro`
there, and each of its ends is an exit. -/
def CRoReg (c : CTm T Γ k .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    I.Mt.RoSeg D (c.den γ) q.1.1

/-- The effect clause of a region, at an effect that has `ro`, with the predicates of effects of
the model: the region is read-only at each part of its precondition. -/
theorem CEffReg.roReg {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW1 : NomSepAlg.W1 𝔸 W}
    {hL : ∀ a, I.mach.LocalAct a} {L : LTyR T.parts Γ k} {c : CTm T Γ k .reg} {P : CAssn T Γ}
    {δ : Fx} (h : CEffReg (EffSem.std hE hI hW1 hL) L c P δ) (hδ : δ.has .ro) : CRoReg c P :=
  fun γ q hq D hD hqD => EffAt.roSeg (h .ro hδ γ q hq D hD hqD) hqD

end Ref

end SSA
