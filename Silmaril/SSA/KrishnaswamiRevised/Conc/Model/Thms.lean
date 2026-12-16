module

public import Silmaril.SSA.Krishnaswami.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Assn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.Parts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Model.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

variable {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

/-- A cell of the lock `v`, and nothing else; and the formula of the lock is precise
([syntax 3.11]).  So `release`, which gives up a part of the formula, gives up one part. -/
def cellARev (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool) (v : Tm S .pure Γ (.base T.lck))
    (R : FmlIn T Γ) : CAssn T Γ :=
  ⟨fun γ => {p | p.1 = cellAt q hq hq' s v R γ ∧ p.2 = Obs.none ∧ Precise T.sem (R.at γ)},
    fun π γ p hp => by
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨?_, h2, ?_⟩
    · show π • p.1 = _
      rw [h1, smul_cellAt]
    · rw [R.at_smul]
      exact h3.smul T.sem_smul π⟩

/-- What a cell says: the part is the cell, with no obligation token, and the formula of the lock
is precise. -/
theorem mem_cellA {q : ℚ} {hq : 0 < q} {hq' : q ≤ 1} {s : Bool} {v : Tm S .pure Γ (.base T.lck)}
    {R : FmlIn T Γ} {γ : I.env Γ} {p : LPart 𝔸 W T.Fml} :
    p ∈ (cellARev q hq hq' s v R).sat γ ↔
      p.1 = cellAt q hq hq' s v R γ ∧ p.2 = Obs.none ∧ Precise T.sem (R.at γ) := Iff.rfl

/-- `lock_q(v, R)`: a cell of the lock `v`, not held. -/
abbrev lockARev (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (v : Tm S .pure Γ (.base T.lck))
    (R : FmlIn T Γ) : CAssn T Γ := cellARev q hq hq' false v R

/-- `held_q(v, R)`: a cell of the lock `v`, held. -/
abbrev heldARev (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (v : Tm S .pure Γ (.base T.lck))
    (R : FmlIn T Γ) : CAssn T Γ := cellARev q hq hq' true v R

end Ref

end SSA
