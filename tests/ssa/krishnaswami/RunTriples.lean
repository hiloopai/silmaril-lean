module

import Silmaril.SSA.KrishnaswamiRunTriples.RA.Atomic.StageSound.Thms
import Silmaril.SSA.KrishnaswamiRunTriples.Std.EqPoolRLaws.Thms

/-!
Clients of Neel Krishnaswami's RA run triple and SC pool laws.
See `docs/ssa/ssa-v2/krishnaswami-run-triples.md`.
-/

namespace SSA.Designated.RAV.Atomic
open Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.RAV.Atomic _root_.SSA.RAV
open _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

-- Use the singleton precondition of the actual starting part. The frame is arbitrary.
example {𝓔 : CEffAlg (iThr 𝔸)} {Ax : CAx (iThr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hRo : ¬ R false .roInv) (hR : ¬ R false .eqEffectReg) (hL : ¬ R false .eqEffectLab)
    {μ : Mode} {A : sig.Ty} {Q : CAssn (iThr 𝔸) [A]} {φ : Fx} {P : CAssn (iThr 𝔸) []}
    {r : CTm (iThr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : SSA.Lockset.Ref.CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) 𝓔 Ax R
      (.reg μ (.arr A Q φ) r P ε))
    {V : RA.View 𝔸} {p g m : Mem 𝔸} (hj : Join p g m) (hc : (over 𝔸).Cur V p)
    (hp : (((((over 𝔸).erase p, emp), emp), Obs.obs ⊤ ∅) :
        LPart 𝔸 (StW 𝔸 (Counting.IFam 𝔸)) (iThr 𝔸).Fml) ∈ P.sat PUnit.unit) :
    ¬ RPoolFaults (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget (r.den PUnit.unit)), Views.init V) m := by
  have ht := CDerOn.run_triple_inst hRo hR hL h (Pre := {(over 𝔸).erase p})
    (by rintro _ rfl; exact hp)
  exact (ht V p g m ⟨rfl, hc⟩ hj).1

-- The view is current for a witness inside the returned memory.
example {Fam : Type} [Nominal 𝔸 Fam] {X Fml : Type} [Nominal 𝔸 Fml]
    {Q : Set (X × Part 𝔸 (StW 𝔸 Fam) Fml)} {x : X} {V : RA.View 𝔸} {p : Mem 𝔸}
    (h : (x, V, p) ∈ plusW Q) :
    ∃ pm : APart 𝔸 Fam Fml, (x, (erasure 𝔸 Fam).eraseP pm) ∈ Q ∧
      CurC V pm.1 ∧ Sub pm.1.1 p := h

end SSA.Designated.RAV.Atomic

namespace SSA.Designated.SC.Std

-- Reverse the allocation/read/free optimization, retaining both directions of stuckness.
example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] :
    PoolEqAtR exit7 (prog3 (𝔸 := 𝔸)) (Ref.obsA (thr 𝔸) [] ⊤ ∅) := by
  intro γ q hq D hγ hp
  obtain ⟨hf, hb⟩ := prog3_poolR_proved.2.2 γ q hq D hγ hp
  exact ⟨hb, hf⟩

end SSA.Designated.SC.Std
