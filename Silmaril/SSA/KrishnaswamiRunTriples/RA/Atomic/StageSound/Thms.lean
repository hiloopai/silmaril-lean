module

public import Silmaril.SSA.KrishnaswamiRunTriples.RA.Atomic.StageSound.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunTriples.RA.Atomic.StageSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageSound.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV
open _root_.SSA.RAV.Atomic.Counting

open _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}
  {happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v}
  {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRuleD16 → Prop}

/-- A view that is current for a memory is current for it with no cell. -/
theorem curC_noCell {V : RA.View 𝔸} {p : Mem 𝔸} (h : (over 𝔸).Cur V p) :
    CurC V ((p, emp) : CMem 𝔸 Fam) :=
  proof_curC_noCell h

/-- **A closed region that is valid in the relation of the stage, on runs.**  On the machine of
the stage with the ghost step, from a memory `p · g` at a view `V` that is current for `p`, with
the erasure of `p` a heap of `Pre`, which with no cell, as a part with `obs(⊤, ∅)`, is in `P`: no
run of the RA pool faults, so there is no race and no `cas` on a location that is not atomic; and
each exit is an outcome `νB₁. (x₁, V₁, p' · g)` with `B₁` away from any finite set given, the
frame `g` the same memory, `V ≤ V₁`, and `p'` with the memory of a part `pm` of the main thread:
`V₁` is current for `pm`, and `(x₁, erase pm)` is in `Q`. -/
theorem aPart_run_triple [Nonempty T.Fml] {A : sig.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg}
    (hr : (aPart T app).ValidReg (.arr A Q φ) r P) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, ((((h, emp), emp), Obs.obs ⊤ ∅) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈
      P.sat (PUnit.unit : (interp 𝔸 Fam).env [])) :
    RPoolTripleV (machW 𝔸 Fam)
      (St.init (Tree.forget (r.den (PUnit.unit : (interp 𝔸 Fam).env []))))
      ((over 𝔸).upPre Pre) (plusW (exitQ Q (Obs.obs ⊤ ∅))) :=
  proof_aPart_run_triple hr hPre

/-- **The closed statement for the calculus of the stage, on runs.**  A closed program typed over
the specifications of the stage, by a derivation without `ro-inv` and `eq-effect`, has the triple
of the RA pool on the machine of the stage with the ghost step (`aPart_run_triple`). -/
theorem CDerOn.run_triple_atomic [Nonempty T.Fml] (hRo : ¬ Rl false .roInv)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab) {μ : Mode} {A : sig.Ty}
    {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : SSA.Lockset.Ref.CDerOn (aSpecs T app happ) 𝓔 Ax Rl (.reg μ (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, ((((h, emp), emp), Obs.obs ⊤ ∅) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈
      P.sat (PUnit.unit : (interp 𝔸 Fam).env [])) :
    RPoolTripleV (machW 𝔸 Fam)
      (St.init (Tree.forget (r.den (PUnit.unit : (interp 𝔸 Fam).env []))))
      ((over 𝔸).upPre Pre) (plusW (exitQ Q (Obs.obs ⊤ ∅))) :=
  aPart_run_triple (CDerOn.reg_valid_stage hRo hR hR' h) hPre

section Inst

variable {𝓔 : CEffAlg (iThr 𝔸)} {Ax : CAx (iThr 𝔸)}

/-- The closed statement for the calculus of the stage, at the instance. -/
theorem CDerOn.run_triple_inst (hRo : ¬ Rl false .roInv) (hR : ¬ Rl false .eqEffectReg)
    (hR' : ¬ Rl false .eqEffectLab) {μ : Mode} {A : sig.Ty} {Q : CAssn (iThr 𝔸) [A]} {φ : Fx}
    {P : CAssn (iThr 𝔸) []} {r : CTm (iThr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : SSA.Lockset.Ref.CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) 𝓔 Ax Rl (.reg μ (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre,
      ((((h, emp), emp), Obs.obs ⊤ ∅) : LPart 𝔸 (StW 𝔸 (Counting.IFam 𝔸)) (iThr 𝔸).Fml) ∈
        P.sat (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env [])) :
    RPoolTripleV (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget (r.den (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))))
      ((over 𝔸).upPre Pre) (plusW (exitQ Q (Obs.obs ⊤ ∅))) :=
  CDerOn.run_triple_atomic hRo hR hR' h hPre

end Inst

end RAV.Atomic

end SSA.Designated
