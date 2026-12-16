module

public import Silmaril.SSA.KrishnaswamiRunTriples.RA.Atomic.StageSound.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageSound.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

public section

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

theorem proof_curC_noCell {V : RA.View 𝔸} {p : Mem 𝔸} (h : (over 𝔸).Cur V p) :
    CurC V ((p, emp) : CMem 𝔸 Fam) :=
  ⟨h, fun l c e => by
    have e' : (FMap.empty : FMap 𝔸 (ACell Fam)).val l = some c := e
    rw [FMap.val_empty] at e'
    cases e'⟩

theorem proof_aPart_run_triple [Nonempty T.Fml] {A : sig.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg}
    (hr : (aPart T app).ValidReg (.arr A Q φ) r P) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, ((((h, emp), emp), Obs.obs ⊤ ∅) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈
      P.sat (PUnit.unit : (interp 𝔸 Fam).env [])) :
    RPoolTripleV (machW 𝔸 Fam)
      (St.init (Tree.forget (r.den (PUnit.unit : (interp 𝔸 Fam).env []))))
      ((over 𝔸).upPre Pre) (plusW (exitQ Q (Obs.obs ⊤ ∅))) := by
  rintro V p g m ⟨hh, hcur⟩ hj
  obtain ⟨hnf, hex⟩ := xPart_run (besideW 𝔸 Fam)
    (atExtW ((erasure 𝔸 Fam).semUp T.sem) app) machW_equivariant machW_viewGrows hr
    (p := ((p, emp) : CMem 𝔸 Fam)) (g := ((g, emp) : CMem 𝔸 Fam))
    (z := ((m, emp) : CMem 𝔸 Fam)) (V := V) (hPre _ hh) (proof_curC_noCell hcur)
    ⟨hj, join_emp emp⟩ (atInv_emp rfl)
  refine ⟨hnf, fun B x V' m' he F => ?_⟩
  obtain ⟨B₁, x₁, V₁, m₁, pm, p', z₁, heq, hB, rfl, hj', ⟨f, hf⟩, hV, hq, hc⟩ :=
    hex B x V' m' he F
  exact ⟨B₁, x₁, V₁, p'.1, z₁.1, heq, hB, hj'.1, hV, pm, hq, hc, f.1, hf.1⟩

end RAV.Atomic

end SSA.Designated
