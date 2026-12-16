module

public import Silmaril.SSA.AddressSimulation.Loop.Thms
public import Silmaril.SSA.RuleCorrespondence.Derived
import Silmaril.Proofs.SSA.AddressSimulation.Insert
import Silmaril.Proofs.SSA.AddressSimulation.Factor

/-! Discharge the removal premise by Krishnaswami's validated free/exhale
and havoc/free heap schemas. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.AddressSimulation.Proofs

open ResetSimulation Ref BaseStructure ResourceLaws Nom SepAlg Silmaril.SSA.FixIgnores
open SSA.Std RuleCorrespondence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k l : sig.LTy}
  {A : sig.Ty} {E : EffAlg (model N)} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}

/-- A refill of one mutable cell disappears when the next step
removes the cell. One typing of the arbitrary continuation suffices. -/
theorem discard_cell (g : EffectSubst E) (a : Tm sig .pure Γ (.base .loc))
    {P : Assn (model N) Γ} {ε : E.E Γ} {r : RTm (model N) Γ l .reg}
    (h : Der (baseSpecs N) E (.reg .part L r P ε)) :
    Der (baseSpecs N) E (.eqReg L
      (RTm.havoc (ptAny a) (.exhale .unit (ptAny a).wk r.wk))
      (.exhale .unit (ptAny a).wk r.wk) (P.star (ptAny a))) := by
  have d := drop_part g (ResetSimulation.Cell.cell_precise a) h
  have f : Der (baseSpecs N) E (.reg .part L (.op SEOp.free a r.wk)
      ((ptAny a).star P) (E.seq (E.act SEOp.free a) ε)) := by
    apply Der.op (Sg := baseSpecs N) (f := SEOp.free) a .unit (F := P)
    change Der _ E (.reg .part L.wk r.wk (Assn.emp.star P.wk) (E.wk ε))
    rw [SSA.Std.emp_star]
    exact weaken_nameFree g h .unit supp_punit
  have swap : (P.star (ptAny a)).Entails ((ptAny a).star P) :=
    fun _ _ ⟨p, q, hp, hq, j⟩ => ⟨q, p, hq, hp, join_comm j⟩
  have hf := f.conseq swap
  have e := derive (.freeExhale a r.wk) hf d
  have k := derive (.havocFree a r) (havoc_typed g (ResetSimulation.Cell.cell_precise a) hf) hf
  exact (havoc_cong g (ResetSimulation.Cell.cell_precise a) e.symmReg).transReg (k.transReg e)

variable {P : Assn (model N) (A :: Γ)}
  (a : Tm sig .pure (A :: Γ) (.base .loc))
  (hA : ∀ x : (model N).ty A, supp (𝔸 := N) x = ∅)

/-- Discharge local cancellation in the full validated heap theory. -/
theorem cell_absorbs (g : EffectSubst E) :
    Der (baseSpecs N) E (.eqLab (rest P)
      (hv (ptAny a) (remove (ptAny a) .stoup)) (remove (ptAny a) .stoup) (inv P (ptAny a))) := by
  have h : On (baseSpecs N) E WithoutReplaceInv (.lab .part (rest P) .stoup (rest P)) :=
    .stoup (by decide)
  exact absorb_of_jump g (Cell.cell_precise a) (discard_cell g a (toDer (call g h)))

/-- The smaller signature of ResetSimulation also suffices for an
argument with arbitrary support. Its tail is typed under the empty table. -/
theorem free_absorbs :
    Der (Cell.signature N) (HeapTypicality.effects N) (.eqLab (rest P)
      (hv (ptAny a) (remove (ptAny a) .stoup)) (remove (ptAny a) .stoup) (inv P (ptAny a))) := by
  have h : On (Std.specs N) (HeapTypicality.effects N) WithoutReplaceInv
      (.lab .part (rest P) .stoup (rest P)) := .stoup (by decide)
  exact absorb_of_jump (heapSubst N) (Cell.cell_precise a) (Cell.absorb a (toDer (call (heapSubst N) h)))

variable {t : RTm (model N) Γ (.prod k (.arr A)) (.lab (.arr A))}
  {s : RTm (model N) Γ l (.lab k)}

include hA in
/-- Derivability of M9 for an arbitrary single mutable cell, including
partial, nondeterministic bodies. No extra signature equations. -/
theorem fix_cell
    (hs : Der (baseSpecs N) (HeapTypicality.effects N) (.lab .part L s K))
    (ht : Der (baseSpecs N) (HeapTypicality.effects N) (.lab .part (.prod K (inv P (ptAny a))) t (inv P (ptAny a))))
    (hb : Der (baseSpecs N) (HeapTypicality.effects N) (.lab .part (.prod K (inv P (ptAny a))) (onBack (ptAny a) t) (inv P (ptAny a))))
    (hr : Der (baseSpecs N) (HeapTypicality.effects N) (.lab .part (.prod K (rest P)) (t.ssubst (back (ptAny a))) (inv P (ptAny a))))
    (eq : Der (baseSpecs N) (HeapTypicality.effects N) (.eqLab (.prod K (inv P (ptAny a)))
      (onBack (ptAny a) t) (hv (ptAny a) (onBack (ptAny a) t)) (inv P (ptAny a)))) :
    Der (baseSpecs N) (HeapTypicality.effects N) (.eqLab L (.fix s t) (hv (ptAny a) (.fix s t)) (inv P (ptAny a))) := by
  exact fix_remove (heapSubst N) (ResetSimulation.Cell.cell_precise a) hA (cell_absorbs a (heapSubst N))
    ⟨trivial, trivial⟩ hs ht hb hr eq

end SSA.AddressSimulation.Proofs
