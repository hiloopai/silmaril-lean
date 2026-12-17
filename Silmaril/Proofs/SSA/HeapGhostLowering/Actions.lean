module

public import Silmaril.Proofs.SSA.HeapGhostLowering.Peel
import Silmaril.SSA.RuleCorrespondence.Derived

/-! Derive both endpoints before invoking the heap schemas. The fresh
reply and the two unit binders follow Silmaril's BaseS7 constructions. -/

public section
namespace SSA.HeapGhostLowering.Proofs
open Ref SSA.Std SepAlg BaseStructure BasePreservation Escape AllocationCongruence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {m : Mode} {L : LTyR (model N) Γ l} {P U V F : Assn (model N) Γ}
  {r t : RTm (model N) Γ l .reg} {ε : Fx}

local notation "E" => HeapTypicality.effects N
local notation "G" => RuleCorrespondence.baseSpecs N

theorem anyBlock (a : Tm sig .pure Γ Addr) : Blockable ((ptAny (𝔸 := N) a).wk (A := .unit)) :=
  of_key fun γ => ⟨(model N).val a γ, fun _ _ ⟨_, h⟩ => h.symm ▸ mem_dom_single _ _⟩

theorem cellBlock (a : Tm sig .pure Γ Addr) (v : Tm sig .pure Γ (.base .val)) :
    Blockable ((pt (𝔸 := N) a v).wk (A := .unit)) :=
  of_key fun γ => ⟨(model N).val a γ, fun _ _ h => h.symm ▸ mem_dom_single _ _⟩

theorem refillBlock (z : Refill U V r t) : Blockable (V.wk (A := .unit)) := by
  cases z with
  | exact _ _ _ b => exact b
  | write => exact cellBlock _ _
  | overwrite | free => exact anyBlock _

abbrev Result (m : Mode) (L : LTyR (model N) Γ l) (r t : RTm (model N) Γ l .reg) (P : Assn (model N) Γ)
    (ε : Fx) := WithHeap (.reg m L t P ε) ∧ WithHeap (.eqReg L r t P)

private theorem recover (d : WithHeap (.reg m L r P ε)) (b : WithHeap (.reg m L t P Fx.none))
    (e : WithHeap (.eqReg L r t P)) : Result m L r t P ε :=
  ⟨.eqEffectReg b e.symmReg (toMode_reg d (Mode.Below.part _)), e⟩

theorem takeName {u : RTm (model N) (Addr :: Γ) l .reg}
    (d : WithHeap (.reg m L (.inhale Addr .emp u) P ε))
    (h : WithHeap (.reg m L.wk u (Assn.emp.star P.wk) Fx.none)) :
    Result m L (.inhale Addr .emp u) (.new u) P ε := by
  rw [emp_star] at h
  have b := dropFlags (Der.new (𝓔 := E) (ε := Fx.none) (P := P) (.conseq h (fun _ _ x => x.1)))
  exact recover d b (.symmReg (.newInhale u (fun x => ⟨x, rfl⟩)
    (toMode_reg b (Mode.Below.part _)) (toMode_reg d (Mode.Below.part _))))

theorem allocate {u : RTm (model N) (Addr :: Γ) l .reg} {v : Tm sig .pure Γ (.base .val)}
    (d : WithHeap (.reg m L (expand v u) P ε))
    (h : WithHeap (.reg m L.wk u (((pt (.var .z) v.wk).star P.wk).and .fresh) Fx.none)) :
    Result m L (expand v u) (.op .alloc v u) P ε := by
  have ep : ((G).sp .alloc).postAt v .unit = pt (.var .z) v.wk := by
    ext ⟨γ, a⟩ w
    rw [mem_pt, Ref.val_var_z, Model.val_wk']
    rfl
  rw [← ep] at h
  have b := dropFlags (Der.opFresh (Sg := G) (𝓔 := E) (ε := Fx.none) (f := .alloc) v .unit rfl h)
  change WithHeap (.reg _ _ _ ((((specs N).sp .alloc).preAt v .unit).star P) _) at b
  rw [alloc_preAt, emp_star] at b
  exact recover d b (RuleCorrespondence.derive (.allocNew v u) b d).symmReg

private theorem put (a : Tm sig .pure Γ Addr) (v : Tm sig .pure Γ (.base .val))
    (d : WithHeap (.reg m L r ((pt a v).star F) Fx.none)) :
    WithHeap (.reg m L (.op .write (.pair a v) r.wk) ((ptAny a).star F) Fx.none) := by
  have ep : ((G).sp .write).postAt (.pair a v) .unit = (pt a v).wk := by
    ext ⟨γ, x⟩ w
    change w = Heap.single ((model N).val (.pair a v) γ).1 ((model N).val (.pair a v) γ).2 ↔ _
    rw [Model.val]
    rfl
  have pre : ((G).sp .write).preAt (.pair a v) .unit = ptAny a := by
    ext γ w
    change (∃ x, w = Heap.single ((model N).val (.pair a v) γ).1 x) ↔ _
    rw [Model.val]
    rfl
  rw [← pre]
  refine dropFlags (.op (𝓔 := E) (Sg := G) (f := .write) (ε := Fx.none) (.pair a v) .unit ?_)
  rw [ep]
  exact weaken_nameFree (heapSubst N) d .unit (fun _ => supp_punit _)

theorem refill (z : Refill U V r t) (d : WithHeap (.reg m L (exchange U V r) (U.star F) ε))
    (h : WithHeap (.reg m L r (V.star F) Fx.none)) : Result m L (exchange U V r) t (U.star F) ε := by
  cases z with
  | exact _ _ he _ =>
    exact recover d h (.exhaleInhale _ he (toMode_reg d (Mode.Below.part _)) (toMode_reg h (Mode.Below.part _)))
  | write a v u =>
    have b := put a v h
    exact recover d b (RuleCorrespondence.derive (.writeRefill a v r) b d).symmReg
  | overwrite a v u => exact recover d h (RuleCorrespondence.derive (.havocWrite a v u) d h)
  | free a u => exact recover d h (RuleCorrespondence.derive (.havocFree a u) d h)

end SSA.HeapGhostLowering.Proofs
