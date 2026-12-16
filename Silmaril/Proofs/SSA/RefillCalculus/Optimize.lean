module

public import Silmaril.SSA.RefillCalculus.Heap.Thms

import Silmaril.Proofs.SSA.RefillCalculus.Heap

/-! Derive the three reset equations and three successive update
optimizations of Neel Krishnaswami's λ_lab, base §§4.7–8. -/

public section

namespace SSA.RefillCalculus.Proofs

open Nom SepAlg Ref SSA.Std BaseStructure
open ResetSimulation.Cell (cell_precise)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : sig.LTy}
  {E : EffAlg (model N)} {L : LTyR (model N) Γ k} {r s : RTm (model N) Γ k .reg}
  {P Q F : Assn (model N) Γ}

private theorem with_frame (h : P.Entails Q) : (P.star F).Entails (Q.star F) :=
  fun γ _ ⟨p, q, hp, hq, j⟩ => ⟨p, q, h γ hp, hq, j⟩

private theorem input (h : P.Entails Q) (d : TypReg L r (Q.star F)) : TypReg L r (P.star F) :=
  ((validReg_none_iff.mpr d).conseq (with_frame h)).typ

private theorem put_cong (g : EffectSubst E) (h : Der (heap N) E (.eqReg L r s (P.star F))) :
    Der (heap N) E (.eqReg L (put P r) (put P s) F) := by
  exact Der.congInhale (weaken_nameFree g h .unit supp_punit)

private theorem take_cong (g : EffectSubst E) (hp : Silmaril.SSA.FixIgnores.Precise P)
    (h : Der (heap N) E (.eqReg L r s F)) :
    Der (heap N) E (.eqReg L (take P r) (take P s) (P.star F)) := by
  have hw := weaken_nameFree g h .unit supp_punit
  exact Der.congExhale .unit hp (Der.conseqEq hw (fun _ _ x => x.1))

private theorem disposable (hp : Silmaril.SSA.FixIgnores.Precise P) (h : Q.Entails P)
    (room : P.Room (Q.wk (A := .unit))) (d : TypReg L (take P r) (P.star F)) :
    Der (heap N) E (.eqReg L (take P (put Q (take P r))) (take P r) (P.star F)) := by
  have pre : (P.star F).Entails (P.star .top) :=
    fun _ _ ⟨p, q, h, _, j⟩ => ⟨p, q, h, Set.mem_univ _, j⟩
  exact derive (Sg := primitives N) (.vacated P Q P r pre hp hp h room) d

-- A later step beginning with removal makes an earlier refill redundant.
private theorem erase (g : EffectSubst E) (hp : Silmaril.SSA.FixIgnores.Precise P) (h : Q.Entails P)
    (room : P.Room (Q.wk (A := .unit))) (later : Der (heap N) E (.eqReg L s (take P r) (P.star F))) :
    Der (heap N) E (.eqReg L (take P (put Q s)) s (P.star F)) := by
  have e := take_cong g hp (put_cong g (later.conseqEq (with_frame h)))
  exact e.transReg ((disposable hp h room (heap_sound later).2.1.typ).transReg later.symmReg)

variable (g : EffectSubst E) (a : Tm sig .pure Γ (.base .loc)) (v u : Tm sig .pure Γ (.base .val))

include g in
private theorem reset_before
    (e : Der (heap N) E (.eqReg L s (take (ptAny a) r) ((ptAny a).star F))) :
    Der (heap N) E (.eqReg L (RTm.havoc (ptAny a) s) s ((ptAny a).star F)) := by
  rw [havoc_eq]
  exact erase g (cell_precise a) (fun _ _ h => h) (fun _ p hp _ w j => ⟨.unit, p, hp, w, j⟩) e

include g in
private theorem store_before
    (e : Der (heap N) E (.eqReg L s (take (ptAny a) r) ((ptAny a).star F))) :
    Der (heap N) E (.eqReg L (store a v s) s ((ptAny a).star F)) := by
  have sub := pt_entails_ptAny (𝔸 := N) a v
  have z := write_expansion (E := E) a v (input sub (heap_sound e).1.typ)
  exact z.transReg (erase g (cell_precise a) sub (ResourceLaws.cell_room a v) e)

/-- A later refill can overwrite an arbitrary first payload. -/
theorem write_havoc (h : TypReg L r ((ptAny a).star F)) :
    Der (heap N) E (.eqReg L (store a v (RTm.havoc (ptAny a) r))
      (RTm.havoc (ptAny a) r) ((ptAny a).star F)) := by
  rw [havoc_eq]
  have hp := cell_precise (N := N) a
  have sub := pt_entails_ptAny (𝔸 := N) a v
  have d := take_type hp (put_type h)
  exact (write_expansion a v (input sub d)).transReg
    (disposable hp sub (ResourceLaws.cell_room a v) d)

include g in
/-- Erase a preceding reset when writing the same cell. -/
theorem havoc_write (h : TypReg L r ((pt a v).star F)) :
    Der (heap N) E (.eqReg L (RTm.havoc (ptAny a) (store a v r)) (store a v r) ((ptAny a).star F)) := by
  exact reset_before g a (write_expansion a v h)

include g in
/-- Erase a preceding reset when freeing the same cell. -/
theorem havoc_free (h : TypReg L r F) :
    Der (heap N) E (.eqReg L (RTm.havoc (ptAny a) (free a r)) (free a r) ((ptAny a).star F)) := by
  exact reset_before g a (free_expansion a h)

include g in
/-- Keep only the last write. -/
theorem write_write (h : TypReg L r ((pt a u).star F)) :
    Der (heap N) E (.eqReg L (store a v (store a u r)) (store a u r) ((ptAny a).star F)) := by
  exact store_before g a v (write_expansion a u h)

include g in
/-- Erase the final write before freeing. -/
theorem write_free (h : TypReg L r F) :
    Der (heap N) E (.eqReg L (store a v (free a r)) (free a r) ((ptAny a).star F)) := by
  exact store_before g a v (free_expansion a h)

include g in
/-- Allocate the final payload directly. The continuation can use
the allocated address. No closedness assumption on either payload. -/
theorem alloc_write {t : RTm (model N) (.base .loc :: Γ) k .reg}
    (h : TypReg L.wk t ((pt (.var .z) u.wk).star F.wk)) :
    Der (heap N) E (.eqReg L (.op SEOp.alloc v (store (.var .z) u.wk t)) (.op SEOp.alloc u t) F) := by
  let x : Tm sig .pure (.base SBase.loc :: Γ) (.base .loc) := .var .z
  have write := write_expansion (E := E) x u.wk h
  have sub := pt_entails_ptAny (𝔸 := N) x v.wk
  have start := alloc_expansion (E := E) v (input sub (heap_sound write).1.typ)
  have finish := alloc_expansion (E := E) u h
  have body := put_cong g (write.conseqEq (with_frame sub))
  have exchange := Der.congNew (P := F) (body.conseqEq (fun _ _ y => y.1))
  have available := (FreshRefill.available_one _).mpr (ResourceLaws.fresh_room (𝔸 := N) v)
  have schema := Schema.generated (F := F) 1 (pt x v.wk) (ptAny x) (put (pt x u.wk) t)
    (cell_precise x) sub available
  have cancel := derive (Sg := primitives N) (E := E) schema (heap_sound finish).2.1.typ
  exact start.transReg (exchange.transReg (cancel.transReg finish.symmReg))

end SSA.RefillCalculus.Proofs
