module

public import Silmaril.SSA.TypedCompleteness.Permissive.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Syntax

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Permissive.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open SSA.Conservativity.Sequential (embed)
open Silmaril.SSA.RestrictiveExits.Sequential (lift_heap equation Typed)
open SSA.TypedCompleteness.Proofs (realize_wk)

variable {l k : sig.LTy}

theorem embed_eq {p : sig.CTy} (t : LTm sig Γ l p) :
    embed (model N) t = realize (model N) t := by
  induction t <;> simp only [embed, realize, *]

theorem lift_real {r s : Reg sig Γ l} {m : Mode} {ε : Fx} {L : LTyR (model N) Γ l}
    {P : Assn (model N) Γ} (e : LEqv r s)
    (d : Der (specs N) (effects N) (.reg m L (realize (model N) r) P ε)) :
    Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) := by
  rw [← embed_eq] at d
  have h := lift_heap e (show Typed (specs N) (effects N) m L r P from ⟨_, d⟩)
  simpa only [equation, embed_eq] using h

-- As in RestrictiveExits.Sequential, take one round and ignore the
-- recursive label. The equation in the square may now be any derived
-- heap equation, including one proved by replacement.
private def body (t : Lbl sig Γ l k) : Lbl sig Γ (.prod l k) k := .slet (.fst .stoup) t
private def once (t : Lbl sig Γ l k) : Lbl sig Γ l k := .fix .stoup (body t)

private theorem reduce (t : Lbl sig Γ l k) : LEqv (once t) t := by
  have e : LEqv (.slet .stoup t) (t.ssubst .stoup) := .slet_beta _ _
  rw [LTm.ssubst_stoup] at e
  exact .trans (.fix_beta _ _) (.trans (.slet_congr (.fst_pair _ _) (.refl t)) e)

private theorem unwind {t : Lbl sig Γ l k} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
    (h : Der (specs N) (effects N) (.lab .part L (realize (model N) t) M)) :
    Der (specs N) (effects N) (.eqLab L (realize (model N) t) (realize (model N) (once t)) M) := by
  rw [← embed_eq] at h
  have d := lift_heap (.symm (reduce t)) (show Typed (specs N) (effects N) .part L t M from h)
  simpa only [equation, embed_eq] using d

variable {L : LTyR (model N) Γ (.arr A)} {P : Assn (model N) Γ}

private theorem labels {t s : Lbl sig Γ (.arr A) (.arr .unit)}
    (hr : Der (specs N) (effects N) (.lab .part L (realize (model N) t) (.arr .unit P.wk .none)))
    (hs : Der (specs N) (effects N) (.lab .part L (realize (model N) s) (.arr .unit P.wk .none)))
    (eq : Der (specs N) (effects N) (.eqLab (.arr A .top .one)
      (realize (model N) t) (realize (model N) s) (.arr .unit P.wk .none))) :
    Der (specs N) (effects N) (.eqLab L
      (realize (model N) t) (realize (model N) s) (.arr .unit P.wk .none)) := by
  let M := LTyR.arr .unit P.wk Fx.none
  let K : LTyR (model N) Γ (.arr A) := .arr A .top .one
  have sub : SubD K L := by cases L; exact .arr (fun _ _ _ => trivial) (Fx.one_le _)
  have rnd {v : Lbl sig Γ (.arr A) (.arr .unit)}
      (d : Der (specs N) (effects N) (.lab .part L (realize (model N) v) M)) :
      Der (specs N) (effects N) (.lab .part ((K.prod M).set .one)
        (realize (model N) (body v)) (M.set .none)) :=
    .sletLab (.fst .stoup) (d.narrowLab sub)
  have endpt {v : Lbl sig Γ (.arr A) (.arr .unit)}
      (d : Der (specs N) (effects N) (.lab .part L (realize (model N) v) M)) :
      Der (specs N) (effects N) (.lab .part L (realize (model N) (once v)) M) :=
    .fix .stoup (.sletLab (.fst .stoup) d)
  have proj : Der (specs N) (effects N) (.eqLab (.prod K M)
      (.fst (.pair (.fst .stoup) (.snd .stoup))) (.fst .stoup) K) :=
    .andBeta1 (.fst (.pair (.fst .stoup) (.snd .stoup))) (.fst .stoup)
  have sim : Der (specs N) (effects N) (.eqLab L
      (realize (model N) (once t)) (realize (model N) (once s)) M) :=
    .fixSim (h := .stoup) (φh := .one) (.inl trivial) (rnd hr) (rnd hs)
      .stoup (endpt hr) (endpt hs) (.congSletLab proj eq)
  exact (unwind hr).transLab (sim.transLab (unwind hs).symmLab)

private def block (r : Reg sig Γ l) : Lbl sig Γ l (.arr .unit) := .lam r.wk

private theorem unwrap (r : Reg sig Γ l) : LEqv (.app (block r) .unit) r := by
  have e : LEqv (.app (block r) .unit) (r.wk.subst₁ (Tm.unit (S := sig))) := .arr_beta _ _
  rwa [LTm.subst₁_wk] at e

private theorem typed_block {r : Reg sig Γ (.arr A)} {ε : Fx}
    (hr : Der (specs N) (effects N) (.reg .part L (realize (model N) r) P ε)) :
    Der (specs N) (effects N) (.lab .part L (realize (model N) (block r)) (.arr .unit P.wk .none)) := by
  have h := BaseStructure.weaken_nameFree (BaseStructure.heapSubst N) hr .unit supp_punit
  simp only [BaseStructure.wk, realize_wk] at h
  exact .lam (𝓔 := effects N) (ε := Fx.none) (h.subEffectReg (Fx.le_none _))

theorem restore {r s : Reg sig Γ (.arr A)} {ε δ : Fx}
    (hr : Der (specs N) (effects N) (.reg .part L (realize (model N) r) P ε))
    (hs : Der (specs N) (effects N) (.reg .part L (realize (model N) s) P δ))
    (eq : Der (specs N) (effects N)
      (.eqReg (.arr A .top .one) (realize (model N) r) (realize (model N) s) P)) :
    Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) := by
  have h := BaseStructure.weaken_nameFree (BaseStructure.heapSubst N) eq .unit supp_punit
  simp only [BaseStructure.wk, realize_wk] at h
  have lab := labels (typed_block hr) (typed_block hs) (.congLam h)
  have app : Der (specs N) (effects N) (.eqReg L
      (realize (model N) (.app (block r) .unit)) (realize (model N) (.app (block s) .unit)) P) :=
    .conseqEq (.congApp lab (fun _ => rfl)) (fun _ _ hw => hw)
  exact (lift_real (.symm (unwrap r)) hr).transReg (app.transReg (lift_real (.symm (unwrap s)) hs).symmReg)

end SSA.TypedCompleteness.Permissive.Proofs
