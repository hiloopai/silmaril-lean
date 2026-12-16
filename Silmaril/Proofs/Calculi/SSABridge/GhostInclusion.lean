module

public import Silmaril.Calculi.SSABridge.Refinement.Defs

public section

namespace Silmaril.Calculi.SSABridge.Parallel.Proofs

open Isotope.LetParIter.Institution (Expr)
open Isotope.Parallel (Tm)
open Isotope.Parallel.Tm

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W)
  {Γ : SSA.Ctx S} {A : S.Ty} {L : S.LTy} {P : S.CTy}

variable {n m : Nat}

private theorem map_rename (r : Fin n → Fin m) (a : Code S n) :
    (a.rename r).mapInstr (FullOp.base (I := I)) = (a.mapInstr FullOp.base).rename r := by
  induction a generalizing m <;> simp only [Tm.rename, Tm.mapInstr, *]

private theorem map_up (s : Fin n → Code S m) :
    (fun i => (upSub s i).mapInstr (FullOp.base (I := I))) =
      upSub (fun i => (s i).mapInstr FullOp.base) := by
  funext i
  exact Fin.cases rfl (fun j => map_rename I Fin.succ (s j)) i

private theorem map_subst (s : Fin n → Code S m) (a : Code S n) :
    (a.bsubst s).mapInstr (FullOp.base (I := I)) =
      (a.mapInstr FullOp.base).bsubst (fun i => (s i).mapInstr FullOp.base) := by
  induction a generalizing m <;> simp only [bsubst, Tm.mapInstr, *, map_up]

private theorem map_inst (b : Code S (n + 1)) (a : Code S n) :
    (b.instantiate a).mapInstr (FullOp.base (I := I)) =
      (b.mapInstr FullOp.base).instantiate (a.mapInstr FullOp.base) := by
  rw [instantiate, map_subst, instantiate]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem map_under (a : Code S (n + 1)) :
    a.underBinder.mapInstr (FullOp.base (I := I)) = (a.mapInstr FullOp.base).underBinder :=
  map_rename I _ a

private theorem term_eq {t : SSA.Ref.RTm I Γ L P} {a : Isotope.LetParIter.Tm Empty (FullOp I) (P.ext Γ).length}
    (h : ((enriched I).emit t).map Expr.term = some a) : (compile I t).term = a := by
  simpa only [emit_compile, Option.map_some, Option.some.injEq] using h

set_option backward.isDefEq.respectTransparency false in
theorem compile_lower (t : SSA.Ref.RTm I Γ L P) {c : Code S (P.ext Γ).length} (h : lower t = some c) :
    (compile I t).term = c.mapInstr FullOp.base := by
  induction t <;>
    simp only [lower, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at h
  case lam t ih => exact ih h
  all_goals apply term_eq
  all_goals rw [Encoder.emit]
  all_goals simp only [emit_compile, bind, pure, Option.bind_some, Option.map_some, Option.some.injEq,
    Expr.let₁, Expr.let₂, Expr.case, Expr.par]
  case stoup | top | abort => subst c; rfl
  case fst t ih | snd t ih =>
    obtain ⟨_, ht, rfl⟩ := h
    simp only [ih ht, map_inst, map_under, Tm.mapInstr]
  case app t _ ih | let_ _ t ih | op _ _ t ih | letpair _ t ih =>
    obtain ⟨_, ht, rfl⟩ := h
    simp only [ih ht, map_inst, Tm.mapInstr]
    rfl
  case pair t u ih ik =>
    obtain ⟨_, ht, _, hu, rfl⟩ := h
    simp only [ih ht, ik hu, map_under, Tm.mapInstr]
  case case _ t u ih ik =>
    obtain ⟨_, ht, _, hu, rfl⟩ := h
    simp only [ih ht, ik hu, Tm.mapInstr]
    rfl
  case fix s t ih ik =>
    obtain ⟨_, ht, _, hs, rfl⟩ := h
    simp only [ih hs, ik ht, map_under, Tm.mapInstr]
  case slet P t u ih ik =>
    obtain ⟨_, hu, _, ht, rfl⟩ := h
    cases P <;> simp only [bindLabel, sequence, Expr.let₁, ih ht, ik hu, map_under, Tm.mapInstr]
  case par r s t ih ik il =>
    obtain ⟨_, hr, _, hs, _, ht, rfl⟩ := h
    simp only [ih hr, ik hs, il ht, Tm.mapInstr]

private theorem images_term {Δ : SSA.Ctx S} (σ : SSA.Subst Γ Δ) (i : Fin Γ.length) :
    (images I σ i).term = (values σ i).mapInstr FullOp.base := by
  induction Γ with
  | nil => exact Fin.elim0 i
  | cons B Γ ih =>
    exact Fin.cases rfl (fun j => ih (fun _ x => σ (.s x)) j) i

theorem compile_subst_term {Δ : SSA.Ctx S} (t : SSA.Ref.RTm I Γ L P)
    {c : Code S (P.ext Γ).length} (h : lower t = some c) (σ : SSA.Subst Γ Δ) :
    (compile I (t.subst σ)).term = (substitute I (P.extSubst σ) (compile I t)).term := by
  have hs : lower (t.subst σ) = some (c.bsubst (values (P.extSubst σ))) := by
    rw [lower_subst, h]
    rfl
  change _ = (compile I t).term.bsubst (fun i => (images I (P.extSubst σ) i).term)
  rw [compile_lower I _ hs, compile_lower I _ h, map_subst]
  simp only [images_term]

end Silmaril.Calculi.SSABridge.Parallel.Proofs
