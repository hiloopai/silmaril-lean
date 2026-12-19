module

public import Silmaril.Proofs.SSA.WriteExcursion.Store

/-! # Recovering exchange from one restoring equation

Independent proofs in Neel Krishnaswami’s [concurrent SSA](../../../../NOTICES/KrishnaswamiSSA/README.md). -/

public section
noncomputable section

namespace SSA.WriteExcursion.Proofs

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
local notation "I" => model A
local notation "T" => thr A
local notation "D" => CDer (specs A) (eff A) (ax A)
local notation "sp" => Specs.sp (specs A)
variable {Γ : Ctx sig} {k : sig.LTy}
variable {x y : Key Γ} {u v w : Word Γ} {Q : Assn (model A) Γ}
  {F P : CAssn (thr A) Γ} {L : LTyR (thr A).parts Γ k} {b : Bool}
  {s t : CTm (thr A) Γ k .reg} {ε : Fx}

/-! ## Recover arbitrary reset-cell contents from one exact value -/

section Start

variable {a : Word Γ}

private theorem cover_type (a : Word Γ) (h : D (.reg .part L s (known x y u) ε)) :
    D (.reg .part L (put x a s) (known x y u) Fx.none) := by
  have t := h.conseq .part (weaken_start (u := a))
  dsimp only [start, known] at t ⊢
  rw [star_comm] at t ⊢
  exact wide_type t

theorem cover_eq (h : D (.eqReg b L s t (start x y a u))) :
    D (.eqReg b L (put x a s) (put x a t) (known x y u)) := by
  dsimp only [start, known] at h ⊢
  rw [star_comm] at h ⊢
  exact wide_eq h

private theorem wipe (a : Word Γ) (h : D (.reg .part L s (known x y u) ε)) :
    D (.eqReg b L (put x a (reset x s)) (reset x s) (known x y u)) := by
  have ht := reset_type h
  have axx := SSA.Std.ax.writeHavoc (L := L) (P := known x y u) x a s
  have e : (ptAny (𝔸 := A) x).wk (A := .unit) = ptAny x.wk :=
    Assn.ext fun γ => Set.ext fun _ => by
      change _ ∈ (ptAny x).sat γ.1 ↔ _
      rw [mem_ptAny, mem_ptAny, Model.val_wk']
  rw [← e, ← wk_havoc] at axx
  exact .law' (.ax axx) (cover_type a ht) ht

private theorem swap_tail (s : CTm T Γ k .reg) :
    (s.wk.wk.ren (Ren.swap (A := .unit) (B := .unit))) = s.wk.wk := by
  change ((s.ren Ren.wk).ren Ren.wk).ren Ren.swap = (s.ren Ren.wk).ren Ren.wk
  rw [CTm.ren_ren, CTm.ren_ren, CTm.ren_ren]
  rfl

private theorem swap (a u : Word Γ) (h : D (.reg .part L s (known x y v) ε)) :
    D (.eqReg b L (put x a (put y v s)) (put y v (put x a s)) (known x y u)) := by
  have pre : (known (A := A) x y u).Entails ((liftA T
      (((sp SEOp.write).preAt (.pair x a) .unit).star ((sp SEOp.write).preAt (.pair y v) .unit))).star .top) := by
    rw [write_preAt, write_preAt, liftA_star]
    exact fun γ z hz => ⟨z, SepAlg.emp, drop_value γ hz, trivial, SepAlg.join_emp z⟩
  have axx := SSA.Std.ax.commute (L := L) .write .write (.pair x a) (.pair y v) .unit .unit s.wk.wk pre
  rw [swap_tail] at axx
  change ax A L (CTm.op SEOp.write (.pair x a) (put y.wk v.wk s.wk))
    (CTm.op SEOp.write (.pair y v) (put x.wk a.wk s.wk)) _ at axx
  rw [← wk_put, ← wk_put] at axx
  exact .law' (.ax axx) (cover_type a (put_type u h)) (put_type u (cover_type a h))

private theorem wipe_visit (a u v : Word Γ) (h : D (.reg .part L s (known x y w) ε)) :
    D (.eqReg b L (put x a (visit x y w v s)) (visit x y w v s) (known x y u)) := by
  have back := put_type v h
  exact (swap (b := b) a u (reset_type back)).transReg (put_eq u (wipe a back))

theorem arbitrary_pair {w' : Word Γ} (h : D (.reg .part L s (known x y w) ε))
    (e : D (.eqReg b L (visit x y w v s) (visit x y w w' s) (start x y a u))) :
    D (.eqReg b L (visit x y w v s) (visit x y w w' s) (known x y u)) :=
  (wipe_visit a u v h).symmReg.transReg ((cover_eq e).transReg (wipe_visit a u w' h))

end Start

/-! ## Compose a restoring test with an arbitrary suffix -/

section Visit

theorem through_type (u v : Word Γ) (hs : D (.reg .part L s (known x y w) ε)) :
    D (.reg .part L (visit x y w v s) (known x y u) Fx.none) :=
  put_type u (reset_type (put_type v hs))

theorem visit_type (v : Word Γ) (hs : D (.reg .part L s (known x y u) ε)) :
    D (.reg .part L (visit x y u v s) (known x y u) Fx.none) :=
  through_type u v hs

theorem through_eq (u v : Word Γ) (hs : D (.eqReg b L s t (known x y w))) :
    D (.eqReg b L (visit x y w v s) (visit x y w v t) (known x y u)) :=
  put_eq u (reset_eq (put_eq v hs))

theorem unchanged (h : D (.reg .part L s (known x y u) ε)) :
    D (.eqReg b L (visit x y u u s) (reset x s) (known x y u)) :=
  (same (reset_type (put_type u h))).transReg (reset_eq (same h))

private theorem subst_drop (s : CTm T Γ k .reg) :
    s.wk.subst₁ (.unit : Tm sig .pure Γ .unit) = s := by
  rw [CTm.subst₁, CTm.wk_eq_subst, CTm.subst_subst, Subst.wk_comp_cons, ConcurrentSyntax.subst_id]

variable {i : sig.LTy}

private theorem cut_put (s : CTm T Γ k .reg) (f : CTm T Γ i (.lab k)) :
    (put y v s).ssubst f = put y v (s.ssubst f) := by
  change CTm.op SEOp.write (.pair y v) (s.wk.ssubst f.wk) = _
  rw [← CTm.ssubst_wk]

private theorem cut_reset (s : CTm T Γ k .reg) (f : CTm T Γ i (.lab k)) :
    (reset x s).ssubst f = reset x (s.ssubst f) := by
  change CTm.exhale _ _ (.inhale _ _ (s.wk.wk.ssubst f.wk.wk)) = _
  rw [← CTm.ssubst_wk, ← CTm.ssubst_wk]
  rfl

private theorem cut_visit (s : CTm T Γ k .reg) (f : CTm T Γ i (.lab k)) :
    (visit x y u v s).ssubst f = visit x y u v (s.ssubst f) := by
  dsimp only [visit]
  rw [cut_put, cut_reset, cut_put]

/-- The test exit promises no particular contents. A suffix can restore
a known value of y and send it to a more demanding exit. -/
theorem extend_pair {a z : Word Γ}
    (e : D (.eqReg b (retTy (owned x y)) (visit x y z v done) (visit x y z w done) (start x y a u)))
    (h : D (.reg .part L s (owned x y) Fx.none)) :
    D (.eqReg b L (visit x y z v s) (visit x y z w s) (known x y u)) := by
  let f : CTm T Γ k (.lab (.arr .unit)) := .lam s.wk
  have label : D (.lab .part L f (retTy (owned x y))) := .lam .part (h.wk_reg closed .unit)
  have jump : D (.reg .part L (.app f .unit) (owned x y) Fx.none) :=
    .app .part label .unit (Fx.le_refl _)
  have β : D (.eqReg b L (done.ssubst f) s (known x y z)) := by
    have eq := CDer.arrBeta (b := b) jump ((subst_drop s).symm ▸ h)
    rw [subst_drop] at eq
    exact eq.eqConseq drop_value
  have after : D (.reg .part L (done.ssubst f) (known x y z) Fx.none) :=
    jump.conseq .part drop_value
  have t := (done_type (owned (A := A) x y)).conseq .part (drop_value (u := z))
  have l := through_type u v after
  have r := through_type u w after
  rw [← cut_visit] at l r
  have ext := ContextsComparison.UpTo.intro_reg label (through_type u v t) (through_type u w t)
    l r (arbitrary_pair t e)
  rw [cut_visit, cut_visit] at ext
  exact (through_eq u v β).symmReg.transReg (ext.transReg (through_eq u w β))

theorem extend_test {a : Word Γ} (e : Test A b x y a u v)
    (h : D (.reg .part L s (owned x y) Fx.none)) :
    D (.eqReg b L (visit x y u v s) (reset x s) (known x y u)) := by
  have t := (done_type (owned (A := A) x y)).conseq .part (drop_value (u := u))
  have both := CDer.transReg e ((unchanged t).eqConseq weaken_start).symmReg
  exact (extend_pair both h).transReg (unchanged (h.conseq .part drop_value))

theorem common (u : Word Γ) (hs : D (.reg .part L s (known x y v) ε)) :
    D (.eqReg b L (visit x y u v (put y v s)) (put y v (reset x s)) (known x y u)) :=
  put_eq u (reset_eq ((overwrite v u hs).transReg (same hs)))

theorem switch {a : Word Γ} (e : Test A b x y a u v)
    (hs : D (.reg .part L s (known x y v) ε)) :
    D (.eqReg b L (reset x (put y v s)) (put y v (reset x s)) (known x y u)) :=
  (extend_test e (wide_type hs)).symmReg.transReg (common u hs)

end Visit

/-! ## Exact two-cell test for the full exchange schema -/

section Criterion

open ContextsComparison

theorem post_type (h : D (.reg .part L s (known x y v) ε)) :
    D (.reg .part L.wk s.wk (input (ptAny x).wk ((sp SEOp.write).postAt (.pair y v) .unit) .emp) ε) := by
  rw [input, star_emp, write_postAt]
  exact h.wk_reg closed _

theorem at_tail (e : Exchange A b x y u v) (h : D (.reg .part L s (known x y v) ε)) :
    D (.eqReg b L (reset x (put y v s)) (put y v (reset x s)) (known x y u)) := by
  have eq := e .emp _ _ _ ε (post_type h)
  rw [input, star_emp, ← wk_havoc] at eq
  exact eq

theorem restore (e : Exchange A b x y u v) (h : D (.reg .part L s (known x y u) ε)) :
    D (.eqReg b L (visit x y u v s) (reset x s) (known x y u)) :=
  (at_tail e (put_type v h)).symmReg.transReg (reset_eq ((overwrite u v h).transReg (same h)))

/-- Reduce the split schema to the strong constant-unit exit without
treating an arbitrary suffix as independent of its response. -/
theorem of_switch
    (e : D (.eqReg b (retTy (known x y v)) (reset x (put y v done))
      (put y v (reset x done)) (known x y u))) : Exchange A b x y u v := by
  let a := Tm.pair y v
  let Z := resultType (ptAny (𝔸 := A) x) .write a .unit
  have kon : Z = retTy (known x y v) := by
    dsimp only [Z, resultType, a]
    rw [write_postAt, liftA_star]
    rfl
  have sub : (pt (𝔸 := A) y u).Entails ((sp SEOp.write).preAt a .unit) := by
    dsimp only [a]
    rw [write_preAt]
    exact forget
  have test : D (.eqReg b Z (Placement.before.region (ptAny x) .write a (response .unit))
      (Placement.after.region (ptAny x) .write a (response .unit))
      (liftA T ((ptAny x).star (pt y u)))) := by
    rw [kon, liftA_star]
    have r : D (.reg .part (retTy (known x y v)).wk (response .unit)
        (input (ptAny x) (pt y v) .emp).wk Fx.none) := by
      rw [input, star_emp]
      exact SSA.Std.CDer.exit .part (.var .z) (Fx.le_refl _) (fun _ _ z => z)
    have eq : (response (𝔸 := A) (Γ := Γ) .unit).subst₁ .unit = done := by
      dsimp only [response, done, CTm.subst₁, CTm.subst, Tm.subst, Subst.cons]
      exact congrArg (CTm.app .stoup) (Tm.up_pure _)
    have n (m : Placement) := normalized (b := b) (v := v) (F := .emp) (determinate x) r m u
    rw [eq, input, star_emp] at n
    have a' := n .after
    change D (.eqReg b _ _ (.op SEOp.write (.pair y v) (CTm.havoc (ptAny x).wk done.wk)) _) at a'
    rw [← wk_havoc] at a'
    exact (n .before).transReg (e.transReg a'.symmReg)
  exact (response_iff (p := .before) (t := .after) (f := .write) (e := .unit)
    (v := a) (determinate x) sub).mp test

/-- One unit-return round trip, from two exact cells to ownership of
two cells of arbitrary contents, tests exchange at all split frames
and partially typed continuations. The initializer a is arbitrary. -/
theorem test_iff (a : Word Γ) : Test A b x y a u v ↔ Exchange A b x y u v := by
  constructor
  · intro t
    exact of_switch (switch t (done_type (known x y v)))
  · intro e
    have t := (done_type (owned (A := A) x y)).conseq .part (drop_value (u := u))
    exact (restore e t).eqConseq weaken_start

end Criterion

/-! ## Reversibility and the product of two visits -/

section Algebra

theorem refl (u : Word Γ) : Exchange A b x y u u := by
  have t := done_type (known (A := A) x y u)
  exact of_switch ((reset_eq (same t)).transReg (same (reset_type t)).symmReg)

theorem symm (h : Exchange A b x y u v) : Exchange A b x y v u := by
  have t := done_type (known (A := A) x y u)
  have a := put_eq v (restore h t)
  have s := reset_type (put_type v t)
  have z := (overwrite (b := b) v u s).transReg (same s)
  exact of_switch (z.symmReg.transReg a)

theorem trans (h : Exchange A b x y u v) (g : Exchange A b x y v w) :
    Exchange A b x y u w := by
  have t := done_type (known (A := A) x y w)
  have expand := reset_eq (overwrite (b := b) u v t)
  have move := (at_tail h (put_type v t)).transReg (put_eq u (at_tail g t))
  exact of_switch (expand.symmReg.transReg (move.transReg (overwrite u v (reset_type t))))

theorem twice (u : Word Γ) (h : D (.reg .part L s (known x y v) ε)) :
    D (.eqReg b L (reset x (put y v (reset x s))) (put y v (reset x s)) (known x y u)) := by
  have e := (cell_past (b := b) (f := .write) (F := .emp) (v := .pair y v)
    (e := .unit) (entails_refl (ptAny x)) (post_type h)).eqConseq (narrow u)
  rw [input, star_emp, ← wk_havoc] at e
  exact e

theorem last (v w : Word Γ) (h : D (.reg .part L s (known x y u) ε)) :
    D (.eqReg b L (visit x y u v (visit x y u w s)) (visit x y u w s) (known x y u)) := by
  have t := put_type w h
  have out := reset_type t
  have short := put_eq u (reset_eq (overwrite (b := b) v u out))
  have skip := put_eq u (twice (b := b) v t)
  exact short.transReg (skip.transReg (overwrite u v out))

end Algebra

end SSA.WriteExcursion.Proofs
