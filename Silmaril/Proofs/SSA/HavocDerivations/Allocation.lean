module

public import Silmaril.SSA.HavocDerivations.Response.Thms
public import Silmaril.SSA.HavocDerivations.Entry.Thms
import Silmaril.Proofs.SSA.HavocDerivations.Free

/-! # Exchange allocation with inhale, then with a reset at a bounded entry -/

public section

namespace SSA.HavocDerivations.Proofs

open ContextsComparison
open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {l : Tm sig .pure Γ (.base .loc)}
  {w : Tm sig .pure Γ (.base .val)} {r : CTm (thr 𝔸) (.base .loc :: Γ) k .reg} {ε : Fx}

local notation "Loc" => Ty.base SBase.loc

private theorem closed : CLaw.SubstClosed (eff 𝔸) (ax 𝔸) :=
  CLaw.substClosed ax_substClosed

private theorem post :
    (spec SEOp.alloc).postAt w .unit = pt (.var .z) w.wk :=
  Assn.ext fun γ => Set.ext fun h => by
    show h = Heap.single γ.2 ((model 𝔸).val w γ.1) ↔ _
    rw [mem_pt, Std.val_var_z, Model.val_wk']

private noncomputable def put (P : Assn (model 𝔸) Γ) (s : CTm T Γ k .reg) : CTm T Γ k .reg :=
  .inhale .unit P.wk s.wk

private theorem wk_put {A : sig.Ty} (s : CTm T Γ k .reg) :
    (put Q s).wk (A := A) = put Q.wk s.wk := by
  change CTm.inhale .unit (Q.wk.ren Ren.wk.lift) (s.wk.ren Ren.wk.lift) = _
  rw [lift_pred, lift_wk]
  rfl

private theorem put_type {s : CTm T Γ k .reg} (h : D (.reg .part L s ((liftA T Q).star F) ε)) :
    D (.reg .part L (put Q s) F Fx.none) := by
  have t := CDer.inhale (𝓔 := eff 𝔸) (L := L) (P := Q.wk) (F := F) (A := .unit) (ε := ε)
    (h.wk_reg closed .unit)
  exact .subEffectReg .part t (Fx.le_none _)

private theorem put_congr {s t : CTm T Γ k .reg} (h : D (.eqReg b L s t ((liftA T Q).star F))) :
    D (.eqReg b L (put Q s) (put Q t) F) :=
  .congInhale (h.wk_eqReg closed .unit)

private theorem new_type (h : D (.reg .part L.wk r F.wk ε)) :
    D (.reg .part L (.new r) F Fx.none) := by
  have t := CDer.new (𝓔 := eff 𝔸) (L := L) (P := F) (ε := ε) .part
    (.conseq .part h fun _ _ hx => hx.1)
  exact .subEffectReg .part t (Fx.le_none _)

private theorem alloc_type
    (h : D (.reg .part L.wk r ((liftA T (pt (.var .z) w.wk)).star F.wk) ε)) :
    D (.reg .part L (.op SEOp.alloc w r) F Fx.none) := by
  rw [← post] at h
  have o := CDer.op (𝓔 := eff 𝔸) (Sg := specs 𝔸) (L := L) (F := F)
    (ε := ε) .part (f := SEOp.alloc) w .unit h
  rw [alloc_preAt, liftA_emp, emp_star] at o
  exact .subEffectReg .part o (Fx.le_none _)

private theorem expand_alloc
    (h : D (.reg .part L.wk r ((liftA T (pt (.var .z) w.wk)).star F.wk) ε)) :
    D (.eqReg b L (.op SEOp.alloc w r) (.new (put (pt (.var .z) w.wk) r)) F) :=
  .law' (.ax (.allocNew w r)) (alloc_type h) (new_type (put_type h))

private theorem exchange_new
    (h : D (.reg .part L.wk r ((liftA T Q.wk).star F.wk) ε)) :
    D (.eqReg b L (.new (put Q.wk r)) (put Q (.new r)) F) := by
  have a := new_type (L := L) (F := F) (put_type h)
  have c := put_type (new_type (L := L) (F := (liftA T Q).star F) h)
  have law := CLaw.newCommInhale (𝓔 := eff 𝔸) (Ax := ax 𝔸) (Ty := D) (b := b) (L := L)
    (R := F) (P := Q.wk) (r.wk (A := .unit))
  rw [lift_pred, shift_wk] at law
  exact .law' law a c

private theorem exchange_put {P : Assn (model 𝔸) Γ} {s : CTm T Γ k .reg}
    (h : D (.reg .part L s (input Q P F) ε)) :
    D (.eqReg b L (put Q (put P s)) (put P (put Q s)) F) := by
  have c := put_type (put_type h)
  rw [input_swap] at h
  have a := put_type (put_type h)
  have law := CLaw.inhaleInhale (𝓔 := eff 𝔸) (Ax := ax 𝔸) (Ty := D) (b := b) (L := L)
    (R := F) (P := Q.wk) (Q := P.wk) ((s.wk (A := .unit)).wk (A := .unit))
  rw [lift_pred, lift_pred, shift_wk, lift_wk] at law
  have eq : ∀ (X Y : Assn (model 𝔸) Γ),
      put X (put Y s) = .inhale .unit X.wk (.inhale .unit Y.wk.wk s.wk.wk) := by
    intro X Y
    change CTm.inhale .unit X.wk (put Y s).wk = _
    rw [wk_put]
    rfl
  rw [← eq, ← eq] at law
  exact .law' law a c

/-- A unit inhale commutes with allocation. The inhaled assertion
need not be precise or available. The allocated name remains bound. -/
theorem inhale_alloc
    (h : D (.reg .part L.wk r (input Q.wk (pt (.var .z) w.wk) F.wk) ε)) :
    D (.eqReg b L (.inhale .unit Q.wk (CTm.op SEOp.alloc w r).wk)
      (.op SEOp.alloc w (.inhale .unit Q.wk.wk r.wk)) F) := by
  have a := expand_alloc (b := b) (L := L) (w := w) (F := F) (put_type h)
  have e := exchange_put (b := b) h
  have n := CDer.congNew (L := L) (P := F) (e.eqConseq fun _ _ hx => hx.1)
  rw [input_swap] at h
  have c := put_congr (expand_alloc (b := b) (L := L) (w := w) (F := (liftA T Q).star F) h)
  have f := exchange_new (b := b) (L := L) (F := F) (Q := Q) (put_type h)
  exact c.transReg (f.symmReg.transReg (n.transReg a.symmReg))

/-- Removing a named cell commutes with allocating a fresh location.
The assertion may restrict the old contents. -/
theorem exhale_alloc (cell : Q.Entails (ptAny l))
    (h : D (.reg .part L.wk r ((liftA T (pt (.var .z) w.wk)).star F.wk) ε)) :
    D (.eqReg b L (.exhale .unit Q.wk (CTm.op SEOp.alloc w r).wk)
      (.op SEOp.alloc w (.exhale .unit Q.wk.wk r.wk)) ((liftA T Q).star F)) := by
  rw [← post] at h
  have a := cell_exhale (b := b) (f := SEOp.alloc) (v := w) (e := .unit) cell h
  rwa [input, alloc_preAt, liftA_emp, emp_star] at a

private theorem before_of_bound {P : Assn (model 𝔸) Γ}
    (n : ℕ) (allowed : n = 1 ∨ b = true)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (sub : P.Entails Q) (size : ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ n)
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.alloc).postAt w .unit) F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.op SEOp.alloc w r))
      (.op SEOp.alloc w (CTm.havoc Q.wk r)) ((liftA T P).star F)) := by
  have t : D (.eqReg b L (.exhale .unit Q.wk (CTm.op (S := sig) SEOp.alloc w (put Q.wk r)).wk)
      (.op SEOp.alloc w (.exhale .unit Q.wk.wk (put Q.wk r).wk))
      (input P ((spec SEOp.alloc).preAt w .unit) F)) := by
    rcases allowed with rfl | rfl
    · exact small_exhale (L := L) (f := SEOp.alloc) (v := w) (F := F) (e := .unit) hd sub size (put_type h)
    · exact bounded_exhale (L := L) (f := SEOp.alloc) (v := w) (F := F) (e := .unit) n hd sub size (put_type h)
  rw [input, alloc_preAt, liftA_emp, emp_star] at t
  rw [post] at h
  have m := (inhale_alloc (b := b) h).wk_eqReg closed .unit
  have e := CDer.congExhale (L := L) (F := F) (P := Q.wk) .unit hd (m.eqConseq fun _ _ hx => hx.1)
  rw [reset, reset]
  exact (e.eqConseq (star_mono (liftA_mono sub) (entails_refl F))).transReg t

private theorem alloc_at_bound (p : Placement) {P : Assn (model 𝔸) Γ}
    (n : ℕ) (allowed : n = 1 ∨ b = true)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (sub : P.Entails Q) (size : ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ n)
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.alloc).postAt w .unit) F.wk) ε)) :
    D (.eqReg b L (p.region Q SEOp.alloc w r)
      (.op SEOp.alloc w (CTm.havoc Q.wk r)) ((liftA T P).star F)) := by
  cases p with
  | before => exact before_of_bound n allowed hd sub size h
  | after =>
    have a := typed (f := SEOp.alloc) (v := w) (e := .unit) .after hd h
    rw [input, alloc_preAt, liftA_emp, emp_star] at a
    exact .reflReg (.conseq .part a (star_mono (liftA_mono sub) (entails_refl F)))
  | both =>
    -- Exchange at the doubled suffix first. Congruence below the
    -- first reset would incorrectly require the size bound after refill.
    have dw : ∀ γ, (((Q.wk (A := Loc)).wk (A := .unit)).fam γ).Determinate := fun γ => hd γ.1
    have a := before_of_bound (b := b) (L := L) (w := w) (F := F) n allowed hd sub size
      (UpTo.typing closed dw h)
    have c := UpTo.idem (b := b) closed dw h
    rw [star_left_comm] at c
    have d := CDer.congOp (Sg := specs 𝔸) (L := L) (F := (liftA T Q).star F)
      (f := SEOp.alloc) w .unit c
    rw [alloc_preAt, liftA_emp, emp_star] at d
    exact a.transReg (d.eqConseq (star_mono (liftA_mono sub) (entails_refl F)))

/-- Both allocation laws for a precise reset when the *incoming*
part has at most one cell. The assertion used to refill can also
allow larger heaps. The suffix is typed for all restored parts. -/
theorem alloc_small (p : Placement) {P : Assn (model 𝔸) Γ}
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (sub : P.Entails Q) (size : ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ 1)
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.alloc).postAt w .unit) F.wk) ε)) :
    D (.eqReg b L (p.region Q SEOp.alloc w r)
      (.op SEOp.alloc w (CTm.havoc Q.wk r)) ((liftA T P).star F)) := by
  exact alloc_at_bound p 1 (.inl rfl) hd sub size h

/-- Both allocation laws with a uniform finite bound on the incoming
part, when the outer equation flag allows thread laws. Sizes after
refill and the concurrent remainder are unrestricted. -/
theorem alloc_bounded (p : Placement) (n : ℕ) {P : Assn (model 𝔸) Γ}
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (sub : P.Entails Q) (size : ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ n)
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.alloc).postAt w .unit) F.wk) ε)) :
    D (.eqReg true L (p.region Q SEOp.alloc w r)
      (.op SEOp.alloc w (CTm.havoc Q.wk r)) ((liftA T P).star F)) := by
  exact alloc_at_bound p n (.inr rfl) hd sub size h

private theorem cell_small (cell : Q.Entails (ptAny l)) :
    ∀ γ u, u ∈ Q.sat γ → u.dom.card ≤ 1 := by
  intro γ u hu
  obtain ⟨_, rfl⟩ := cell γ hu
  simp

/-- Commute-havoc for allocation when Q restricts a named cell.
The suffix can use the fresh address, its contents and the restored
cell. The concurrent frame may contain tokens or obligations. -/
theorem alloc_commute (cell : Q.Entails (ptAny l))
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.alloc).postAt w .unit) F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.op SEOp.alloc w r))
      (.op SEOp.alloc w (CTm.havoc Q.wk r)) ((liftA T Q).star F)) := by
  exact alloc_small .before (restrict_cell cell) (entails_refl _) (cell_small cell) h

/-- Havoc-past for allocation, with the same hypotheses as exchange. -/
theorem alloc_past (cell : Q.Entails (ptAny l))
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.alloc).postAt w .unit) F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.op SEOp.alloc w (CTm.havoc Q.wk r)))
      (.op SEOp.alloc w (CTm.havoc Q.wk r)) ((liftA T Q).star F)) := by
  exact alloc_small .both (restrict_cell cell) (entails_refl _) (cell_small cell) h

end SSA.HavocDerivations.Proofs
