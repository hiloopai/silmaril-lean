module

public import Silmaril.SSA.HavocDerivations.Defs

/-! # Cancel the first havoc by exchanging two removals -/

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
  {x : Tm sig .pure Γ (.base .loc)} {r : CTm (thr 𝔸) (.unit :: Γ) k .reg} {ε : Fx}

private theorem closed : CLaw.SubstClosed (eff 𝔸) (ax 𝔸) :=
  CLaw.substClosed ax_substClosed

private theorem precise (x : Tm sig .pure Γ (.base .loc)) :
    ∀ γ, (((ptAny (𝔸 := 𝔸) x).wk (A := .unit)).fam γ).Determinate := by
  intro γ
  rw [fam_ptAny_wk]
  exact ptAnyF_determinate _

theorem restrict_cell (h : Q.Entails (ptAny x)) :
    ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate :=
  fun γ _ _ _ _ _ _ _ j j' hq hq' => precise x γ j j' (h γ hq) (h γ hq')

theorem exhale_type (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r F.wk ε)) :
    D (.reg .part L (.exhale .unit Q.wk r) ((liftA T Q).star F) Fx.none) := by
  have e := CDer.exhale (𝓔 := eff 𝔸) (L := L) (F := F) (ε := ε) .part .unit hd
    (.conseq .part h fun _ _ hx => hx.1)
  exact .subEffectReg .part e (Fx.le_none _)

theorem free_type (h : D (.reg .part L.wk r F.wk ε)) :
    D (.reg .part L (.op SEOp.free l r) ((liftA T (ptAny l)).star F) Fx.none) := by
  have post : (liftA T ((spec SEOp.free).postAt l .unit)).star F.wk = F.wk := by
    rw [free_postAt, liftA_emp, star_comm, star_emp]
  rw [← post] at h
  have o := CDer.op (𝓔 := eff 𝔸) (Sg := specs 𝔸) (L := L) (F := F)
    (ε := ε) .part (f := SEOp.free) l .unit h
  rw [free_preAt] at o
  exact .subEffectReg .part o (Fx.le_none _)

private theorem free_eq (h : D (.reg .part L.wk r F.wk ε)) :
    D (.eqReg b L (.op SEOp.free l r) (.exhale .unit (ptAny l).wk r)
      ((liftA T (ptAny l)).star F)) :=
  .law' (.ax (.freeExhale l r)) (free_type h) (exhale_type (precise l) h)

-- A precise removal of a restriction of one cell can be implemented by free.
theorem cell_eq (cell : Q.Entails (ptAny x)) (body : D (.reg .part L.wk r F.wk ε)) :
    D (.eqReg b L (.op SEOp.free x r) (.exhale .unit Q.wk r) ((liftA T Q).star F)) := by
  have hd := restrict_cell cell
  have all := precise (𝔸 := 𝔸) x
  have sub : ((liftA T Q).star F).Entails ((liftA T (ptAny x)).star F) := by
    rintro γ _ ⟨p, u, ⟨hp, ht, ho⟩, hu, j⟩
    exact ⟨p, u, ⟨cell γ hp, ht, ho⟩, hu, j⟩
  have first := (free_eq (l := x) (b := b) body).eqConseq sub
  have w := CDer.law' (b := b) (.exhaleWeaken (P := Q.wk) (P' := (ptAny x).wk) .unit r (fun γ => cell γ.1) all)
    (.conseq .part (exhale_type all body) sub) (exhale_type hd body)
  exact first.transReg w

-- The body ignores the exhale's unit argument. This is the only
-- restriction needed to apply the pinned havoc-free axiom.
theorem cancel {s : CTm T Γ k .reg} (cell : Q.Entails (ptAny x))
    (h : D (.reg .part L s F ε)) :
    D (.eqReg b L (CTm.havoc Q (.exhale .unit Q.wk s.wk)) (.exhale .unit Q.wk s.wk)
      ((liftA T Q).star F)) := by
  have hd := restrict_cell cell
  have all := precise (𝔸 := 𝔸) x
  have body := h.wk_reg closed .unit
  have o := free_type (l := x) body
  have a := CDer.law' (b := b) (.ax (Std.ax.havocFree x s)) (UpTo.typing closed all o) o
  have ig := (UpTo.ignores_weaken closed all cell o a.symmReg).symmReg
  have e := cell_eq (b := b) cell body
  exact (UpTo.congruence closed hd e.symmReg).transReg (ig.transReg e)

theorem lift_pred {A B : sig.Ty} (P : Assn (model 𝔸) Γ) :
    (P.wk (A := A)).ren (Ren.wk (A := B)).lift = (P.wk (A := B)).wk := by
  rw [← Assn.substS_ofRen, ← Subst.lift_ofRen, Assn.substS_wk, Assn.substS_ofRen, ← Assn.wk_eq_ren]

theorem lift_wk {A B : sig.Ty} (s : CTm T Γ k .reg) :
    (s.wk (A := A)).ren (Ren.wk (A := B)).lift = (s.wk (A := B)).wk := by
  rw [← CTm.subst_ofRen, ← Subst.lift_ofRen, CTm.subst_wk, ← CTm.wk_eq_subst]

theorem shift_wk {A B : sig.Ty} (s : CTm T (A :: Γ) k .reg) :
    (s.wk (A := B)).ren Ren.swap = s.ren Ren.wk.lift := by
  rw [CTm.wk, CTm.ren_ren]
  congr 1
  funext C y
  cases y <;> rfl

theorem reset (s : CTm T Γ k .reg) :
    CTm.havoc Q s = .exhale .unit Q.wk (CTm.inhale .unit Q.wk s.wk).wk := by
  change CTm.havoc Q s = .exhale .unit Q.wk
    (.inhale .unit (Q.wk.ren Ren.wk.lift) (s.wk.ren Ren.wk.lift))
  rw [lift_pred, lift_wk]
  rfl

private theorem swap (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (s : CTm T (.unit :: Γ) k .reg) (h : D (.reg .part L.wk s F.wk ε)) :
    D (.eqReg b L (.op SEOp.free l (.exhale .unit Q.wk.wk s.wk))
      (.exhale .unit Q.wk (CTm.exhale .unit (ptAny l).wk s).wk) (input Q (ptAny l) F)) := by
  have v := exhale_type (Q := Q.wk (A := .unit)) (fun γ => hd γ.1) (h.wk_reg closed .unit)
  have e := free_eq (b := b) (l := l) (L := L) (F := (liftA T Q).star F) v
  have a := exhale_type (L := L) (F := (liftA T Q).star F) (precise l) v
  have o := exhale_type (precise l) h
  have t := exhale_type hd (o.wk_reg closed .unit)
  have eq : (liftA T (ptAny l)).star ((liftA T Q).star F) = input Q (ptAny l) F :=
    input_swap _ _ _
  rw [eq] at a e
  have law := CLaw.exhaleExhale (𝓔 := eff 𝔸) (Ax := ax 𝔸) (Ty := D) (b := b) (L := L)
    (R := input Q (ptAny l) F) (s.wk (A := .unit)) (precise l) hd
  rw [lift_pred Q, shift_wk] at law
  exact e.transReg (.law' law a t)

/-- If the reset describes a single cell at a named address, a second
reset after freeing a separate cell absorbs the first. Contents may be
restricted arbitrarily. The suffix may depend on the free result. -/
theorem free_past (cell : Q.Entails (ptAny x))
    (h : D (.reg .part L.wk r ((liftA T Q.wk).star F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.op SEOp.free l (CTm.havoc Q.wk r)))
      (.op SEOp.free l (CTm.havoc Q.wk r)) (input Q (ptAny l) F)) := by
  have hd := restrict_cell cell
  have i := CDer.inhale (𝓔 := eff 𝔸) (L := L.wk) (A := .unit) (P := Q.wk.wk)
    (F := F.wk) (ε := ε) (h.wk_reg closed .unit)
  have e := swap (b := b) (l := l) hd _ i
  rw [← reset] at e
  have v := exhale_type (precise l) i
  exact (UpTo.congruence closed hd e).transReg ((cancel cell v).transReg e.symmReg)

end SSA.HavocDerivations.Proofs
