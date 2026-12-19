module

public import Silmaril.Proofs.SSA.WriteExcursion.Criterion

/-! # Substitution and the unknown initial word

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

/-! ## The two-variable and three-variable criteria -/

section Substitution

variable {Δ : Ctx sig}

private theorem sub_put (σ : Subst Γ Δ) :
    (put y v s).subst σ = put (y.subst σ) (v.subst σ) (s.subst σ) := by
  change CTm.op SEOp.write (.pair (y.subst σ) (v.subst σ)) (s.wk.subst σ.lift) = _
  rw [CTm.subst_wk]

private theorem sub_reset (σ : Subst Γ Δ) :
    (reset x s).subst σ = reset (x.subst σ) (s.subst σ) := by
  dsimp only [reset]
  rw [CTm.subst_havoc, ptAny_substS]

private theorem sub_entry (σ : Subst Γ Δ) :
    (start (A := A) x y u v).substS σ = start (x.subst σ) (y.subst σ) (u.subst σ) (v.subst σ) := by
  dsimp only [start]
  rw [Assn.substS_star, liftA_substS, liftA_substS, pt_substS, pt_substS]

private theorem sub_exit (σ : Subst Γ Δ) :
    (retTy (owned (A := A) x y)).substS σ = retTy (owned (x.subst σ) (y.subst σ)) := by
  dsimp only [retTy]
  rw [LTyR.substS_arr, Assn.substS_wk]
  dsimp only [owned]
  rw [Assn.substS_star, liftA_substS, liftA_substS, ptAny_substS, ptAny_substS]

theorem specialize {a : Word Γ} {Δ : Ctx sig} (h : Test A b x y a u v) (σ : Subst Γ Δ) :
    Test A b (x.subst σ) (y.subst σ) (a.subst σ) (u.subst σ) (v.subst σ) := by
  have g := CDer.subst closed h σ
  change D (.eqReg b ((retTy (owned x y)).substS σ) ((visit x y u v done).subst σ)
    ((reset x done).subst σ) ((start x y a u).substS σ)) at g
  dsimp only [visit] at g
  rw [sub_entry, sub_exit, sub_put, sub_reset, sub_put, sub_reset] at g
  exact g

private def empty (Γ : Ctx sig) : Subst [] Γ := fun _ x => nomatch x

private theorem at_var {B : sig.Ty} (i : Var Γ B) (σ : Subst Γ Δ) :
    (Tm.var i : Tm sig .pure Γ B).subst σ = σ i :=
  Tm.up_pure _

/-- A single original equation over two free addresses and no frame
characterizes both directions for all address terms in every context. -/
theorem binary_iff :
    Test A b (.var (.s .z) : Key [.base .loc, .base .loc]) (.var .z)
      (numT 0) (numT 0) (numT 1) ↔
    ∀ (Δ : Ctx sig) (x y : Key Δ),
      Exchange A b x y (numT 0) (numT 1) ∧ Exchange A b x y (numT 1) (numT 0) := by
  constructor
  · intro h Δ x y
    have e := specialize h (((empty Δ).cons x).cons y)
    rw [at_var, at_var] at e
    have f : Exchange A b x y (numT 0) (numT 1) := (test_iff (numT 0)).mp e
    exact ⟨f, symm f⟩
  · intro h
    exact (test_iff (numT 0)).mpr (h _ _ _).1

/-- Giving the temporary value a single free variable tests every
pair of old and new values, including pointers. -/
theorem symbolic_iff :
    Test A b (.var (.s (.s .z)) : Key [.base .val, .base .loc, .base .loc])
      (.var (.s .z)) (numT 0) (numT 0) (.var .z) ↔
    ∀ (Δ : Ctx sig) (x y : Key Δ) (u v : Word Δ), Exchange A b x y u v := by
  constructor
  · intro h Δ x y u v
    have side (w : Word Δ) : Exchange A b x y (numT 0) w := by
      have e := specialize h ((((empty Δ).cons x).cons y).cons w)
      rw [at_var, at_var, at_var] at e
      exact (test_iff (numT 0)).mp e
    exact trans (symm (side u)) (side v)
  · intro h
    exact (test_iff (numT 0)).mpr (h _ _ _ _ _)

end Substitution

/-! ## Open the incoming word by existential elimination -/

section Unknown

local notation "V" => Ty.base SBase.val
variable {r : CTm (thr A) (.unit :: Γ) k .reg}

private theorem wk_pt : (pt (𝔸 := A) y v).wk (A := V) = pt y.wk v.wk := by
  rw [Assn.wk_eq_ren, ← Assn.substS_ofRen, pt_substS, Tm.subst_ofRen, Tm.subst_ofRen]

private theorem wk_any : (ptAny (𝔸 := A) x).wk (A := V) = ptAny x.wk := by
  rw [Assn.wk_eq_ren, ← Assn.substS_ofRen, ptAny_substS, Tm.subst_ofRen]

private theorem lift_body
    (hr : D (.reg .part L.wk r (input (ptAny x) (pt y v) F).wk ε)) :
    D (.reg .part L.wk.wk (r.ren (Ren.wk (A := V)).lift)
      (input (ptAny x.wk) (pt y.wk v.wk) F.wk).wk ε) := by
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := V))
  let P := input (ptAny x) (pt y v) F
  have t := hr.subst closed σ.lift
  change D (.reg .part (L.wk.substS σ.lift) (r.subst σ.lift) (P.wk.substS σ.lift) ε) at t
  rw [LTyR.substS_wk, Assn.substS_wk] at t
  dsimp only [σ] at t
  rw [LTyR.substS_ofRen, ← LTyR.wk_eq_ren, Assn.substS_ofRen, ← Assn.wk_eq_ren,
    Subst.lift_ofRen, CTm.subst_ofRen] at t
  rw [← wk_pt, ← wk_any]
  exact t

private theorem lift_call (m : Placement) :
    (m.region (ptAny x) .write (.pair y v) r).wk (A := V) =
      m.region (ptAny x.wk) .write (.pair y.wk v.wk) (r.ren Ren.wk.lift) := by
  have eq (s : CTm T (.unit :: Γ) k .reg) :
      (CTm.op SEOp.write (.pair y v) s).wk (A := V) =
        .op SEOp.write (.pair y.wk v.wk) (s.ren Ren.wk.lift) := rfl
  have after : (CTm.havoc (ptAny x).wk r).ren (Ren.wk (A := V)).lift =
      CTm.havoc (ptAny x.wk).wk (r.ren Ren.wk.lift) := by
    rw [← CTm.subst_ofRen, CTm.subst_havoc, ← Subst.lift_ofRen, Assn.substS_wk,
      Assn.substS_ofRen, ← Assn.wk_eq_ren, wk_any, Subst.lift_ofRen, CTm.subst_ofRen]
  cases m <;> dsimp only [Placement.region]
  · rw [wk_havoc, wk_any, eq]
  · rw [eq, after]
  · rw [wk_havoc, wk_any, eq, after]

private theorem open_word :
    (input (ptAny x) (ptAny y) F).Entails
      (input (ptAny x.wk) (pt y.wk (.var .z)) (F.wk (A := V))).ex := by
  rw [← wk_any (x := x)]
  rintro γ _ ⟨p, d, hp, ⟨c, f, ⟨⟨z, hz⟩, ht, ho⟩, hf, j⟩, k⟩
  refine ⟨z, p, d, hp, ⟨c, f, ⟨?_, ht, ho⟩, hf, j⟩, k⟩
  rw [mem_pt, Model.val_wk', Std.val_var_z]
  exact hz

theorem unknown (all : ∀ (Δ : Ctx sig) (x y : Key Δ) (u v : Word Δ), Exchange A b x y u v)
    (hr : D (.reg .part L.wk r (input (ptAny x) (pt y v) F).wk ε)) :
    D (.eqReg b L (Placement.before.region (ptAny x) .write (.pair y v) r)
      (Placement.after.region (ptAny x) .write (.pair y v) r)
      (input (ptAny x) (ptAny y) F)) := by
  have f := all (V :: Γ) x.wk y.wk (.var .z) v.wk
  have h := f F.wk _ L.wk (r.ren Ren.wk.lift) ε (by rw [write_postAt]; exact lift_body hr)
  change D (.eqReg b L.wk (Placement.before.region (ptAny x.wk) .write (.pair y.wk v.wk) _)
    (Placement.after.region (ptAny x.wk) .write (.pair y.wk v.wk) _) _) at h
  rw [← lift_call, ← lift_call] at h
  exact (CDer.eqEx h).eqConseq open_word

end Unknown

/-! ## Exchange at an arbitrary pair-valued expression -/

section Argument

variable {a a' : Tm sig .pure Γ (sig.esrc .write)} {r : CTm (thr A) (.unit :: Γ) k .reg}

private theorem call_sub :
    (CTm.op SEOp.write (.var .z) (r.ren Ren.wk.lift)).subst₁ a = .op SEOp.write a r := by
  dsimp only [CTm.subst₁, CTm.subst]
  rw [← CTm.subst_ofRen, CTm.subst_subst, ← Subst.lift_ofRen, ← Subst.lift_comp,
    Subst.wk_comp_cons, Subst.lift_id, ConcurrentSyntax.subst_id]
  change CTm.op («T» := thr A) SEOp.write (a.up (ε := .pure)) r = _
  rw [Tm.up_pure]

private theorem arg_eq (hv : ∀ γ, (I).val a γ = (I).val a' γ)
    (h : D (.reg .part L (.op SEOp.write a r) P Fx.none))
    (g : D (.reg .part L (.op SEOp.write a' r) P Fx.none)) :
    D (.eqReg b L (.op SEOp.write a r) (.op SEOp.write a' r) P) := by
  have e := CDer.rewrite (b := b) (v := a) (w := a') (CTm.op SEOp.write (.var .z) (r.ren Ren.wk.lift))
    (fun γ _ => hv γ) ((call_sub (r := r) (a := a)).symm ▸ h) ((call_sub (r := r) (a := a')).symm ▸ g)
  rwa [call_sub, call_sub] at e

private theorem call_type {e : Tm sig .pure Γ .unit}
    (h : D (.reg .part L.wk r (input (ptAny x).wk ((sp SEOp.write).postAt a e) F.wk) ε)) :
    D (.reg .part L (.op SEOp.write a r) (input (ptAny x) ((sp SEOp.write).preAt a e) F) Fx.none) := by
  rw [input_swap] at h ⊢
  have t := CDer.op (Sg := specs A) (𝓔 := eff A) (L := L) (F := (liftA T (ptAny x)).star F)
    (ε := ε) (f := .write) .part a e h
  exact .subEffectReg .part t (Fx.le_none _)

private theorem arbitrary
    (all : ∀ (Δ : Ctx sig) (x y : Key Δ) (u v : Word Δ), Exchange A b x y u v) :
    Schema A b := by
  intro Γ x a e F k L r ε h
  let y : Key Γ := .letpair a (.var (.s .z))
  let v : Word Γ := .letpair a (.var .z)
  have hv (γ : (I).env Γ) : (I).val a γ = (I).val (.pair y v) γ := by
    rw [Std.val_pair]
    dsimp only [y, v]
    simp only [Model.val, Model.var]
  have pre : (sp SEOp.write).preAt a e = (sp SEOp.write).preAt (.pair y v) e := by
    refine Assn.ext (fun γ => ?_)
    dsimp only [Spec.preAt]
    rw [hv]
  have post : (sp SEOp.write).postAt a e = (sp SEOp.write).postAt (.pair y v) e := by
    refine Assn.ext (fun γ => ?_)
    dsimp only [Spec.postAt]
    rw [hv]
  have g := post ▸ h
  have f := g
  rw [write_postAt] at f
  have e' := unknown (x := x) (y := y) (v := v) (L := L) (F := F) all f
  have h₁ := call_type (F := F) h
  have g₁ := call_type (F := F) g
  have h₂ := typed (f := .write) (v := a) (e := e) (F := F) .after (determinate x) h
  have g₂ := typed (f := .write) (v := .pair y v) (e := e) (F := F) .after (determinate x) g
  rw [pre, write_preAt] at h₁ h₂ ⊢
  rw [write_preAt] at g₁ g₂
  exact (reset_eq (arg_eq hv h₁ g₁)).transReg (e'.transReg (arg_eq hv h₂ g₂).symmReg)

/-- For a reset of x ↦ −, an original derivation for just two addresses
and one temporary word is equivalent to the whole changing-write schema.
The general input does not name the old word, and the argument can be
any pure pair-valued term. This theorem does not assert the test. -/
theorem schema_iff :
    Test A b (.var (.s (.s .z)) : Key [.base .val, .base .loc, .base .loc])
      (.var (.s .z)) (numT 0) (numT 0) (.var .z) ↔ Schema A b := by
  rw [symbolic_iff]
  refine ⟨arbitrary, ?_⟩
  intro h Γ x y u v F k L r ε hr
  exact (h Γ x (.pair y v) .unit F k L r ε hr).eqConseq (narrow u)

end Argument

end SSA.WriteExcursion.Proofs
