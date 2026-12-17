module

public import Silmaril.SSA.BasePreservation.InlineModel.Defs

/-! # Reindexing the instrumentation in values and labels

Original results for Neel Krishnaswami’s *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/inline-independence.md`. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.InlineModel
open Nom Ref SSA.Std SepAlg BaseStructure BaseStructure.Standard Escape JointExits
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {A B : sig.Ty} {l k : sig.LTy} {T : sig.CTy}
local notation "Md" => model N

namespace Keys

theorem read_wk (a : Keys Γ) (γ : (Md).env Γ) (x : (Md).ty A) :
    a.wk.read (N := N) (γ, x) = a.read γ := by
  simp only [read, wk, Tm.wk, Model.val_ren]
  rw [Model.renEnv_wk]

theorem Rel.lift {a : Keys Γ} {b : Keys Δ} {σ : Subst Γ Δ} (e : Rel (N := N) a σ b) :
    Rel (N := N) (a.wk (A := A)) σ.lift b.wk := by
  rintro ⟨δ, x⟩
  rw [Model.substEnv_lift, read_wk, read_wk, e]

theorem pick_subst {a : Keys Γ} {b : Keys Δ} {σ : Subst Γ Δ} (e : Rel (N := N) a σ b)
    (t : RTm Md (Addr :: Γ) l .reg) : b.pick (t.subst σ.lift) = (a.pick t).substS σ.lift := by
  apply Assn.ext
  rintro ⟨δ, x⟩
  change _ = (a.pick t).sat ((Md).substEnv σ.lift (δ, x))
  rw [Model.substEnv_lift]
  have h : b.Hit (t.subst σ.lift) δ ↔ a.Hit t ((Md).substEnv σ δ) := by
    unfold Hit
    rw [Mark.subst, e δ]
  simp only [pick, destination]
  rw [h, e δ]

theorem pick_ssubst (a : Keys Γ) (t : RTm Md (Addr :: Γ) l .reg) (u : RTm Md Γ k (.lab l)) :
    a.pick (t.ssubst u.wk) = a.pick t := by
  apply Assn.ext
  intro δ
  have h : a.Hit (t.ssubst u.wk) δ.1 ↔ a.Hit t δ.1 := Mark.ssubst u
  simp only [pick, destination]
  rw [h]

end Keys

namespace Proofs

theorem instrumentOp_subst {a : Keys Γ} {b : Keys Δ} {σ : Subst Γ Δ} (e : Keys.Rel (N := N) a σ b)
    (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) (t u : RTm Md (sig.etrg f :: Γ) l .reg) :
    instrumentOp b f (v.subst σ) (t.subst σ.lift) (u.subst σ.lift) = (instrumentOp a f v t u).subst σ := by
  cases f <;> try rfl
  simp only [instrumentOp, logKey, RTm.subst, subst_wk, Keys.pick_subst e, numT, Tm.subst, Subst.lift, Tm.up]

theorem instrument_subst (r : RTm Md Γ l T) {a : Keys Γ} {b : Keys Δ} {σ : Subst Γ Δ}
    (e : Keys.Rel (N := N) a σ b) :
    instrument b (r.subst σ) = (instrument a r).subst σ := by
  induction r generalizing Δ with
  | op f v r ih =>
    rw [RTm.subst, instrument, instrument, ih e.lift, instrumentOp_subst e]
  | top | stoup | abort => rfl
  | _ =>
    simp only [instrument, RTm.subst]
    congr 1 <;> first
      | apply_assumption; exact e
      | apply_assumption; exact e.lift
      | apply_assumption; exact e.lift.lift

theorem instrument_ren (r : RTm Md Γ l T) {a : Keys Γ} {b : Keys Δ} (ρ : Ren Γ Δ)
    (e : ∀ δ : (Md).env Δ, b.read δ = a.read ((Md).renEnv ρ δ)) :
    instrument b (r.ren ρ) = (instrument a r).ren ρ := by
  rw [← subst_ofRen, ← subst_ofRen]
  exact instrument_subst r (fun δ => by rw [Model.substEnv_ofRen, e])

theorem instrument_wk (a : Keys Γ) (r : RTm Md Γ l T) :
    instrument (a.wk (A := A)) r.wk = (instrument a r).wk := by
  apply instrument_ren
  rintro ⟨γ, x⟩
  rw [Model.renEnv_wk, Keys.read_wk]

theorem instrumentOp_ssubst (a : Keys Γ) (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f))
    (t u : RTm Md (sig.etrg f :: Γ) l .reg) (r s : RTm Md Γ k (.lab l)) :
    instrumentOp a f v (t.ssubst r.wk) (u.ssubst s.wk) = (instrumentOp a f v t u).ssubst s := by
  cases f <;> try rfl
  simp only [instrumentOp, logKey, RTm.ssubst, ← ssubst_wk, Keys.pick_ssubst]

theorem instrument_ssubst (r : RTm Md Γ l T) (a : Keys Γ) (s : RTm Md Γ k (.lab l)) :
    instrument a (r.ssubst s) = (instrument a r).ssubst (instrument a s) := by
  induction r generalizing k with
  | op f v r ih => rw [RTm.ssubst, instrument, instrument, ih, instrument_wk, instrumentOp_ssubst]
  | _ => simp only [instrument, RTm.ssubst, *, instrument_wk]

variable {m : Mode} {ε δ : Fx} {L : LTyR (model N) Γ l} {P Q : Assn (model N) Γ}
  {r s : RTm (model N) Γ l .reg} {a : Keys Γ} {i : Option ℕ}
  {K : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}

theorem instrument_one (a : Keys Γ) (r : RTm Md (A :: Γ) l T) (v : Tm sig .pure Γ A) :
    instrument a (r.subst₁ v) = (instrument a.wk r).subst₁ v := by
  apply instrument_subst
  intro δ
  rw [Model.substEnv_cons, Model.substEnv_id, Keys.read_wk]

theorem instrument_two (a : Keys Γ) (r : RTm Md (B :: A :: Γ) l T) (v : Tm sig .pure Γ A)
    (w : Tm sig .pure Γ B) : instrument a (r.subst₂ v w) = (instrument a.wk.wk r).subst₂ v w := by
  apply instrument_subst
  intro δ
  rw [Model.substEnv_cons, Model.substEnv_cons, Model.substEnv_id, Keys.read_wk, Keys.read_wk]

theorem instrument_top (a : Keys Γ) (r : RTm Md (B :: Γ) l T) (v : Tm sig .pure (A :: Γ) B) :
    instrument a.wk (r.substTop v) = (instrument a.wk r).substTop v := by
  apply instrument_subst
  rintro ⟨γ, x⟩
  rw [Model.substEnv_cons, Model.substEnv_wk, Keys.read_wk, Keys.read_wk]

theorem instrument_pair (a : Keys Γ) (r : RTm Md (.prod A B :: Γ) l T) :
    instrument a.wk.wk (r.subst Subst.pair) = (instrument a.wk r).subst Subst.pair := by
  apply instrument_subst
  rintro ⟨⟨γ, x⟩, y⟩
  rw [Subst.pair, Model.substEnv_cons, Model.substEnv_wk₂, Keys.read_wk, Keys.read_wk, Keys.read_wk]

theorem instrument_insert (a : Keys Γ) (r : RTm Md (A :: Γ) l T) :
    instrument (a.wk (A := B)).wk (r.ren Ren.wk.lift) = (instrument a.wk r).ren Ren.wk.lift := by
  apply instrument_ren
  rintro ⟨⟨γ, x⟩, y⟩
  rw [Model.renEnv_lift, Model.renEnv_wk, Keys.read_wk, Keys.read_wk, Keys.read_wk]

theorem instrument_swap (a : Keys Γ) (r : RTm Md (B :: A :: Γ) l T) :
    instrument a.wk.wk (r.ren Ren.swap) = (instrument a.wk.wk r).ren Ren.swap := by
  apply instrument_ren
  rintro ⟨⟨γ, x⟩, y⟩
  rw [Model.renEnv_swap, Keys.read_wk, Keys.read_wk, Keys.read_wk, Keys.read_wk]

theorem instrument_havoc (a : Keys Γ) : instrument a (r.havoc P) = (instrument a r).havoc P := by
  simp only [RTm.havoc, instrument, instrument_wk]

theorem instrument_choice (a : Keys Γ) : instrument a (r.choice s) = (instrument a r).choice (instrument a s) := by
  simp only [RTm.choice, instrument, instrument_wk]

end Proofs

end SSA.BasePreservation.InlineModel
