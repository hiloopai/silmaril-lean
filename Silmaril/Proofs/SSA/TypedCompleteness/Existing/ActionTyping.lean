module

public import Silmaril.SSA.TypedCompleteness.Existing.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Existing.Actions
public import Silmaril.Proofs.SSA.TypedCompleteness.Dispatch

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Existing.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize fragment heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
open scoped Pointwise
open SSA.TypedCompleteness.Proofs (wk_set realize_ren)

@[expose] noncomputable def wp (L : LTyR (model N) Γ l) (r : Reg sig Γ l) : Assn (model N) Γ where
  sat γ := {w | Returns L γ ((realize (model N) r).den γ) w}
  smul_mem π γ w := by
    rintro ⟨a, u, hx, hu⟩
    refine ⟨π • a, π • u, ?_, LTyR.at_smul_mem π L γ a u hu⟩
    have h := Machine.Exits.smul (Machine.withGhost_equivariant equivariant) hx π
    have e : π • (realize (model N) r).den γ = (realize (model N) r).den (π • γ) :=
      RTm.den_smul π (realize (model N) r) γ
    rwa [e, Finset.map_empty] at h

@[expose] def RegTotal (N : Type) [DecidableEq N] [Infinite N] (r : Reg sig Γ l) : Prop :=
  ∀ (L : LTyR (model N) Γ l) (P : Assn (model N) Γ), P.Entails (wp L r) →
    Der (specs N) (effects N) (.reg .tot (L.set .detNb) (realize (model N) r) P Fx.detNb)

variable {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f)) (r : Reg sig (sig.etrg f :: Γ) l)

-- The remainder can be arbitrarily large. It suffices to name the
-- specification ghost (the old value for read, unit for write/free).
private noncomputable def rest (L : LTyR (model N) Γ l) :
    Assn (model N) (((specs N).sp f).G :: Γ) where
  sat δ := {g | ∃ b h u, h ∈ ((specs N).sp f).post ((model N).val v δ.1) δ.2 b ∧
    Join h g u ∧ u ∈ (wp L.wk r).sat (δ.1, b)}
  smul_mem π δ g := by
    rintro ⟨b, h, u, hh, hj, hu⟩
    refine ⟨π • b, π • h, π • u, ?_, NomSepAlg.join_smul π hj, (wp L.wk r).smul_mem π _ _ hu⟩
    change π • h ∈ ((specs N).sp f).post ((model N).val v (π • δ.1)) (π • δ.2) (π • b)
    rw [Model.val_smul]
    exact ((specs N).sp f).post_smul π _ _ _ _ hh

private theorem pre_cover (L : LTyR (model N) Γ l) (hf : f ≠ .ch ∧ f ≠ .alloc) :
    (wp L (.op f v r)).Entails ((((specs N).sp f).preAt v.wk (.var .z)).star (rest v r L)).ex := by
  rintro γ w ⟨a, u, hx, hu⟩
  obtain ⟨b, q, hb, hq⟩ := split_bind (supports_act v γ) hx
  obtain ⟨e, h, h', g, hh, hj, hh', hj'⟩ := act_spec hf hb
  refine ⟨e, h, g, ?_, ⟨b, h', q, hh', hj', a, u, hq, ?_⟩, hj⟩
  · change h ∈ ((specs N).sp f).pre ((model N).val v.wk (γ, e)) ((model N).val (.var .z) (γ, e))
    rw [Tm.wk, Model.val_ren, Model.renEnv_wk]
    simpa only [Model.val, Model.var] using hh
  · rwa [LTyR.at_wk]

private theorem post_cover (L : LTyR (model N) Γ l) (hf : f ≠ .ch ∧ f ≠ .alloc) :
    ((((specs N).sp f).postAt v.wk (.var .z)).star (rest v r L).wk).Entails
      (wp L.wk.wk (r.ren Ren.wk.lift)) := by
  rintro ⟨⟨γ, e⟩, b⟩ w ⟨h, g, hh, ⟨b', h', u, hh', hj', a, q, hx, hq⟩, hj⟩
  change h ∈ ((specs N).sp f).post ((model N).val v.wk (γ, e)) ((model N).val (.var .z) (γ, e)) b at hh
  rw [Tm.wk, Model.val_ren, Model.renEnv_wk] at hh
  simp only [Model.val, Model.var] at hh
  obtain ⟨rfl, rfl⟩ := post_unique hf hh hh'
  obtain rfl := join_func hj hj'
  refine ⟨a, q, ?_, ?_⟩
  · rw [← realize_ren, RTm.den_ren, Model.renEnv_lift, Model.renEnv_wk]
    exact hx
  · rw [LTyR.at_wk, LTyR.at_wk]
    rwa [LTyR.at_wk] at hq

theorem op_total (hf : f ≠ .ch ∧ f ≠ .alloc)
    (ih : RegTotal N (r.ren (Ren.wk (A := ((specs N).sp f).G)).lift)) :
    RegTotal N (.op f v r) := by
  intro L P hp
  refine .conseq (Der.exReg (A := ((specs N).sp f).G) ?_) (fun γ w h => pre_cover v r L hf γ (hp γ h))
  have hc := ih L.wk.wk _ (post_cover v r L hf)
  rw [← wk_set, ← wk_set, ← realize_ren] at hc
  refine .subEffectReg (𝓔 := effects N) (ε := (actFx f).both Fx.detNb) ?_ ?_
  · exact Der.op (𝓔 := effects N) (ε := Fx.detNb) v.wk (.var .z) hc
  · apply Fx.le_both _ (Fx.le_refl _)
    cases f with
    | ch => exact (hf.1 rfl).elim
    | read => exact Fx.one_le _
    | write | alloc | free => exact Fx.le_refl _

end SSA.TypedCompleteness.Existing.Proofs
