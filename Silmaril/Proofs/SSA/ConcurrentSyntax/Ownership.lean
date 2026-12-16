module

public import Silmaril.SSA.ConcurrentSyntax.Defs
import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-!
# S7. Ownership at fork and lock creation

Extends Neel Krishnaswami's *ssa-v2*, `notes/concurrent/theorems.md` §6.1.
See `docs/projects/compilers/ssa-concurrent-syntax.md` for scope and attribution.
-/

public section

namespace SSA.ConcurrentSyntax.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}

private def needs : CTm T Γ l .reg → I.env Γ → LPart 𝔸 W T.Fml → Prop
  | .fork P _ _ _, γ, z | .newlock P _, γ, z => ∃ p ∈ P.assn.sat γ, Sub p z
  | _, _, _ => True

private theorem needs_mono (r : CTm T Γ l .reg) {γ : I.env Γ} {x y : LPart 𝔸 W T.Fml}
    (h : needs r γ x) (k : Sub x y) : needs r γ y := by
  cases r <;> try exact trivial
  all_goals obtain ⟨p, hp, b⟩ := h; exact ⟨p, hp, b.trans k⟩

private theorem needs_wk (r : CTm T Γ l .reg) {A : S.Ty} (γ : I.env Γ) (a : I.ty A)
    (w : LPart 𝔸 W T.Fml) (h : needs r.wk (γ, a) w) : needs r γ w := by
  cases r <;> try exact trivial
  all_goals simpa only [needs, CTm.ren, FmlIn.ren, FmlIn.assn, FmlIn.map, I.renEnv_wk] using h

private def NeedJudg : CJudg T 𝓔 → Prop
  | .reg _ _ r Q _ => ∀ γ z, z ∈ Q.sat γ → needs r γ z
  | _ => True

private theorem need_judg {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) : NeedJudg j := by
  induction h <;> try exact trivial
  all_goals try assumption
  all_goals intro γ z hz
  all_goals try exact trivial
  case bot => exact hz.elim
  case conseq hp ih => exact ih γ z (hp γ hz)
  case or h g => exact hz.elim (h γ z) (g γ z)
  case frameReg h =>
    obtain ⟨a, b, ha, _, j⟩ := hz
    exact needs_mono _ (h γ a ha) ⟨b, join_comm j⟩
  case roInv h =>
    obtain ⟨a, b, ha, _, j⟩ := hz
    exact needs_mono _ (h γ a ha.1) ⟨b, join_comm j⟩
  case exReg h =>
    obtain ⟨a, ha⟩ := hz
    exact needs_wk (T := T) _ γ a z (h (γ, a) z ha)
  all_goals obtain ⟨p, b, hp, _, j⟩ := hz; exact ⟨p, hp, b, join_comm j⟩

theorem fork_requires {μ : Mode} {P Q : FmlIn T Γ} {c : CTm T Γ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) l .reg} {F : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDer Sg 𝓔 Ax (.reg μ L (.fork P Q c r) F ε)) : F.Entails (P.assn.star .top) := by
  intro γ z hz
  obtain ⟨p, hp, f, j⟩ := need_judg h γ z hz
  exact ⟨p, f, hp, trivial, join_comm j⟩

theorem newlock_requires {μ : Mode} {R : FmlIn T Γ}
    {r : CTm T (.base T.lck :: Γ) l .reg} {F : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDer Sg 𝓔 Ax (.reg μ L (.newlock R r) F ε)) : F.Entails (R.assn.star .top) := by
  intro γ z hz
  obtain ⟨p, hp, f, j⟩ := need_judg h γ z hz
  exact ⟨p, f, hp, trivial, join_comm j⟩

/-- Even with a precise transfer formula, the sequential side of fork-join
    can type on an empty heap that cannot supply the child with its cell. -/
theorem fork_join_expansion_fails (Sg : Specs (Std.model 𝔸)) (𝓔 : CEffAlg (Std.thr 𝔸))
    (Ax : CAx (Std.thr 𝔸)) :
    ∃ (P : FmlIn (Std.thr 𝔸) [.base .loc]) (c r : CTm (Std.thr 𝔸) [.base .loc] (.arr .unit) .reg),
      (∀ γ, Precise (Std.thr 𝔸).sem (P.at γ)) ∧
      accepts Sg 𝓔 Ax .emp (.slet (.lam r.wk) c) ∧
      ¬ accepts Sg 𝓔 Ax .emp (.fork P P c (.join (.var .z) r.wk)) := by
  let P : FmlIn (Std.thr 𝔸) [.base .loc] := (Std.BodyIn.pt (.var .z) (Std.numT 0)).fml 0
  let c : CTm (Std.thr 𝔸) [.base .loc] (.arr .unit) .reg := .app .stoup .unit
  refine ⟨P, c, c, fun _ => Std.thr_precise _, ⟨𝓔.one, ?_⟩, ?_⟩
  · refine .sletReg _ (M := .arr .unit .top (𝓔.fx (𝓔.one (Γ := [.unit, .base .loc])))) ?_ ?_
    · exact .lam _ (.conseq _ (.app _ (.stoup _) .unit (Fx.one_le _)) (fun _ _ _ => trivial))
    · exact .conseq _ (.app _ (.stoup _) .unit
        ⟨fun _ => 𝓔.pred_one _, fun _ => 𝓔.pred_one _, fun _ => 𝓔.pred_one _⟩) (fun _ _ _ => trivial)
  · rintro ⟨_, h⟩
    have e := fork_requires h
    rw [show P.assn = _ from Std.fml_pt_assn _ _ _] at e
    obtain ⟨a⟩ := (inferInstance : Nonempty 𝔸)
    obtain ⟨p, q, hp, _, j⟩ := e (PUnit.unit, a) (show emp = (emp : LPart 𝔸 (Heap 𝔸) (Std.Fml 𝔸)) from rfl)
    have hv : p.1.1 = Heap.single a (.num 0) := by
      simpa [Std.pt, Std.numT, Ref.Model.val, Ref.Model.var, Std.pop] using hp.1
    have ha := Heap.join_val j.1.1 (hv ▸ Std.single_val_self a (.num 0))
    cases ha

end SSA.ConcurrentSyntax.Proofs
