module

public import Silmaril.SSA.Conservativity.Defs
import Silmaril.Proofs.SSA.Conservativity.Typing
import Silmaril.Proofs.SSA.Conservativity.Annotated

public section

namespace SSA.Conservativity.Proofs

open Ref Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {p : S.CTy} {b : Bool}

private theorem typed (h : FreePre Sg) (u : LTm S Γ l p) :
    Typed Sg 𝓔 Ax (plain T Γ l) u (result T Γ p) := by
  cases p with
  | reg => exact type_reg h u .top
  | lab _ => exact type_lab h u

-- Make a slot for the scrutinee beneath one or two bound variables.
private theorem slot {A B C : S.Ty} (v : Tm S .pure Γ C) (r : Reg S (B :: A :: Γ) l) :
    (r.ren Ren.wk.lift.lift).subst ((Subst.id Γ).cons v).lift.lift = r := by
  rw [LTm.subst_ren, ← Subst.lift_renL, ← Subst.lift_renL, Subst.renL_wk_cons,
    Subst.lift_id, Subst.lift_id, LTm.subst_id]

private theorem changeValue (h : FreePre Sg) {A : S.Ty} {v w : Tm S .pure Γ A}
    (hv : VEqv v w) (c : Reg S (A :: Γ) l) {r s : Reg S Γ l}
    (er : c.subst₁ v = r) (es : c.subst₁ w = s) :
    Annotated Sg 𝓔 Ax (plain T Γ l) r s .top := by
  subst r
  subst s
  exact .value c hv (type_reg h _ .top) (type_reg h _ .top)

private theorem axiomStep (h : FreePre Sg) {u v : LTm S Γ l p} (a : LAx u v) :
    Annotated Sg 𝓔 Ax (plain T Γ l) u v (result T Γ p) :=
  .ax a (typed h u) (typed h v)

theorem conway_annotated (h : FreePre Sg) {u v : LTm S Γ l p} (a : Conway u v) :
    Annotated Sg 𝓔 Ax (plain T Γ l) u v (result T Γ p) := by
  induction a with
  | refl _ u => exact .refl (typed h u)
  | symm _ _ ih => exact .symm ih
  | trans _ _ _ ih ik => exact .trans ih ik
  | fst_congr _ _ ih => exact .fst ih
  | snd_congr _ _ ih => exact .snd ih
  | pair_congr _ _ _ ih ik => exact .pair ih ik
  | fix_congr _ _ _ ih ik => exact .fix ih ik
  | slet_congr _ _ _ ih ik => exact .slet ih ik
  | lam_congr _ _ ih =>
    rw [← plain_wk] at ih
    exact .lam Fx.none ih
  | @app_congr _ Γ l A t t' v w _ hv ih =>
    refine .trans (.app v ih) (changeValue h hv (.app t'.wk (.var .z)) ?_ ?_)
    all_goals simp only [LTm.subst, LTm.subst₁_wk, Tm.subst, Tm.up_pure]; rfl
  | @let_congr _ Γ l A v w r s hv _ ih =>
    rw [← plain_wk] at ih
    refine .trans (.let_ v (.conseq ih fun _ _ _ => trivial))
      (changeValue h hv (.let_ (.var .z) s.wk₁) ?_ ?_)
    all_goals simp only [LTm.subst, LTm.wk₁_subst_lift_cons, Subst.lift_id,
      LTm.subst_id, Tm.subst, Tm.up_pure]; rfl
  | @op_congr _ Γ l f v w r s hv _ ih =>
    obtain ⟨e, he⟩ := h f v
    rw [← plain_wk] at ih
    refine .trans (.conseq (.op v e .top (.conseq ih fun _ _ _ => trivial)) (frame_pre he .top))
      (changeValue h hv (.op f (.var .z) s.wk₁) ?_ ?_)
    all_goals simp only [LTm.subst, LTm.wk₁_subst_lift_cons, Subst.lift_id,
      LTm.subst_id, Tm.subst, Tm.up_pure]; rfl
  | @letpair_congr _ Γ l A B v w r s hv _ ih =>
    rw [← plain_wk, ← plain_wk] at ih
    refine .trans (.letpair v (.conseq ih fun _ _ _ => trivial))
      (changeValue h hv (.letpair (.var .z) (s.ren Ren.wk.lift.lift)) ?_ ?_)
    all_goals simp only [LTm.subst, slot, Tm.subst, Tm.up_pure]; rfl
  | @case_congr _ Γ l A B v w r s t u hv _ _ ih ik =>
    rw [← plain_wk] at ih ik
    refine .trans (.case v (.conseq ih fun _ _ _ => trivial) (.conseq ik fun _ _ _ => trivial))
      (changeValue h hv (.case (.var .z) s.wk₁ u.wk₁) ?_ ?_)
    all_goals simp only [LTm.subst, LTm.wk₁_subst_lift_cons, Subst.lift_id,
      LTm.subst_id, Tm.subst, Tm.up_pure]; rfl
  | abort_congr _ hv =>
    refine changeValue h hv (.abort (.var .z)) ?_ ?_
    all_goals simp only [LTm.subst, Tm.subst, Tm.up_pure]; rfl
  | fix_unif no => exact (no rfl).elim
  | _ => apply axiomStep h; rule_by_tag SSA.LAx

theorem conway_cder (h : FreePre Sg) {u v : LTm S Γ l p} (a : Conway u v) :
    CEq Sg 𝓔 Ax b (plainEq T u v) := by
  have he := annotated_cder (b := b) (conway_annotated (𝓔 := 𝓔) (Ax := Ax) h a)
  cases p <;> exact he

-- Stoup substitution respects equality at trivial refinements. Use slet-β
-- twice so no closure of the chosen region axioms is needed.
private theorem compose (fp : FreePre Sg) {m : S.LTy} {s s' : Lbl S Γ l k} {t t' : Lbl S Γ k m}
    (a : Annotated Sg 𝓔 Ax (plain T Γ l) s s' (plain T Γ k))
    (d : Annotated Sg 𝓔 Ax (plain T Γ k) t t' (plain T Γ m)) :
    Annotated Sg 𝓔 Ax (plain T Γ l) (t.ssubst s) (t'.ssubst s') (plain T Γ m) :=
  .trans (.symm (axiomStep fp (.slet_beta s t))) (.trans (.slet a d) (axiomStep fp (.slet_beta s' t')))

-- Transport the unfolding of the second loop through the commuting square.
-- The first loop has a unique solution by the supplied decreasing variant.
theorem measured_uniformity {m n : S.LTy} (fp : FreePre Sg) (s : Lbl S Γ l k)
    (h : Lbl S Γ n m) (t : Lbl S Γ (.prod k m) m) (t' : Lbl S Γ (.prod k n) n)
    (square : Annotated Sg 𝓔 Ax (plain T Γ (.prod k n))
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') (plain T Γ m))
    {O : S.Ty} (M : LTyR T.parts (O :: Γ) m) (covers : M.ex = plain T Γ m)
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (equi : ∀ (π : FinPerm 𝔸) x y, ρ x y → ρ (π • x) (π • y)) (wf : WellFounded ρ)
    (dec : CDer Sg 𝓔 Ax (.lab .part (.prod (plain T Γ k).wk (M.lower ρ equi)) (t.emb T).wk M)) :
    CEq Sg 𝓔 Ax b (plainEq T (.fix s t) (h.ssubst (.fix s t'))) := by
  let x := LTm.fix s t'
  let z := LTm.pair s x
  have sq := compose fp (.refl (typed fp z)) square
  rw [LTm.ssubst_ssubst, LTm.ssubst_ssubst] at sq
  simp only [LTm.ssubst, LTm.ssubst_ssubst] at sq
  have left := compose fp (𝓔 := 𝓔) (Ax := Ax)
    (.pair (axiomStep fp (.fst_pair s x))
      (compose fp (axiomStep fp (.snd_pair s x)) (.refl (typed fp h)))) (.refl (typed fp t))
  have right := compose fp (𝓔 := 𝓔) (Ax := Ax) (axiomStep fp (.fix_beta s t')) (.refl (typed fp h))
  have solution := annotated_cder (b := b) (right.trans (sq.symm.trans left))
  change CDer Sg 𝓔 Ax (.eqLab b (plain T Γ l) ((h.ssubst x).emb T)
    ((t.ssubst (.pair s (h.ssubst x))).emb T) (plain T Γ m)) at solution
  rw [← covers, LTm.emb_ssubst t] at solution
  have uniq := CDer.fixUnique ρ equi wf (type_lab fp s) dec solution
  rw [covers] at uniq
  exact .symmLab uniq

end SSA.Conservativity.Proofs
