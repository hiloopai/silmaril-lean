module

public import Silmaril.Proofs.SSA.RecordSaturation.Numerals
import Silmaril.SSA.Krishnaswami.Conc.MetaBeta.Thms
import Silmaril.SSA.RuleCorrespondence.Control

/-! Split a witness by substitutions retaining all visible names. -/

public section

namespace SSA.RecordSaturation.Proofs

open Ref Nom SSA.Std BaseStructure HeapTypicality BaseRuleRepair

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
  {A B Y : sig.Ty} {L : LTyR (model N) Γ l} {M : LTyR (model N) (Y :: Γ) k}
  {t u : RTm (model N) Γ l (.lab k)}

local notation "D" => Der (specs N) (effects N)

private theorem reindex (σ : Subst Γ Δ) (e : Tm sig .pure Δ Y)
    (h : ∀ δ : (model N).env Δ, supp (𝔸 := N) ((model N).substEnv (σ.cons e) δ) = supp δ)
    (d : D (.eqLab L.wk t.wk u.wk M)) :
    D (.eqLab (L.substS σ) (t.subst σ) (u.subst σ) (M.substS (σ.cons e))) := by
  have p := der_subst (heapSubst N) d (σ.cons e) h
  have red (v : RTm (model N) Γ l (.lab k)) : v.wk.subst (σ.cons e) = v.subst σ := by
    rw [wk_eq_subst, subst_subst]
    congr 1
    funext T x
    simp [Subst.comp, Subst.ofRen, Ren.wk, Tm.subst, Subst.cons]
  simpa only [subst, LTyR.substS_wk_cons, red] using p

private theorem zero_ok : ¬ ExFailure N Γ .zero := by
  rw [ex_failure_iff]
  rintro ⟨C, T, v, w, P, _, d, hn⟩
  let Q : Assn (model N) (T :: Γ) := (P.map (fun (γ : (model N).env (.zero :: T :: Γ)) =>
    ((γ.1.1, γ.2), γ.1.2)) fun _ _ => rfl).ex
  have h : Q.Entails .bot := by
    rintro ⟨γ, x⟩ s ⟨a, _⟩
    exact a.elim
  have e := presuppose d
  apply hn
  exact arrow_ext (ex_typed e.left) (ex_typed e.right) (Der.bot.conseq h) (Der.bot.conseq h)
    ((Der.botEq _ _).conseqEq h)

private theorem unit_ok : ¬ ExFailure N Γ .unit := by
  rintro ⟨l, k, L, t, u, M, d, hn⟩
  have eq := reindex (Subst.id Γ) .unit (by
    intro δ
    rw [Model.substEnv_cons, Model.substEnv_id, supp_cons_val]) d.equation
  rw [LTyR.substS_id, RuleCorrespondence.subst_identity, RuleCorrespondence.subst_identity] at eq
  refine hn.fails (on_subset ?_ eq)
  intro γ x
  rw [LTyR.at_ex, LTyR.substS, LTyR.at_map, Model.substEnv_cons, Model.substEnv_id]
  rintro w ⟨⟨⟩, hw⟩
  simpa only [Model.val] using hw

private abbrev shift (A : sig.Ty) (Γ : Ctx sig) := Subst.ofRen (Ren.wk (Γ := Γ) (A := A))
private abbrev left (A B : sig.Ty) (Γ : Ctx sig) :=
  (shift A Γ).cons (Tm.inl (B := B) (.var .z))
private abbrev right (A B : sig.Ty) (Γ : Ctx sig) :=
  (shift B Γ).cons (Tm.inr (A := A) (.var .z))

private theorem sum_ok (hm : ¬ ExFailure N Γ (.base .val))
    (ha : ¬ ExFailure N Γ A) (hb : ¬ ExFailure N Γ B) : ¬ ExFailure N Γ (.sum A B) := by
  rintro ⟨l, k, L, t, u, M, d, hn⟩
  have a : D (.eqLab L.wk t.wk u.wk (M.substS (left A B Γ))) := by
    have z := reindex (shift A Γ) (.inl (.var .z)) (by
      rintro ⟨γ, x⟩
      rw [Model.substEnv_cons, shift, Model.substEnv_ofRen, Model.renEnv_wk, Model.val,
        Model.val_var, supp_prod, supp_prod, Res.supp_inl]
      rfl) d.equation
    simpa only [shift, ← wk_eq_subst, LTyR.substS_ofRen, ← LTyR.wk_eq_ren] using z
  have b : D (.eqLab L.wk t.wk u.wk (M.substS (right A B Γ))) := by
    have z := reindex (shift B Γ) (.inr (.var .z)) (by
      rintro ⟨γ, x⟩
      rw [Model.substEnv_cons, shift, Model.substEnv_ofRen, Model.renEnv_wk, Model.val,
        Model.val_var, supp_prod, supp_prod, Res.supp_inr]
      rfl) d.equation
    simpa only [shift, ← wk_eq_subst, LTyR.substS_ofRen, ← LTyR.wk_eq_ren] using z
  refine hn.fails (on_subset ?_ (numeric_meet hm (hide ha a) (hide hb b)))
  intro γ x
  rw [LTyR.at_meet, LTyR.at_ex, LTyR.at_ex, LTyR.at_ex]
  rintro w ⟨(a | b), hw⟩
  · left; refine ⟨a, ?_⟩
    rw [LTyR.substS, LTyR.at_map, left, Model.substEnv_cons, shift, Model.substEnv_ofRen,
      Model.renEnv_wk, Model.val, Model.val_var]
    exact hw
  · right; refine ⟨b, ?_⟩
    rw [LTyR.substS, LTyR.at_map, right, Model.substEnv_cons, shift, Model.substEnv_ofRen,
      Model.renEnv_wk, Model.val, Model.val_var]
    exact hw

private abbrev both (A B : sig.Ty) (Γ : Ctx sig) :=
  ((shift A Γ).comp (shift B (A :: Γ))).cons (Tm.pair (.var (.s .z)) (.var .z))

private theorem pair_env (γ : (model N).env Γ) (a : (model N).ty A) (b : (model N).ty B) :
    (model N).substEnv (both A B Γ) ((γ, a), b) = (γ, (a, b)) := by
  rw [both, Model.substEnv_cons, Model.substEnv_comp, shift, shift,
    Model.substEnv_ofRen, Model.substEnv_ofRen, Model.renEnv_wk, Model.renEnv_wk]
  simp only [Model.val, Model.var]

private theorem product_ok (ha : ¬ ExFailure N Γ A) (hb : ¬ ExFailure N (A :: Γ) B) :
    ¬ ExFailure N Γ (.prod A B) := by
  rintro ⟨l, k, L, t, u, M, d, hn⟩
  have s (δ : (model N).env (B :: A :: Γ)) : supp (𝔸 := N) ((model N).substEnv (both A B Γ) δ) = supp δ := by
    rcases δ with ⟨⟨γ, a⟩, b⟩
    rw [pair_env]
    simp only [supp_prod, Finset.union_assoc]
  have z := reindex _ _ s d.equation
  have e : D (.eqLab L.wk.wk t.wk.wk u.wk.wk (M.substS (both A B Γ))) := by
    simpa only [← subst_type_comp, ← subst_subst, shift, ← wk_eq_subst, LTyR.substS_ofRen,
      ← LTyR.wk_eq_ren] using z
  refine hn.fails (on_subset ?_ (hide ha (hide hb e)))
  intro γ x
  rw [LTyR.at_ex, LTyR.at_ex]
  rintro w ⟨⟨a, b⟩, hw⟩
  refine ⟨a, ?_⟩
  rw [LTyR.at_ex]
  refine ⟨b, ?_⟩
  rwa [LTyR.substS, LTyR.at_map, pair_env]

theorem base_failure_iff :
    (∃ Γ Y, ExFailure N Γ Y) ↔ ∃ Γ b, SingleFailure N Γ (.base b) := by
  constructor
  · rintro ⟨Γ, Y, f⟩
    by_contra h
    have base (Γ : Ctx sig) (b : SBase) : ¬ ExFailure N Γ (.base b) :=
      fun g => h ⟨Γ, b, ex_failure_iff.mp g⟩
    suffices ∀ (Y : sig.Ty) (Γ : Ctx sig), ¬ ExFailure N Γ Y from this Y Γ f
    intro Y
    induction Y with
    | unit => exact fun _ => unit_ok
    | zero => exact fun _ => zero_ok
    | base b => exact fun Γ => base Γ b
    | sum _ _ a b => exact fun Γ => sum_ok (base Γ .val) (a Γ) (b Γ)
    | prod A _ a b => exact fun Γ => product_ok (a Γ) (b (A :: Γ))
  · rintro ⟨Γ, b, h⟩
    exact ⟨Γ, .base b, ex_failure_iff.mpr h⟩

end SSA.RecordSaturation.Proofs
