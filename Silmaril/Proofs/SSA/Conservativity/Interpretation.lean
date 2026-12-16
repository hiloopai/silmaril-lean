module

public import Silmaril.Proofs.SSA.Conservativity.Iteration

/-! A test interpretation on parts with a singleton underlying state.
A ghost binder selects an arbitrary admissible value. Thread nodes are
opaque. Equations at the outer flag will impose no constraints. -/

@[expose] public section
namespace SSA.Conservativity.Counter

open Ref Nom SepAlg Answer
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

abbrev Input (I : Model 𝔸 S W) : S.CTy → Type
  | .lab l => I.lab l
  | .reg => Unit

open Classical in
noncomputable def pick {α : Type} (P : α → Prop) (fallback : Answer α) : Answer α :=
  if h : ∃ x, P x then ret h.choose else fallback

noncomputable def select {A : S.Ty} (P : Assn I (A :: Γ)) (γ : I.env Γ)
    (fallback : Answer (I.ty A)) : Answer (I.ty A) :=
  pick (fun a => emp ∈ P.sat (γ, a)) fallback

variable (o : (f : S.EOp) → I.ty (S.etrg f))

noncomputable def test : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} → CTm T Γ l p →
    I.env Γ → Input I p → Answer (I.lab l)
  | _, _, _, .stoup, _ => ret
  | _, _, _, .fst t, γ => fun e => test t γ (.inl e)
  | _, _, _, .snd t, γ => fun e => test t γ (.inr e)
  | _, _, _, .pair t u, γ => Sum.elim (test t γ) (test u γ)
  | _, _, _, .top, _ => PEmpty.elim
  | _, _, _, .lam r, γ => fun a => test r (γ, a) ()
  | _, _, _, .fix s t, γ => fun a => (iter (test t γ) a).thenDo (test s γ)
  | _, _, _, .app t v, γ => fun _ => test t γ (I.val v γ)
  | _, _, _, .let_ v r, γ => test r (γ, I.val v γ)
  | _, _, _, .op f _ r, γ => fun _ => add true (test r (γ, o f) ())
  | _, _, _, .letpair v r, γ => test r ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v r s, γ =>
    Sum.elim (fun a => test r (γ, a)) (fun b => test s (γ, b)) (I.val v γ)
  | _, _, _, .abort v, γ => (I.val v γ).elim
  | _, _, _, .slet t u, γ => fun a => (test u γ a).thenDo (test t γ)
  | _, _, _, .inhale _ P r, γ => fun _ => (select P γ mark).thenDo fun a => test r (γ, a) ()
  | _, _, _, .exhale _ P r, γ => fun _ => (select P γ fault).thenDo fun a => test r (γ, a) ()
  | _, _, _, .observe _ P r, γ => fun _ => (select P γ fault).thenDo fun a => test r (γ, a) ()
  | _, _, _, .new r, γ => test r (γ, I.ofName (Classical.arbitrary 𝔸))
  | _, _, _, .fork .., _ | _, _, _, .join .., _ | _, _, _, .detach .., _
  | _, _, _, .newlock .., _ | _, _, _, .acquire .., _ | _, _, _, .release .., _
  | _, _, _, .destroy .., _ => fun _ => mark

theorem test_ren {Δ : Ctx S} (t : CTm T Γ l p) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    test o (t.ren ρ) δ = test o t (I.renEnv ρ δ) := by
  induction t generalizing Δ <;>
    simp only [CTm.ren, test, *, Model.val_ren, Model.renEnv_lift, select, Assn.ren, Assn.map]
  all_goals repeat' rw [I.renEnv_lift]

theorem test_subst {Δ : Ctx S} (t : CTm T Γ l p) (σ : Subst Γ Δ) (δ : I.env Δ) :
    test o (t.subst σ) δ = test o t (I.substEnv σ δ) := by
  induction t generalizing Δ <;>
    simp only [CTm.subst, test, *, Model.val_subst, Model.substEnv_lift, select, Assn.substS, Assn.map]
  all_goals repeat' rw [I.substEnv_lift]

theorem test_wk {A : S.Ty} (t : CTm T Γ l p) (γ : I.env Γ) (a : I.ty A) :
    test o t.wk (γ, a) = test o t γ := by rw [CTm.wk, test_ren, Model.renEnv_wk]

theorem test_ssubst (t : CTm T Γ l p) (s : CTm T Γ k (.lab l)) (γ : I.env Γ) :
    test o (t.ssubst s) γ = fun a => (test o t γ a).thenDo (test o s γ) := by
  induction t generalizing k <;>
    simp only [CTm.ssubst, test, *, test_wk, assoc, then_add, ret_then]
  case case v _ _ _ _ => cases I.val v γ <;> rfl
  case abort v => exact (I.val v γ).elim
  all_goals repeat' rw [test_wk]
  all_goals first | rfl | (funext a; cases a <;> rfl)

end SSA.Conservativity.Counter
