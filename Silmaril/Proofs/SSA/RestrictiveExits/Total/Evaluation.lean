module

public import Silmaril.Proofs.SSA.RestrictiveExits.Selection

/-! Resolve the read differently just before a stoup binding.
The selector is stable under substitution and commutation with new. -/

@[expose] public section
namespace SSA.TotalTest

open RestrictiveTest (Answer Input Oracle remove select witness pick)
open Ref Nom SepAlg RestrictiveTest.Answer
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

variable (o : Oracle I)

def boundNext : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} → CTm T Γ l p → Bool
  | _, _, _, .slet .. => true
  | _, _, _, .new r => boundNext r
  | _, _, _, _ => false

theorem bound_ren {Δ : Ctx S} (t : CTm T Γ l p) (ρ : Ren Γ Δ) :
    boundNext (t.ren ρ) = boundNext t := by
  induction t generalizing Δ <;> simp only [CTm.ren, boundNext, *]

theorem bound_subst {Δ : Ctx S} (t : CTm T Γ l p) (σ : Subst Γ Δ) :
    boundNext (t.subst σ) = boundNext t := by
  induction t generalizing Δ <;> simp only [CTm.subst, boundNext, *]

theorem bound_stoup (t : CTm T Γ l p) (s : CTm T Γ k (.lab l)) (h : p = .reg) :
    boundNext (t.ssubst s) = boundNext t := by
  induction t generalizing k <;> simp only [CTm.ssubst, boundNext, *]
  cases h

def reply (f : S.EOp) (b : Bool) := if o.enabled f && b then o.alt f else o.main f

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
  | _, _, _, .op f _ r, γ => fun _ => test r (γ, reply o f (boundNext r)) ()
  | _, _, _, .letpair v r, γ => test r ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v r s, γ =>
    Sum.elim (fun a => test r (γ, a)) (fun b => test s (γ, b)) (I.val v γ)
  | _, _, _, .abort v, γ => (I.val v γ).elim
  | _, _, _, .slet t u, γ => fun a => (test u γ a).thenDo (test t γ)
  | _, _, _, .inhale _ P r, γ => fun _ => (select P γ mark).thenDo fun a => test r (γ, a) ()
  | _, _, _, .exhale _ P r, γ => fun _ => (remove P γ).thenDo fun a => test r (γ, a) ()
  | _, _, _, .observe _ P r, γ => fun _ => (witness P γ).thenDo fun a => test r (γ, a) ()
  | _, _, _, .new r, γ => test r (γ, I.ofName (Classical.arbitrary 𝔸))
  | _, _, _, .fork .., _ | _, _, _, .join .., _ | _, _, _, .detach .., _
  | _, _, _, .newlock .., _ | _, _, _, .acquire .., _ | _, _, _, .release .., _
  | _, _, _, .destroy .., _ => fun _ => mark

theorem test_ren {Δ : Ctx S} (t : CTm T Γ l p) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    test o (t.ren ρ) δ = test o t (I.renEnv ρ δ) := by
  induction t generalizing Δ <;>
    simp only [CTm.ren, test, bound_ren, *, Model.val_ren, Model.renEnv_lift, remove, witness, select, Assn.ren, Assn.map]
  all_goals repeat' rw [I.renEnv_lift]

theorem test_subst {Δ : Ctx S} (t : CTm T Γ l p) (σ : Subst Γ Δ) (δ : I.env Δ) :
    test o (t.subst σ) δ = test o t (I.substEnv σ δ) := by
  induction t generalizing Δ <;>
    simp only [CTm.subst, test, bound_subst, *, Model.val_subst, Model.substEnv_lift, remove, witness, select, Assn.substS, Assn.map]
  all_goals repeat' rw [I.substEnv_lift]

theorem test_wk {A : S.Ty} (t : CTm T Γ l p) (γ : I.env Γ) (a : I.ty A) :
    test o t.wk (γ, a) = test o t γ := by rw [CTm.wk, test_ren, Model.renEnv_wk]

theorem test_ssubst (t : CTm T Γ l p) (s : CTm T Γ k (.lab l)) (γ : I.env Γ) :
    test o (t.ssubst s) γ = fun a => (test o t γ a).thenDo (test o s γ) := by
  induction t generalizing k <;>
    simp only [CTm.ssubst, test, *, test_wk, assoc, ret_then]
  case case v _ _ _ _ => cases I.val v γ <;> rfl
  case abort v => exact (I.val v γ).elim
  case op => rw [bound_stoup _ _ rfl]
  all_goals repeat' rw [test_wk]
  all_goals first | rfl | (funext a; cases a <;> rfl)

variable {o} {A B : S.Ty} {P : Assn I (A :: Γ)} {γ : I.env Γ}

open RestrictiveTest (select_some select_one select_none missing)

theorem test_one (u : CTm T (A :: Γ) l p) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    test o (u.subst₁ v) γ = test o u (γ, I.val v γ) := by
  rw [CTm.subst₁, test_subst, I.substEnv_cons, I.substEnv_id]

theorem test_swap (u : CTm T (B :: A :: Γ) l p) (γ : I.env Γ) (a : I.ty A) (b : I.ty B) :
    test o (u.ren Ren.swap) ((γ,b),a) = test o u ((γ,a),b) := by
  rw [test_ren, I.renEnv_swap]

theorem test_swap_env (u : CTm T (B :: A :: Γ) l p) (δ : I.env (A :: B :: Γ)) :
    test o (u.ren Ren.swap) δ = test o u ((δ.1.1,δ.2),δ.1.2) :=
  test_swap u δ.1.1 δ.2 δ.1.2

theorem matched (h : ∃ a, emp ∈ P.sat (γ,a)) (u : CTm T Γ l .reg) :
    test o (.inhale A P (.exhale .unit P.wk u.wk.wk)) γ () = test o u γ () := by
  obtain ⟨a, ha, e⟩ := select_some h mark
  have he : remove (P.wk (A := .unit)) (γ,a) = ret PUnit.unit :=
    by apply select_one <;> first | exact ha | exact fun _ _ => rfl
  simp only [test, e, ret_then, he]
  rw [test_wk, test_wk]

open Classical in
theorem havoc (Q : Assn I Γ) (u : CTm T Γ l .reg) :
    test o (CTm.havoc Q u) γ () = if emp ∈ Q.sat γ then test o u γ ()
      else if (Q.sat γ).Nonempty then mark else fault := by
  unfold CTm.havoc
  split
  next h =>
    have h₁ : remove (Q.wk (A := .unit)) γ = ret PUnit.unit :=
      by apply select_one <;> first | exact h | exact fun _ _ => rfl
    have h₂ : select ((Q.wk (A := .unit)).wk (A := .unit)) (γ,PUnit.unit) mark = ret PUnit.unit :=
      by apply select_one <;> first | exact h | exact fun _ _ => rfl
    simp only [test, h₁, ret_then, h₂]
    rw [test_wk, test_wk]
  next h =>
    have he : ¬ ∃ a, emp ∈ (Q.wk (A := .unit)).sat (γ,a) := fun ⟨_, hv⟩ => h hv
    simp only [test, remove, select_none he]
    have eq : (∃ a, ((Q.wk (A := .unit)).sat (γ,a)).Nonempty) ↔ (Q.sat γ).Nonempty :=
      ⟨fun ⟨_, hp⟩ => hp, fun hp => ⟨(), hp⟩⟩
    unfold missing
    simp only [eq]
    split <;> rfl

end SSA.TotalTest
