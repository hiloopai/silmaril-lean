module

public import Silmaril.Proofs.SSA.RestrictiveExits.Iteration

/-! A test of equations at restricted exits. A stoup binding can witness
divergence independently of any outer continuation. The bit is set when
an alternate action result exposes such a binding. It is not a machine event. -/

@[expose] public section
namespace SSA.RestrictiveTest

open Ref Nom SepAlg Answer
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

abbrev Input (I : Model 𝔸 S W) : S.CTy → Type
  | .lab l => I.lab l
  | .reg => Unit

open Classical in
/-- Resolve the unconstrained binary choice to the left. This also validates
the determinism rule when added to the pinned judgement. -/
noncomputable def chooseValue {α : Type} {P : α → Prop} (h : ∃ x, P x) : {x // P x} :=
  if e : α = (PUnit ⊕ PUnit) ∧ ∀ a, P a then
    ⟨cast e.1.symm (.inl ()), e.2 _⟩
  else ⟨h.choose, h.choose_spec⟩

open Classical in
noncomputable def pick {α : Type} (P : α → Prop) (fallback : Answer α) : Answer α :=
  if h : ∃ x, P x then ret (chooseValue h).val else fallback

noncomputable def select {A : S.Ty} (P : Assn I (A :: Γ)) (γ : I.env Γ)
    (fallback : Answer (I.ty A)) : Answer (I.ty A) :=
  pick (fun a => emp ∈ P.sat (γ, a)) fallback

structure Oracle (I : Model 𝔸 S W) where
  main : (f : S.EOp) → I.ty (S.etrg f)
  alt : (f : S.EOp) → I.ty (S.etrg f)
  enabled : S.EOp → Bool

variable (o : Oracle I)

noncomputable def witness {A : S.Ty} (P : Assn I (A :: Γ)) (γ : I.env Γ) : Answer (I.ty A) :=
  pick (fun a => (P.sat (γ, a)).Nonempty) fault

open Classical in
noncomputable def missing {X W : Type} (D : X → Set W) : Answer X :=
  if ∃ a, (D a).Nonempty then mark else fault

open Classical in
noncomputable def loops {X : Type} (a : Answer X) := decide (a = loop)

noncomputable def remove {A : S.Ty} (P : Assn I (A :: Γ)) (γ : I.env Γ) : Answer (I.ty A) :=
  select P γ (missing (fun a => P.sat (γ, a)))

open Classical in
mutual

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
  | _, _, _, .op f _ r, γ => fun _ => add
      (o.enabled f && stuck r (γ, o.alt f) ()) (test r (γ, o.main f) ())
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

noncomputable def stuck : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} → CTm T Γ l p →
    I.env Γ → Input I p → Bool
  | _, _, _, .slet _ u, γ => fun a => loops (test u γ a)
  | _, _, _, .new r, γ => stuck r (γ, I.ofName (Classical.arbitrary 𝔸))
  | _, _, _, _, _ => fun _ => false

end

theorem both_ren {Δ : Ctx S} (t : CTm T Γ l p) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    test o (t.ren ρ) δ = test o t (I.renEnv ρ δ) ∧
    stuck o (t.ren ρ) δ = stuck o t (I.renEnv ρ δ) := by
  induction t generalizing Δ <;>
    constructor <;> simp only [CTm.ren, test, stuck, *, Model.val_ren, Model.renEnv_lift, remove, witness, select, Assn.ren, Assn.map]
  all_goals repeat' rw [I.renEnv_lift]

theorem test_ren {Δ : Ctx S} (t : CTm T Γ l p) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    test o (t.ren ρ) δ = test o t (I.renEnv ρ δ) := (both_ren o t _ _).1

theorem both_subst {Δ : Ctx S} (t : CTm T Γ l p) (σ : Subst Γ Δ) (δ : I.env Δ) :
    test o (t.subst σ) δ = test o t (I.substEnv σ δ) ∧
    stuck o (t.subst σ) δ = stuck o t (I.substEnv σ δ) := by
  induction t generalizing Δ <;>
    constructor <;> simp only [CTm.subst, test, stuck, *, Model.val_subst, Model.substEnv_lift, remove, witness, select, Assn.substS, Assn.map]
  all_goals repeat' rw [I.substEnv_lift]

theorem test_subst {Δ : Ctx S} (t : CTm T Γ l p) (σ : Subst Γ Δ) (δ : I.env Δ) :
    test o (t.subst σ) δ = test o t (I.substEnv σ δ) := (both_subst o t _ _).1

theorem test_wk {A : S.Ty} (t : CTm T Γ l p) (γ : I.env Γ) (a : I.ty A) :
    test o t.wk (γ, a) = test o t γ := by rw [CTm.wk, test_ren, Model.renEnv_wk]

theorem both_ssubst (t : CTm T Γ l p) (s : CTm T Γ k (.lab l)) (γ : I.env Γ) :
    (test o (t.ssubst s) γ = fun a => (test o t γ a).thenDo (test o s γ)) ∧
    (p = .reg → stuck o (t.ssubst s) γ = stuck o t γ) := by
  induction t generalizing k <;>
    constructor <;> simp only [CTm.ssubst, test, stuck, *, test_wk, assoc, then_add, ret_then]
  case case.left v _ _ _ _ => cases I.val v γ <;> rfl
  case abort.left v => exact (I.val v γ).elim
  all_goals repeat' rw [test_wk]
  all_goals first | rfl | (intro h; trivial) | (funext a; cases a <;> rfl)

theorem test_ssubst (t : CTm T Γ l p) (s : CTm T Γ k (.lab l)) (γ : I.env Γ) :
    test o (t.ssubst s) γ = fun a => (test o t γ a).thenDo (test o s γ) :=
  (both_ssubst o t s γ).1

theorem stuck_loop (t : CTm T Γ l p) (γ : I.env Γ) (a) (h : stuck o t γ a = true) :
    test o t γ a = .loop := by
  induction t <;> simp only [stuck, loops, Bool.false_eq_true, decide_eq_true_eq] at h
  case slet => simp only [test, h, thenDo]
  case new r ih => exact ih _ _ h

end SSA.RestrictiveTest
