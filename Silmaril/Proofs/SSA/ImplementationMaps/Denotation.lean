module

public import Silmaril.SSA.ImplementationMaps.Denotation.Defs

/-! H4 on refined syntax, including loops and stoup substitution. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom Silmaril.SSA.SpawnLaws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {A : S.Ty}
  (F : Syntax I) (keep : F.body I.sched.ch.kind = none)

private theorem red_var (v : Var Γ A) (γ : I.env Γ) :
    (reduct F keep).var v γ = I.var v γ := by
  induction v <;> simp only [Model.var, *]

theorem red_val : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) → (γ : I.env Γ) →
    (reduct F keep).val v γ = I.val v γ
  | _, _, .var x, γ => by simp only [Model.val, red_var]
  | _, _, .pop p v, γ => by simp only [Model.val, red_val v]
  | _, _, .let_ v r, γ => by simp only [Model.val, red_val v, red_val r]
  | _, _, .unit, _ => rfl
  | _, _, .pair v w, γ => by simp only [Model.val, red_val v, red_val w]
  | _, _, .letpair v r, γ => by simp only [Model.val, red_val v, red_val r]
  | _, _, .inl v, γ => by simp only [Model.val, red_val v]
  | _, _, .inr v, γ => by simp only [Model.val, red_val v]
  | _, _, .case v r t, γ => by
      simp only [Model.val, red_val v]
      cases I.val v γ <;> simp only [red_val r, red_val t]
  | _, _, .abort v, γ => (I.val v γ).elim

theorem exits_at (L : LTyR I Γ l) (γ : I.env Γ) (x : I.lab l) :
    (exits F keep L).at γ x = (F.label L).at γ x := by
  induction L with
  | arr => rfl
  | prod _ _ ih ih' => cases x <;> [exact ih _; exact ih' _]
  | top => exact x.elim

theorem call_den {f : S.EOp} (v : Tm S .pure Γ (S.esrc f))
    (r : RTm I (S.etrg f :: Γ) l .reg) (γ : I.env Γ) :
    (call (F.body f) v r).den γ = Tree.bind (F.code ⟨f, I.val v γ⟩) fun a => r.den (γ, a) := by
  cases h : F.body f <;> simp only [call, Syntax.code, h, RTm.den, RTm.den_subst] <;> rfl

private def Expanded : (p : S.CTy) → Sem I l p → Sem I l p → Prop
  | .reg, c, d => expand F.fullCode c = d
  | .lab _, c, d => ∀ x, expand F.fullCode (c x) = d x

private theorem expand_act (f : S.EOp) (a : I.ty (S.esrc f)) :
    expand F.fullCode ((reduct F keep).act f a) = F.code ⟨f, a⟩ :=
  expand_op F.fullCode ⟨.inl f, a⟩

private theorem expand_inhale (A : S.Ty) (P : Assn I (A :: Γ)) (γ : I.env Γ) :
    expand F.fullCode ((reduct F keep).inhale A ((predicate F keep P).fam γ)) =
      I.inhale A ((F.assn P).fam γ) := expand_op F.fullCode ⟨.inr (.inhale A), _⟩

private theorem expand_exhale (A : S.Ty) (P : Assn I (A :: Γ)) (γ : I.env Γ) :
    expand F.fullCode ((reduct F keep).exhale A ((predicate F keep P).fam γ)) =
      I.exhale A ((F.assn P).fam γ) := expand_op F.fullCode ⟨.inr (.exhale A), _⟩

private theorem expand_observe (A : S.Ty) (P : Assn I (A :: Γ)) (γ : I.env Γ) :
    expand F.fullCode ((reduct F keep).observe A ((predicate F keep P).fam γ)) =
      I.observe A ((F.assn P).fam γ) := expand_op F.fullCode ⟨.inr (.observe A), _⟩

private theorem expand_new : expand F.fullCode (reduct F keep).new = I.new :=
  expand_op F.fullCode ⟨.inr .new, PUnit.unit⟩

private theorem den {p : S.CTy} (t : RTm I Γ l p) (ht : Sequential t) (γ : I.env Γ) :
    Expanded F p ((represent F keep t).den γ) ((F.term t).den γ) := by
  induction t with
  | stoup => exact fun x => expand_ret F.fullCode x
  | fst t ih => exact fun x => ih ht γ (.inl x)
  | snd t ih => exact fun x => ih ht γ (.inr x)
  | pair t s i j =>
    rintro (x | x)
    · exact i ht.1 γ x
    · exact j ht.2 γ x
  | top => exact fun x => x.elim
  | lam r i => exact fun x => i ht (γ, x)
  | fix s t i j =>
    intro x
    simp only [represent, Syntax.term, RTm.den, expand_bind, expand_dagger]
    rw [funext (j ht.2 γ), funext (i ht.1 γ)]
  | app t v i =>
    simp only [Expanded, represent, Syntax.term, RTm.den, red_val]
    exact i ht γ _
  | let_ v r i =>
    simp only [Expanded, represent, Syntax.term, RTm.den, red_val]
    exact i ht _
  | op f v r i =>
    simp only [Expanded, represent, Syntax.term, RTm.den, red_val, call_den, expand_bind, expand_act]
    exact congrArg (Tree.bind _) (funext fun b => i ht (γ, b))
  | letpair v r i =>
    simp only [Expanded, represent, Syntax.term, RTm.den, red_val]
    exact i ht _
  | case v r s i j =>
    simp only [Expanded, represent, Syntax.term, RTm.den, red_val]
    cases I.val (F.value v) γ <;> [exact i ht.1 _; exact j ht.2 _]
  | abort v => exact (I.val v γ).elim
  | @slet Γ l m p t u i j =>
    cases p with
    | reg =>
      simp only [Expanded, represent, Syntax.term, RTm.den, expand_bind]
      exact congrArg₂ Tree.bind (j ht.2 γ) (funext (i ht.1 γ))
    | lab k =>
      intro x
      simp only [represent, Syntax.term, RTm.den, expand_bind]
      exact congrArg₂ Tree.bind (j ht.2 γ x) (funext (i ht.1 γ))
  | inhale A P r i =>
    simp only [Expanded, represent, Syntax.term, RTm.den, expand_bind, expand_inhale]
    exact congrArg (Tree.bind _) (funext fun b => i ht (γ, b))
  | exhale A P r i =>
    simp only [Expanded, represent, Syntax.term, RTm.den, expand_bind, expand_exhale]
    exact congrArg (Tree.bind _) (funext fun b => i ht (γ, b))
  | observe A P r i =>
    simp only [Expanded, represent, Syntax.term, RTm.den, expand_bind, expand_observe]
    exact congrArg (Tree.bind _) (funext fun b => i ht (γ, b))
  | new r i =>
    simp only [Expanded, represent, Syntax.term, RTm.den, expand_bind, expand_new]
    exact congrArg (Tree.bind _) (funext fun b => i ht (γ, I.ofName b))
  | par => exact ht.elim

theorem region_den (r : RTm I Γ l .reg) (hr : Sequential r) (γ : I.env Γ) :
    expand F.fullCode ((represent F keep r).den γ) = (F.term r).den γ :=
  den F keep r hr γ

theorem label_den (t : RTm I Γ l (.lab k)) (ht : Sequential t) (γ : I.env Γ) (e : I.lab k) :
    expand F.fullCode ((represent F keep t).den γ e) = (F.term t).den γ e :=
  den F keep t ht γ e

theorem noInhale_subst {p : S.CTy} {Δ : Ctx S} (t : RTm I Γ l p) (σ : Subst Γ Δ) :
    NoInhale (t.subst σ) ↔ NoInhale t := by
  induction t generalizing Δ <;> simp only [NoInhale, RTm.subst, *]

theorem noInhale_term (bodies : ∀ f t, F.body f = some t → NoInhale t)
    {p : S.CTy} (t : RTm I Γ l p) : NoInhale (F.term t) ↔ NoInhale t := by
  induction t <;> simp only [NoInhale, Syntax.term, *]
  case op f v r i =>
    cases hb : F.body f with
    | none => exact i
    | some t => simp only [call, NoInhale, i, noInhale_subst, bodies f t hb, and_true]

theorem region_out (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    (r : RTm I Γ l .reg) (hr : Sequential r) (γ : I.env Γ) {w}
    (safe : ¬ (reduct F keep).M.Faults ((represent F keep r).den γ) w) :
    (reduct F keep).M.out ((represent F keep r).den γ) w = I.M.out ((F.term r).den γ) w := by
  rw [← region_den F keep r hr γ]
  exact reduct_out keep he hi hw ((represent F keep r).supports_den γ) safe

theorem label_out (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    (t : RTm I Γ l (.lab k)) (ht : Sequential t) (γ : I.env Γ) (e : I.lab k) {w}
    (safe : ¬ (reduct F keep).M.Faults ((represent F keep t).den γ e) w) :
    (reduct F keep).M.out ((represent F keep t).den γ e) w = I.M.out ((F.term t).den γ e) w := by
  rw [← label_den F keep t ht γ e]
  exact reduct_out keep he hi hw (((represent F keep t).funSupports_den γ).apply e) safe

end SSA.Ref.ImplementationMaps.Proofs
