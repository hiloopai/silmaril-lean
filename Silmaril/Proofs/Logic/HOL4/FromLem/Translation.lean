module

public import Silmaril.Logic.HOL4.FromLem.Defs

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem

open Silmaril.Logic Silmaril.Logic.Lem Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem

variable {O : TypeOps} {S : Signature O} {B : Library O} {F : Core.Fragment}
variable {H : Families O} {n d : Nat}

private def head {k : Nat} : Fam O n k → Option QName
  | .op q .. => some q
  | .arg f _ => head f
  | .var _ | .bool | .ind | .arr .. => none

private theorem head_saturate {k : Nat} (f : Fam O n k) (args : Fin k → Ty O n) :
    head (saturate k f args) = head f := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih _ _

theorem named_inj (sep : B.Separated) {x y : Nominal}
    {as : Fin x.1.arity → Core.Ty n} {bs : Fin y.1.arity → Core.Ty n}
    (h : ty B (.named x.1 x.2 as) = ty B (.named y.1 y.2 bs)) : x = y := by
  have h' := congrArg head h
  simp only [ty, head_saturate, head, Option.some.injEq] at h'
  exact sep.inj h'

private theorem carrier (H : Families O) (A : Ty O 0) : (pointed H A).carrier = Value H A := by
  let _ := H.toHOL
  cases A with
  | var i => exact i.elim0
  | arr a b =>
      simp only [pointed, Fam.lower]
      erw [HOL.DenoteFam]
      exact congrArg₂ (fun (X Y : Type) => X → Y) (carrier H a) (carrier H b)
  | bool | ind | op | arg => rfl

theorem interpret_ground (H : Families O) (σ : Fin n → Ty O 0) {k : Nat} (A : Fam O n k) :
    @HOL.DenoteFam _ H.toHOL _ (A.subst σ).lower = interpret H (params H σ) A := by
  let _ := H.toHOL
  induction A with
  | bool | ind | var => rfl
  | op =>
      simp only [Fam.subst, Fam.lower]
      erw [HOL.DenoteFam]
      rfl
  | arr a b ha hb =>
      simp only [Fam.subst, Fam.lower]
      erw [HOL.DenoteFam]
      exact congrArg₂ Core.arrCarrier ha hb
  | arg f a hf ha =>
      simp only [Fam.subst, Fam.lower]
      erw [HOL.DenoteFam]
      have eq := congr hf ha
      exact eq

private theorem interpret_saturate (δ : Core.TyEnv n) {k : Nat} (f : Fam O n k)
    (xs : Fin k → Ty O n) (g : (Fin k → HOL.Pointed) → HOL.Pointed)
    (h : interpret H δ f = Core.ToHOL.curry k g) :
    interpret H δ (saturate k f xs) = g (fun i => interpret H δ (xs i)) := by
  induction k with
  | zero =>
      rw [show (fun i => interpret H δ (xs i)) = Fin.elim0 from funext fun i => i.elim0]
      exact h
  | succ k ih =>
      let g' := fun ys => g (Fin.cases (interpret H δ (xs 0)) ys)
      have hf : interpret H δ (.arg f (xs 0)) = Core.ToHOL.curry k g' :=
        congrFun h (interpret H δ (xs 0))
      rw [saturate, ih _ _ g' hf]
      apply congrArg g
      funext i
      cases i using Fin.cases <;> rfl

variable {types : Core.TypeModel}

theorem interpret_ty (std : Standard B H) (δ : Core.TyEnv n) (a : Core.Ty n) :
    interpret H δ (ty B a) = a.denote δ := by
  induction a with
  | bool | param => rfl
  | nat => exact std.num
  | arr a b ha hb => exact congrArg₂ Core.arrCarrier ha hb
  | list a ha => exact congr std.list ha
  | prod a b ha hb => exact congr (congr std.prod ha) hb
  | named c sizes args ih =>
      let x : Nominal := ⟨c, sizes⟩
      let f : Fam O n _ := .op _ _ (B.arity x) (B.external x)
      refine (interpret_saturate (H := H) δ f (fun i => ty B (args i)) _ (std.named x)).trans ?_
      exact congrArg (Core.TypeModel.interpret c sizes) (funext ih)

theorem pointed_ty (std : Standard B H) (σ : Fin n → Ty O 0) (a : Core.Ty n) :
    pointed H ((ty B a).subst σ) = a.denote (params H σ) :=
  (interpret_ground H σ _).trans (interpret_ty std _ a)

theorem value_ty (std : Standard B H) (σ : Fin n → Ty O 0) (a : Core.Ty n) :
    Value H ((ty B a).subst σ) = Core.Val (params H σ) a :=
  (carrier _ _).symm.trans (congrArg HOL.Pointed.carrier (pointed_ty std σ a))

variable {L : Link B F S} {M : Core.Model F} {N : Model S}
variable {Γ : Core.Ctx n d} {Δ : List (Ty O n)}

private theorem specialized_cast {A C : Ty O n} (e : A = C) (t : Term S Δ A)
    (σ : Fin n → Ty O 0) (η : Env N.families (Δ.map (Fam.subst σ))) :
    HEq (((e ▸ t).subst σ).denote N η) ((t.subst σ).denote N η) := by
  cases e
  rfl

private theorem denote_cast {Δ : List (Ty O 0)} {A C : Ty O 0} (e : A = C)
    (t : Term S Δ A) (η : Env N.families Δ) :
    HEq ((e ▸ t).denote N η) (t.denote N η) := by
  cases e
  rfl

private theorem eval_global (std : Standard B N.families) (globals : Agrees L M N)
    (σ : Fin n → Ty O 0) (v : Slots B Γ Δ) (η : Env N.families (Δ.map (Fam.subst σ)))
    (r : Core.Ref F n) :
    HEq (((translate L (.global r) v).subst σ).denote N η) (r.eval M (params N.families σ)) := by
  let c := reference L r
  let τ := fun i => (ty B (r.args i)).subst σ
  have eq : params N.families τ = fun i => (r.args i).denote (params N.families σ) :=
    funext fun i => pointed_ty std σ (r.args i)
  apply (specialized_cast (reference_type L r) (.const c (L.declared _ _)) σ η).trans
  apply (denote_cast (c.subst_type σ) (.const (c.subst σ) (L.declared _ _)) η).trans
  apply (globals r.scheme r.sym τ).trans
  rw [eq]
  exact (cast_heq _ _).symm

private theorem apply_heq {A B C D : Type} (ha : A = C) (hb : B = D)
    {f : A → B} {g : C → D} {x : A} {y : C} (hf : HEq f g) (hx : HEq x y) :
    HEq (f x) (g y) := by
  cases ha
  cases hb
  exact heq_of_eq (congr (eq_of_heq hf) (eq_of_heq hx))

private theorem lambda_heq {A B C D : Type} (ha : A = C) (hb : B = D)
    {f : A → B} {g : C → D} (h : ∀ x y, HEq x y → HEq (f x) (g y)) : HEq f g := by
  cases ha
  cases hb
  exact heq_of_eq (funext fun x => eq_of_heq (h x x (.refl _)))

theorem eval_translate {a : Core.Ty n} (std : Standard B N.families) (globals : Agrees L M N)
    (σ : Fin n → Ty O 0) (t : Core.Term F Γ a) (v : Slots B Γ Δ)
    (ρ : Core.Env (params N.families σ) Γ) (η : Env N.families (Δ.map (Fam.subst σ)))
    (vars : ∀ i, HEq ((Term.var ((v i).subst σ)).denote N η) (ρ i)) :
    HEq (((translate L t v).subst σ).denote N η) (t.eval M (params N.families σ) ρ) := by
  induction t generalizing Δ with
  | bool => rfl
  | var i => exact vars i
  | global r => exact eval_global std globals σ v η r
  | @app d Γ a b f x hf hx =>
      exact apply_heq (value_ty std σ a) (value_ty std σ b) (hf v ρ η vars) (hx v ρ η vars)
  | @lam d Γ a b body ih =>
      apply lambda_heq (value_ty std σ a) (value_ty std σ b)
      intro x y hxy
      apply ih (v.push a) (ρ.push y) (@HOL.extendBoundEnv _ N.families.toHOL _ _ _ x η)
      intro i
      cases i using Fin.cases with
      | zero => exact hxy
      | succ j => exact vars j

theorem realize (std : Standard B H) (inj : Function.Injective L.name) (M : Core.Model F) :
    ∃ N : Model S, N.families = H ∧ Agrees L M N := by
  classical
  let decl (x : Σ s, F.Const s) := scheme B x.1 (L.covers _ x.2)
  let interpret (x : Σ s, F.Const s) : (decl x).Meaning H :=
    fun σ => cast (value_ty std σ x.1.body).symm (M _ x.2 (params H σ))
  have existsValue (q : QName) (s : Scheme O) (hs : S.lookup q = some s) :
      ∃ v : s.Meaning H, ∀ x, L.name x = q → HEq v (interpret x) := by
    by_cases named : ∃ x, L.name x = q
    · obtain ⟨x, rfl⟩ := named
      have eq : decl x = s := Option.some.inj ((L.declared _ x.2).symm.trans hs)
      subst s
      exact ⟨interpret x, fun y hy => by cases inj hy; rfl⟩
    · exact ⟨fun σ => @HOL.defaultValue _ H.toHOL (s.type.subst σ).lower,
        fun x hx => False.elim (named ⟨x, hx⟩)⟩
  let N : Model S := ⟨H, fun q s h => Classical.choose (existsValue q s h)⟩
  refine ⟨N, rfl, ?_⟩
  intro s c σ
  have h : N.value (L.key s c) _ (L.declared s c) = interpret ⟨s, c⟩ :=
    eq_of_heq (Classical.choose_spec (existsValue _ _ (L.declared s c)) ⟨s, c⟩ rfl)
  rw [h]
  exact cast_heq _ _

end Silmaril.Proofs.Logic.HOL4.FromLem
