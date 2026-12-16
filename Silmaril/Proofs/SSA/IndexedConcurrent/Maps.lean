module

public import Silmaril.SSA.IndexedConcurrent.Binding
public import Silmaril.SSA.Krishnaswami.Conc.MetaTerm.Thms
import Silmaril.Proofs.SSA.IndexedConcurrent.Residual

/-!
# Compatibility of the unpadded folds with both sorts of substitution
-/

public section

namespace Silmaril.Proofs.SSA.IndexedConcurrent

open _root_.SSA _root_.SSA.Ref _root_.SSA.Indexed

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

variable {Γ Δ : Ctx S} {l k : S.LTy} {n : Nat}

section

variable {α : Type} {c : Connective α} {P Q : α → Type} (R : ∀ {a}, P a → Q a → Prop)

/-- Simultaneous induction for two folds with pointwise related children. -/
theorem pack_rel {z : P c.empty} {w : Q c.empty}
    {f : ∀ {a b}, P a → P b → P (c.join a b)}
    {g : ∀ {a b}, Q a → Q b → Q (c.join a b)}
    (h : R z w)
    (step : ∀ {a b} {x : P a} {y : P b} {u : Q a} {v : Q b}, R x u → R y v → R (f x y) (g u v)) :
    ∀ {m} (A : Fin m → α) (x : ∀ i, P (A i)) (y : ∀ i, Q (A i)),
      (∀ i, R (x i) (y i)) → R (c.pack z f A x) (c.pack w g A y)
  | 0, _, _, _, _ => h
  | 1, _, _, _, hx => hx 0
  | _ + 2, A, x, y, hx => step (hx 0) (pack_rel h step (fun i => A i.succ)
      (fun i => x i.succ) (fun i => y i.succ) (fun i => hx i.succ))

theorem pick_rel {f : ∀ {a b}, P (c.join a b) → P a} {g : ∀ {a b}, P (c.join a b) → P b}
    {u : ∀ {a b}, Q (c.join a b) → Q a} {v : ∀ {a b}, Q (c.join a b) → Q b}
    (hf : ∀ {a b} {x : P (c.join a b)} {y : Q (c.join a b)}, R x y → R (f x) (u y))
    (hg : ∀ {a b} {x : P (c.join a b)} {y : Q (c.join a b)}, R x y → R (g x) (v y)) :
    ∀ {m} (A : Fin m → α) (i : Fin m) (x : P (c.fold A)) (y : Q (c.fold A)),
      R x y → R (c.pick f g A i x) (c.pick u v A i y)
  | 0, _, i, _, _, _ => Fin.elim0 i
  | 1, _, i, _, _, h => Fin.cases h (fun j => Fin.elim0 j) i
  | _ + 2, A, i, x, y, h => Fin.cases (hf h)
      (fun j => pick_rel hf hg (fun k => A k.succ) j (g x) (v y) (hg h)) i

end

namespace RControl

open RArity

theorem tuple_subst (σ : Subst Γ Δ) (A : Fin n → S.LTy)
    (x : ∀ i, RTm I Γ l (.lab (A i))) :
    (tuple A x).subst σ = tuple A (fun i => (x i).subst σ) :=
  pack_rel (P := fun a => RTm I Γ l (.lab a)) (Q := fun a => RTm I Δ l (.lab a))
    (fun x y => x.subst σ = y) rfl (congrArg₂ RTm.pair) A x _ (fun _ => rfl)

theorem get_subst (σ : Subst Γ Δ) (A : Fin n → S.LTy) (i : Fin n)
    (x : RTm I Γ l (.lab (labels.fold A))) :
    (get A i x).subst σ = get A i (x.subst σ) :=
  pick_rel (P := fun a => RTm I Γ l (.lab a)) (Q := fun a => RTm I Δ l (.lab a))
    (fun x y => x.subst σ = y) (congrArg RTm.fst) (congrArg RTm.snd) A i x _ rfl

theorem cases_subst (σ : Subst Γ Δ) :
    ∀ {n} (A : Fin n → S.Ty) (v : Tm S .pure Γ (sum.fold A)) (s : ∀ i, RTm I (A i :: Γ) l .reg),
      (cases A v s).subst σ = cases A (v.subst σ) (fun i => (s i).subst σ.lift)
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | _ + 2, A, v, s =>
    congrArg (RTm.case (v.subst σ) ((s 0).subst σ.lift))
      (pack_rel (c := sum) (P := fun a => RTm I (a :: Γ) l .reg)
        (Q := fun a => RTm I (a :: Δ) l .reg) (fun x y => x.subst σ.lift = y)
        (z := .abort (.var .z)) (w := .abort (.var .z)) (by simp [RTm.subst, Tm.subst, Subst.lift])
        (fun h h' => (arms_subst _ _ σ).trans (congrArg₂ arms h h'))
        (fun i => A i.succ) (fun i => s i.succ) _ (fun _ => rfl))

theorem tuple_ssubst (θ : RTm I Γ k (.lab l)) (A : Fin n → S.LTy)
    (x : ∀ i, RTm I Γ l (.lab (A i))) :
    (tuple A x).ssubst θ = tuple A (fun i => (x i).ssubst θ) :=
  pack_rel (P := fun a => RTm I Γ l (.lab a)) (Q := fun a => RTm I Γ k (.lab a))
    (fun x y => x.ssubst θ = y) rfl (congrArg₂ RTm.pair) A x _ (fun _ => rfl)

theorem get_ssubst (θ : RTm I Γ k (.lab l)) (A : Fin n → S.LTy) (i : Fin n)
    (x : RTm I Γ l (.lab (labels.fold A))) :
    (get A i x).ssubst θ = get A i (x.ssubst θ) :=
  pick_rel (P := fun a => RTm I Γ l (.lab a)) (Q := fun a => RTm I Γ k (.lab a))
    (fun x y => x.ssubst θ = y) (congrArg RTm.fst) (congrArg RTm.snd) A i x _ rfl

theorem cases_ssubst (θ : RTm I Γ k (.lab l)) :
    ∀ {n} (A : Fin n → S.Ty) (v : Tm S .pure Γ (sum.fold A)) (s : ∀ i, RTm I (A i :: Γ) l .reg),
      (cases A v s).ssubst θ = cases A v (fun i => (s i).ssubst θ.wk)
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | _ + 2, A, v, s =>
    congrArg (RTm.case v ((s 0).ssubst θ.wk))
      (pack_rel (c := sum) (P := fun a => RTm I (a :: Γ) l .reg)
        (Q := fun a => RTm I (a :: Γ) k .reg) (fun x y => x.ssubst θ.wk = y)
        (z := .abort (.var .z)) (w := .abort (.var .z)) rfl
        (fun h h' => (arms_ssubst _ _ θ).trans (congrArg₂ arms h h'))
        (fun i => A i.succ) (fun i => s i.succ) _ (fun _ => rfl))

end RControl

namespace CControl

open CArity

theorem tuple_subst (σ : Subst Γ Δ) (A : Fin n → S.LTy)
    (x : ∀ i, CTm T Γ l (.lab (A i))) :
    (tuple A x).subst σ = tuple A (fun i => (x i).subst σ) :=
  pack_rel (P := fun a => CTm T Γ l (.lab a)) (Q := fun a => CTm T Δ l (.lab a))
    (fun x y => x.subst σ = y) rfl (congrArg₂ CTm.pair) A x _ (fun _ => rfl)

theorem get_subst (σ : Subst Γ Δ) (A : Fin n → S.LTy) (i : Fin n)
    (x : CTm T Γ l (.lab (labels.fold A))) :
    (get A i x).subst σ = get A i (x.subst σ) :=
  pick_rel (P := fun a => CTm T Γ l (.lab a)) (Q := fun a => CTm T Δ l (.lab a))
    (fun x y => x.subst σ = y) (congrArg CTm.fst) (congrArg CTm.snd) A i x _ rfl

theorem cases_subst (σ : Subst Γ Δ) :
    ∀ {n} (A : Fin n → S.Ty) (v : Tm S .pure Γ (sum.fold A)) (s : ∀ i, CTm T (A i :: Γ) l .reg),
      (cases A v s).subst σ = cases A (v.subst σ) (fun i => (s i).subst σ.lift)
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | _ + 2, A, v, s =>
    congrArg (CTm.case (v.subst σ) ((s 0).subst σ.lift))
      (pack_rel (c := sum) (P := fun a => CTm T (a :: Γ) l .reg)
        (Q := fun a => CTm T (a :: Δ) l .reg) (fun x y => x.subst σ.lift = y)
        (z := .abort (.var .z)) (w := .abort (.var .z)) (by simp [CTm.subst, Tm.subst, Subst.lift])
        (fun h h' => (arms_subst _ _ σ).trans (congrArg₂ arms h h'))
        (fun i => A i.succ) (fun i => s i.succ) _ (fun _ => rfl))

theorem tuple_ssubst (θ : CTm T Γ k (.lab l)) (A : Fin n → S.LTy)
    (x : ∀ i, CTm T Γ l (.lab (A i))) :
    (tuple A x).ssubst θ = tuple A (fun i => (x i).ssubst θ) :=
  pack_rel (P := fun a => CTm T Γ l (.lab a)) (Q := fun a => CTm T Γ k (.lab a))
    (fun x y => x.ssubst θ = y) rfl (congrArg₂ CTm.pair) A x _ (fun _ => rfl)

theorem get_ssubst (θ : CTm T Γ k (.lab l)) (A : Fin n → S.LTy) (i : Fin n)
    (x : CTm T Γ l (.lab (labels.fold A))) :
    (get A i x).ssubst θ = get A i (x.ssubst θ) :=
  pick_rel (P := fun a => CTm T Γ l (.lab a)) (Q := fun a => CTm T Γ k (.lab a))
    (fun x y => x.ssubst θ = y) (congrArg CTm.fst) (congrArg CTm.snd) A i x _ rfl

theorem cases_ssubst (θ : CTm T Γ k (.lab l)) :
    ∀ {n} (A : Fin n → S.Ty) (v : Tm S .pure Γ (sum.fold A)) (s : ∀ i, CTm T (A i :: Γ) l .reg),
      (cases A v s).ssubst θ = cases A v (fun i => (s i).ssubst θ.wk)
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | _ + 2, A, v, s =>
    congrArg (CTm.case v ((s 0).ssubst θ.wk))
      (pack_rel (c := sum) (P := fun a => CTm T (a :: Γ) l .reg)
        (Q := fun a => CTm T (a :: Γ) k .reg) (fun x y => x.ssubst θ.wk = y)
        (z := .abort (.var .z)) (w := .abort (.var .z)) rfl
        (fun h h' => (arms_ssubst _ _ θ).trans (congrArg₂ arms h h'))
        (fun i => A i.succ) (fun i => s i.succ) _ (fun _ => rfl))

end CControl

end Silmaril.Proofs.SSA.IndexedConcurrent
