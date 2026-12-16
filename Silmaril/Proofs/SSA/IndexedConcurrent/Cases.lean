module

public import Silmaril.SSA.IndexedConcurrent.Exits

/-!
# Eliminating residual sums in Neel Krishnaswami’s tree models
-/

public section

namespace Silmaril.Proofs.SSA.IndexedConcurrent

open _root_.SSA _root_.SSA.Ref _root_.SSA.Indexed

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

variable {Γ : Ctx S} {l : S.LTy} {a b : S.Ty}

private theorem val_left (γ : I.env Γ) (v : Tm S .pure Γ a) :
    I.val (.inl (B := b) v) γ = Sum.inl (I.val v γ) := by simp only [Model.val]

private theorem val_right (γ : I.env Γ) (v : Tm S .pure Γ b) :
    I.val (.inr (A := a) v) γ = Sum.inr (I.val v γ) := by simp only [Model.val]

theorem val_inj (γ : I.env Γ) : ∀ {n} (A : Fin n → S.Ty) (i : Fin n) (v : Tm S .pure Γ (A i)),
    I.val (Iter.inj A i v) γ = dataAt I A i (I.val v γ)
  | 0, _, i, _ => Fin.elim0 i
  | 1, _, i, v => Fin.cases (fun _ => rfl) (fun j => Fin.elim0 j) i v
  | _ + 2, A, i, v => Fin.cases (val_left γ)
      (fun j w => (val_right γ _).trans (congrArg Sum.inr (val_inj γ (fun h => A h.succ) j w))) i v

namespace RControl

open RArity

private def rest {n : Nat} (A : Fin n → S.Ty) (s : ∀ i, RTm I (A i :: Γ) l .reg) :
    RTm I (sum.fold A :: Γ) l .reg :=
  sum.pack (P := fun a => RTm I (a :: Γ) l .reg) (.abort (.var .z)) arms A s

private theorem den_insert (x : RTm I (a :: Γ) l .reg) (γ : I.env Γ) (y : I.ty b) (z : I.ty a) :
    (x.subst (Subst.wk (A := b)).lift).den ((γ, y), z) = x.den (γ, z) := by
  rw [RTm.den_subst, I.substEnv_lift, I.substEnv_wk]

private theorem den_l (γ : I.env Γ) (x : RTm I (a :: Γ) l .reg) (y : RTm I (b :: Γ) l .reg)
    (z : I.ty a) : (arms x y).den (γ, .inl z) = x.den (γ, z) := by
  simp only [arms, RTm.den, Model.val, Model.var]
  exact den_insert x γ (b := .sum a b) (.inl z) z

private theorem den_r (γ : I.env Γ) (x : RTm I (a :: Γ) l .reg) (y : RTm I (b :: Γ) l .reg)
    (z : I.ty b) : (arms x y).den (γ, .inr z) = y.den (γ, z) := by
  simp only [arms, RTm.den, Model.val, Model.var]
  exact den_insert y γ (b := .sum a b) (.inr z) z

private theorem den_rest (γ : I.env Γ) : ∀ {n} (A : Fin n → S.Ty)
    (s : ∀ i, RTm I (A i :: Γ) l .reg) (i : Fin n) (z : I.ty (A i)),
    (rest A s).den (γ, dataAt I A i z) = (s i).den (γ, z)
  | 0, _, _, i, _ => Fin.elim0 i
  | 1, _, _, i, z => Fin.cases (fun _ => rfl) (fun j => Fin.elim0 j) i z
  | _ + 2, A, s, i, z => Fin.cases
      (den_l γ (s 0) (rest (fun h => A h.succ) (fun h => s h.succ)))
      (fun j b => (den_r γ (s 0) (rest (fun h => A h.succ) (fun h => s h.succ))
        (dataAt I (fun h => A h.succ) j b)).trans
          (den_rest γ (fun h => A h.succ) (fun h => s h.succ) j b)) i z

theorem den_cases (γ : I.env Γ) : ∀ {n} (A : Fin n → S.Ty) (v : Tm S .pure Γ (sum.fold A))
    (s : ∀ i, RTm I (A i :: Γ) l .reg) (i : Fin n) (z : I.ty (A i)),
    I.val v γ = dataAt I A i z → (cases A v s).den γ = (s i).den (γ, z)
  | 0, _, _, _, i, _, _ => Fin.elim0 i
  | 1, _, _, s, i, z, h => Fin.cases
      (fun _ h => congrArg (fun a => (s 0).den (γ, a)) h) (fun j => Fin.elim0 j) i z h
  | _ + 2, A, v, s, i, z, h => by
    let tail := rest (fun j => A j.succ) (fun j => s j.succ)
    change (RTm.case v (s 0) tail).den γ = _
    simp only [RTm.den]
    change I.val (A := .sum (A 0) (sum.fold fun j => A j.succ)) v γ = _ at h
    rw [h]
    clear h
    revert z
    exact Fin.cases (fun _ => rfl)
      (fun j => den_rest γ (fun u => A u.succ) (fun u => s u.succ) j) i

end RControl

namespace CControl

open CArity

private def rest {n : Nat} (A : Fin n → S.Ty) (s : ∀ i, CTm T (A i :: Γ) l .reg) :
    CTm T (sum.fold A :: Γ) l .reg :=
  sum.pack (P := fun a => CTm T (a :: Γ) l .reg) (.abort (.var .z)) arms A s

private theorem den_insert (x : CTm T (a :: Γ) l .reg) (γ : I.env Γ) (y : I.ty b) (z : I.ty a) :
    (x.subst (Subst.wk (A := b)).lift).den ((γ, y), z) = x.den (γ, z) := by
  rw [CTm.den_subst, I.substEnv_lift, I.substEnv_wk]

private theorem den_l (γ : I.env Γ) (x : CTm T (a :: Γ) l .reg) (y : CTm T (b :: Γ) l .reg)
    (z : I.ty a) : (arms x y).den (γ, .inl z) = x.den (γ, z) := by
  simp only [arms, CTm.den, Model.val, Model.var]
  exact den_insert x γ (b := .sum a b) (.inl z) z

private theorem den_r (γ : I.env Γ) (x : CTm T (a :: Γ) l .reg) (y : CTm T (b :: Γ) l .reg)
    (z : I.ty b) : (arms x y).den (γ, .inr z) = y.den (γ, z) := by
  simp only [arms, CTm.den, Model.val, Model.var]
  exact den_insert y γ (b := .sum a b) (.inr z) z

private theorem den_rest (γ : I.env Γ) : ∀ {n} (A : Fin n → S.Ty)
    (s : ∀ i, CTm T (A i :: Γ) l .reg) (i : Fin n) (z : I.ty (A i)),
    (rest A s).den (γ, dataAt I A i z) = (s i).den (γ, z)
  | 0, _, _, i, _ => Fin.elim0 i
  | 1, _, _, i, z => Fin.cases (fun _ => rfl) (fun j => Fin.elim0 j) i z
  | _ + 2, A, s, i, z => Fin.cases
      (den_l γ (s 0) (rest (fun h => A h.succ) (fun h => s h.succ)))
      (fun j b => (den_r γ (s 0) (rest (fun h => A h.succ) (fun h => s h.succ))
        (dataAt I (fun h => A h.succ) j b)).trans
          (den_rest γ (fun h => A h.succ) (fun h => s h.succ) j b)) i z

theorem den_cases (γ : I.env Γ) : ∀ {n} (A : Fin n → S.Ty) (v : Tm S .pure Γ (sum.fold A))
    (s : ∀ i, CTm T (A i :: Γ) l .reg) (i : Fin n) (z : I.ty (A i)),
    I.val v γ = dataAt I A i z → (cases A v s).den γ = (s i).den (γ, z)
  | 0, _, _, _, i, _, _ => Fin.elim0 i
  | 1, _, _, s, i, z, h => Fin.cases
      (fun _ h => congrArg (fun a => (s 0).den (γ, a)) h) (fun j => Fin.elim0 j) i z h
  | _ + 2, A, v, s, i, z, h => by
    let tail := rest (fun j => A j.succ) (fun j => s j.succ)
    change (CTm.case v (s 0) tail).den γ = _
    simp only [CTm.den]
    change I.val (A := .sum (A 0) (sum.fold fun j => A j.succ)) v γ = _ at h
    rw [h]
    clear h
    revert z
    exact Fin.cases (fun _ => rfl)
      (fun j => den_rest γ (fun u => A u.succ) (fun u => s u.succ) j) i

end CControl

end Silmaril.Proofs.SSA.IndexedConcurrent
