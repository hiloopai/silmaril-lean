module

public import Silmaril.SSA.IndexedConcurrent.Exits

/-!
# Computing at a tagged exit
-/

public section

namespace Silmaril.Proofs.SSA.IndexedConcurrent

open _root_.SSA _root_.SSA.Ref _root_.SSA.Indexed

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

variable {Γ : Ctx S} {l : S.LTy}

theorem labelAt_cover : ∀ {n} (A : Fin n → S.LTy) (x : I.lab (labels.fold A)),
    ∃ i a, labelAt I A i a = x
  | 0, _, x => x.elim
  | 1, _, x => ⟨0, x, rfl⟩
  | _ + 2, _, .inl a => ⟨0, a, rfl⟩
  | _ + 2, A, .inr x => by
    obtain ⟨i, a, h⟩ := labelAt_cover (fun j => A j.succ) x
    exact ⟨i.succ, a, congrArg Sum.inr h⟩

theorem dataAt_cover : ∀ {n} (A : Fin n → S.Ty) (x : I.ty (sum.fold A)),
    ∃ i a, dataAt I A i a = x
  | 0, _, x => x.elim
  | 1, _, x => ⟨0, x, rfl⟩
  | _ + 2, _, .inl a => ⟨0, a, rfl⟩
  | _ + 2, A, .inr x => by
    obtain ⟨i, a, h⟩ := dataAt_cover (fun j => A j.succ) x
    exact ⟨i.succ, a, congrArg Sum.inr h⟩

theorem refinements_at (γ : I.env Γ) : ∀ {n} (A : Fin n → S.LTy) (K : ∀ i, LTyR I Γ (A i)) (i : Fin n) (e : I.lab (A i)),
    (refinements A K).at γ (labelAt I A i e) = (K i).at γ e
  | 0, _, _, i, _ => Fin.elim0 i
  | 1, _, _, i, e => Fin.cases (fun _ => rfl) (fun j => Fin.elim0 j) i e
  | _ + 2, A, K, i, e => Fin.cases (fun _ => rfl)
      (fun j => refinements_at γ (fun h => A h.succ) (fun h => K h.succ) j) i e

theorem refinements_fx : ∀ {n} (A : Fin n → S.LTy) (K : ∀ i, LTyR I Γ (A i)) (i : Fin n) (e : I.lab (A i)),
    (refinements A K).fx (labelAt I A i e) = (K i).fx e
  | 0, _, _, i, _ => Fin.elim0 i
  | 1, _, _, i, e => Fin.cases (fun _ => rfl) (fun j => Fin.elim0 j) i e
  | _ + 2, A, K, i, e => Fin.cases (fun _ => rfl)
      (fun j => refinements_fx (fun h => A h.succ) (fun h => K h.succ) j) i e

namespace RControl

open RArity

theorem den_tuple (γ : I.env Γ) : ∀ {n} (A : Fin n → S.LTy)
    (x : ∀ i, RTm I Γ l (.lab (A i))) (i : Fin n) (e : I.lab (A i)),
    (tuple A x).den γ (labelAt I A i e) = (x i).den γ e
  | 0, _, _, i, _ => Fin.elim0 i
  | 1, _, _, i, e => Fin.cases (fun _ => rfl) (fun j => Fin.elim0 j) i e
  | _ + 2, A, x, i, e => Fin.cases (fun _ => rfl)
      (fun j => den_tuple γ (fun h => A h.succ) (fun h => x h.succ) j) i e

theorem den_get (γ : I.env Γ) : ∀ {n} (A : Fin n → S.LTy)
    (x : RTm I Γ l (.lab (labels.fold A))) (i : Fin n) (e : I.lab (A i)),
    (get A i x).den γ e = x.den γ (labelAt I A i e)
  | 0, _, _, i, _ => Fin.elim0 i
  | 1, _, _, i, e => Fin.cases (fun _ => rfl) (fun j => Fin.elim0 j) i e
  | _ + 2, A, x, i, e => Fin.cases (fun _ => rfl)
      (fun j => den_get γ (fun h => A h.succ) x.snd j) i e

end RControl

namespace CControl

open CArity

theorem den_tuple (γ : I.env Γ) : ∀ {n} (A : Fin n → S.LTy)
    (x : ∀ i, CTm T Γ l (.lab (A i))) (i : Fin n) (e : I.lab (A i)),
    (tuple A x).den γ (labelAt I A i e) = (x i).den γ e
  | 0, _, _, i, _ => Fin.elim0 i
  | 1, _, _, i, e => Fin.cases (fun _ => rfl) (fun j => Fin.elim0 j) i e
  | _ + 2, A, x, i, e => Fin.cases (fun _ => rfl)
      (fun j => den_tuple γ (fun h => A h.succ) (fun h => x h.succ) j) i e

theorem den_get (γ : I.env Γ) : ∀ {n} (A : Fin n → S.LTy)
    (x : CTm T Γ l (.lab (labels.fold A))) (i : Fin n) (e : I.lab (A i)),
    (get A i x).den γ e = x.den γ (labelAt I A i e)
  | 0, _, _, i, _ => Fin.elim0 i
  | 1, _, _, i, e => Fin.cases (fun _ => rfl) (fun j => Fin.elim0 j) i e
  | _ + 2, A, x, i, e => Fin.cases (fun _ => rfl)
      (fun j => den_get γ (fun h => A h.succ) x.snd j) i e

end CControl

end Silmaril.Proofs.SSA.IndexedConcurrent
