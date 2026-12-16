module

public import Silmaril.SSA.IndexedConcurrent.Exits
import Silmaril.Proofs.SSA.IndexedConcurrent.Labels

/-!
# Pointwise laws for label tuples, their projections and annotations
-/

@[expose] public section

namespace SSA.Indexed

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

variable {Γ : Ctx S} {l : S.LTy} {n : Nat}

theorem labelAt_cover (A : Fin n → S.LTy) (x : I.lab (labels.fold A)) :
    ∃ i a, labelAt I A i a = x :=
  Silmaril.Proofs.SSA.IndexedConcurrent.labelAt_cover A x

theorem dataAt_cover (A : Fin n → S.Ty) (x : I.ty (sum.fold A)) :
    ∃ i a, dataAt I A i a = x :=
  Silmaril.Proofs.SSA.IndexedConcurrent.dataAt_cover A x

theorem refinements_at (A : Fin n → S.LTy) (K : ∀ i, LTyR I Γ (A i)) (i : Fin n) (e : I.lab (A i))
    (γ : I.env Γ) : (refinements A K).at γ (labelAt I A i e) = (K i).at γ e :=
  Silmaril.Proofs.SSA.IndexedConcurrent.refinements_at γ A K i e

theorem refinements_fx (A : Fin n → S.LTy) (K : ∀ i, LTyR I Γ (A i)) (i : Fin n) (e : I.lab (A i)) :
     (refinements A K).fx (labelAt I A i e) = (K i).fx e :=
  Silmaril.Proofs.SSA.IndexedConcurrent.refinements_fx A K i e

namespace RControl

variable (f : Form d n) (A : Fin n → S.LTy)

theorem den_tuple (x : ∀ i, RControl d I Γ l (.lab (A i))) (i : Fin n) (γ : I.env Γ) (e : I.lab (A i)) :
    (tuple f A x).den γ (labelAt I A i e) = (x i).den γ e :=
  Silmaril.Proofs.SSA.IndexedConcurrent.RControl.den_tuple γ A (fun i => (x i).expand) i e

theorem den_get (x : RControl d I Γ l (.lab (labels.fold A))) (i : Fin n) (γ : I.env Γ) (e : I.lab (A i)) :
    (get f A i x).den γ e = x.den γ (labelAt I A i e) :=
  Silmaril.Proofs.SSA.IndexedConcurrent.RControl.den_get γ A x.expand i e

theorem get_tuple (x : ∀ i, RControl d I Γ l (.lab (A i))) (i : Fin n) :
    (get f A i (tuple f A x)).den = (x i).den := by
  funext γ e
  rw [den_get, den_tuple]

theorem tuple_get (x : RControl d I Γ l (.lab (labels.fold A))) :
    (tuple f A (fun i => get f A i x)).den = x.den := by
  funext γ e
  obtain ⟨i, a, rfl⟩ := labelAt_cover A e
  rw [den_tuple, den_get]

end RControl

namespace CControl

variable (f : Form d n) (A : Fin n → S.LTy)

theorem den_tuple (x : ∀ i, CControl d T Γ l (.lab (A i))) (i : Fin n) (γ : I.env Γ) (e : I.lab (A i)) :
    (tuple f A x).den γ (labelAt I A i e) = (x i).den γ e :=
  Silmaril.Proofs.SSA.IndexedConcurrent.CControl.den_tuple γ A (fun i => (x i).expand) i e

theorem den_get (x : CControl d T Γ l (.lab (labels.fold A))) (i : Fin n) (γ : I.env Γ) (e : I.lab (A i)) :
    (get f A i x).den γ e = x.den γ (labelAt I A i e) :=
  Silmaril.Proofs.SSA.IndexedConcurrent.CControl.den_get γ A x.expand i e

theorem get_tuple (x : ∀ i, CControl d T Γ l (.lab (A i))) (i : Fin n) :
    (get f A i (tuple f A x)).den = (x i).den := by
  funext γ e
  rw [den_get, den_tuple]

theorem tuple_get (x : CControl d T Γ l (.lab (labels.fold A))) :
    (tuple f A (fun i => get f A i x)).den = x.den := by
  funext γ e
  obtain ⟨i, a, rfl⟩ := labelAt_cover A e
  rw [den_tuple, den_get]

end CControl

end SSA.Indexed
