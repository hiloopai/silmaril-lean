module

public import Silmaril.SSA.IndexedConcurrent.Institution
public import Silmaril.SSA.IndexedConcurrent.Labels
import Silmaril.Proofs.SSA.IndexedConcurrent.Maps

/-!
# Deriving indexed product introduction and elimination
-/

public section

namespace Silmaril.Proofs.SSA.IndexedConcurrent

open _root_.SSA _root_.SSA.Ref _root_.SSA.Indexed
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

namespace RJudgment

variable {Γ : Ctx S} {l : S.LTy} {Sg : Specs I} {E : EffAlg I}
  {μ : Mode} {L : LTyR I Γ l} {n : Nat}

theorem tuple (A : Fin n → S.LTy)
    (x : ∀ i, RTm I Γ l (.lab (A i))) (K : ∀ i, LTyR I Γ (A i))
    (h : ∀ i, Der Sg E (.lab μ L (x i) (K i))) :
    Der Sg E (.lab μ L (RArity.tuple A x) (refinements A K)) :=
  pack_rel (P := fun a => RTm I Γ l (.lab a)) (Q := LTyR I Γ)
    (fun t M => Der Sg E (.lab μ L t M)) Der.top Der.pair A x K h

theorem get : ∀ {n} (A : Fin n → S.LTy)
    (x : RTm I Γ l (.lab (labels.fold A))) (K : ∀ i, LTyR I Γ (A i)),
    Der Sg E (.lab μ L x (refinements A K)) →
      ∀ i, Der Sg E (.lab μ L (RArity.get A i x) (K i))
  | 0, _, _, _, _, i => Fin.elim0 i
  | 1, _, _, _, h, i => Fin.cases h (fun j => Fin.elim0 j) i
  | _ + 2, A, x, K, h, i => Fin.cases (Der.fst h)
      (fun j => get (fun a => A a.succ) x.snd (fun a => K a.succ) (Der.snd h) j) i

end RJudgment

namespace CJudgment

variable {Γ : Ctx S} {l : S.LTy} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T} {R : CRule → Prop}
  {μ : Mode} {L : LTyR T.parts Γ l} {n : Nat}

theorem tuple (ht : R .top) (hp : R .pair) (A : Fin n → S.LTy)
    (x : ∀ i, CTm T Γ l (.lab (A i))) (K : ∀ i, LTyR T.parts Γ (A i))
    (h : ∀ i, CDerOn Sg E Ax R (.lab μ L (x i) (K i))) :
    CDerOn Sg E Ax R (.lab μ L (CArity.tuple A x) (refinements A K)) :=
  pack_rel (P := fun a => CTm T Γ l (.lab a)) (Q := LTyR T.parts Γ)
    (fun t M => CDerOn Sg E Ax R (.lab μ L t M)) (CDerOn.top ht μ) (CDerOn.pair hp μ) A x K h

theorem get (hf : R .fst) (hs : R .snd) : ∀ {n} (A : Fin n → S.LTy)
    (x : CTm T Γ l (.lab (labels.fold A))) (K : ∀ i, LTyR T.parts Γ (A i)),
    CDerOn Sg E Ax R (.lab μ L x (refinements A K)) →
      ∀ i, CDerOn Sg E Ax R (.lab μ L (CArity.get A i x) (K i))
  | 0, _, _, _, _, i => Fin.elim0 i
  | 1, _, _, _, h, i => Fin.cases h (fun j => Fin.elim0 j) i
  | _ + 2, A, x, K, h, i => Fin.cases (CDerOn.fst hf μ h)
      (fun j => get hf hs (fun a => A a.succ) x.snd (fun a => K a.succ) (CDerOn.snd hs μ h) j) i

end CJudgment

end Silmaril.Proofs.SSA.IndexedConcurrent
