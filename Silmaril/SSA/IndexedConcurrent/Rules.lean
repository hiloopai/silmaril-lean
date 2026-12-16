module

public import Silmaril.SSA.IndexedConcurrent.Institution
public import Silmaril.SSA.IndexedConcurrent.Labels
import Silmaril.Proofs.SSA.IndexedConcurrent.Rules

/-!
# Indexed typing rules derived in the source calculi

Derivations are checked by Neel Krishnaswami's `Der` and `CDerOn`
at the expanded judgment. The concurrent admissibility proofs list the
rules used. No assumptions about execution are needed for these proofs.
-/

@[expose] public section

namespace SSA.Indexed

open Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

namespace RJudgment

variable {Γ : Ctx S} {l : S.LTy} {Sg : Specs I} {E : EffAlg I}
  {μ : Mode} {L : LTyR I Γ l} {n : Nat}

theorem der_tuple (f : Form d n) (A : Fin n → S.LTy)
    (x : ∀ i, RControl d I Γ l (.lab (A i))) (K : ∀ i, LTyR I Γ (A i))
    (h : ∀ i, Der Sg E (lab μ L (x i) (K i)).expand) :
    Der Sg E (lab μ L (.tuple f A x) (refinements A K)).expand :=
  Silmaril.Proofs.SSA.IndexedConcurrent.RJudgment.tuple A (fun i => (x i).expand) K h

theorem der_get (f : Form d n) (A : Fin n → S.LTy)
    (x : RControl d I Γ l (.lab (labels.fold A))) (K : ∀ i, LTyR I Γ (A i))
    (h : Der Sg E (lab μ L x (refinements A K)).expand) (i : Fin n) :
    Der Sg E (lab μ L (.get f A i x) (K i)).expand :=
  Silmaril.Proofs.SSA.IndexedConcurrent.RJudgment.get A x.expand K h i

theorem der_quote (d : Dialect) (j : Judg I E) :
    Der Sg E (quote d j).expand ↔ Der Sg E j := by
  rw [expand_quote]

theorem sound {j : RJudgment d I E} (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 𝔸 W) (hw' : NomSepAlg.W2 𝔸 W) (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (ha : ∀ {Δ : Ctx S} {k : S.LTy} (K : LTyR I Δ k) (r s : RTm I Δ k .reg) (P : Assn I Δ),
      Sg.ax K r s P → EqReg K r s P) (h : Der Sg E j.expand) : j.Holds :=
  j.holds_iff.mpr (Der.sound he hi hw hw' hs ha h)

end RJudgment

namespace CJudgment

variable {Γ : Ctx S} {l : S.LTy} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T} {R : CRule → Prop}
  {μ : Mode} {L : LTyR T.parts Γ l} {n : Nat}

theorem der_tuple (ht : R .top) (hp : R .pair) (f : Form d n) (A : Fin n → S.LTy)
    (x : ∀ i, CControl d T Γ l (.lab (A i))) (K : ∀ i, LTyR T.parts Γ (A i))
    (h : ∀ i, CDerOn Sg E Ax R (lab μ L (x i) (K i)).expand) :
    CDerOn Sg E Ax R (lab μ L (.tuple f A x) (refinements A K)).expand :=
  Silmaril.Proofs.SSA.IndexedConcurrent.CJudgment.tuple ht hp A (fun i => (x i).expand) K h

theorem der_get (hf : R .fst) (hs : R .snd) (f : Form d n) (A : Fin n → S.LTy)
    (x : CControl d T Γ l (.lab (labels.fold A))) (K : ∀ i, LTyR T.parts Γ (A i))
    (h : CDerOn Sg E Ax R (lab μ L x (refinements A K)).expand) (i : Fin n) :
    CDerOn Sg E Ax R (lab μ L (.get f A i x) (K i)).expand :=
  Silmaril.Proofs.SSA.IndexedConcurrent.CJudgment.get hf hs A x.expand K h i

theorem der_quote (d : Dialect) (j : CJudg T E) :
    CDerOn Sg E Ax R (quote d j).expand ↔ CDerOn Sg E Ax R j := by
  rw [expand_quote]

theorem soundOn {j : CJudgment d T E} {Es : EffSem I} (eqs : Bool → EqSem T)
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 𝔸 W) (hw' : NomSepAlg.W2 𝔸 W) (hl : ∀ a, I.mach.LocalAct a)
    (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hg : EffGens Es Sg E)
    (laws : R .law → ∀ b, (eqs b).Sat Es E Ax b)
    (keep : R .eqEffectReg ∨ R .eqEffectLab → (eqs false).KeepsEff Es)
    (h : CDerOn Sg E Ax R j.expand) : j.Sem eqs Es :=
  (sem_iff eqs Es j).mpr (CDerOn.sound eqs he hi hw hw' hl hs hg laws keep h)

end CJudgment

end SSA.Indexed
