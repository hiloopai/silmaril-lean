module

import Silmaril.SSA.RunCong.Holed.Thms

/-! Public clients for stage 2, row 6 of Neel Krishnaswami's SSA refinement. -/

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A} {p : Part A W F}

/-- A shrinking post that forbids knowing a particular name permits no observable return. -/
example (hw : NomSepAlg.W1 A W) (a : A) {c : Tree (thrSigF A F S).R X}
    (h : ValidRuns M sem (fun K => {_y | a ∉ K}) Sp D c p) :
    ValidRuns M sem (fun _ => ∅) Sp D c p := by
  refine (h.stablePost hw).conseq ?_ (fun _ => subset_rfl)
  intro K y hy
  exact (hy (insert a K) (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)).elim

variable {H : ActSig.{u}} [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)]
  {ty : HoleTy A W F H} {sr : Finset A} {r : Fill A S F H}

/-- A real call with a frame. Neither the return nor the ambient stop post has to grow. -/
example (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
    (hf : ∀ (π : FinPerm A) φ b, b ∈ sem φ → π • b ∈ sem (π • φ))
    {k : H.Kind} {x : H.Arg k} {q f : Part A W F}
    (hr : Fill.HasRuns M sem ty sr r) (hs : sr ⊆ D)
    (hj : Join q f p) (hq : q ∈ ty.pre k x) (hx : supp x ⊆ D) (hn : supp q ⊆ D) :
    ValidRuns M sem (Machine.framePostD (ty.post k x) f) Sp D (r k x) p :=
  HoledRuns.validRuns hw hm he hi hf hr (.hole hj hq hx hn (fun _ => subset_rfl)) hs

end SSA

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
  {P : CAssn T Γ}

example (hv : (scRuns T).ValidReg L r P) (h : RunEffects.RegLe r r' P) :
    Pool.Fill.HasRuns I.Mt T.sem (regTy L P) ∅ (regFill r) ∧
    Pool.Fill.LeR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  ⟨hv.has_runs, h.leR_runs⟩

end SSA.Designated.Ref

#print axioms SSA.Pool.ValidRuns.dagger_of_body
#print axioms SSA.Pool.HoledRuns.validRuns
#print axioms SSA.Designated.Ref.regFill_hasRuns_iff
#print axioms SSA.Designated.Ref.regFill_leR_iff
