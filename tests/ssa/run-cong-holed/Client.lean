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

variable (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
  (hf : ∀ (π : FinPerm A) φ b, b ∈ sem φ → π • b ∈ sem (π • φ))
  {r' : Fill A S F H} (hr : Fill.HasRuns M sem ty sr r) (hr' : Fill.HasRuns M sem ty sr r')
  (hs : sr ⊆ D)
  {Q : Finset A → Set (X × Part A W F)}

include hw hm he hi hf hr hr' hs

/-- A loop of holed bodies, weakened by consequence to an arbitrary stop post.
Only the invariant is assumed to grow. -/
example (hle : Fill.LeR M sem ty sr r r') {Y : Type u} [Nominal A Y] {y : Y}
    {C : Y → Fill A S F H → Tree (thrSigF A F S).R (X ⊕ Y)}
    {J : Finset A → Set (Y × Part A W F)} {sC : Finset A}
    (hJ : Monotone J) (hsC : sC ⊆ D)
    (hC : ∀ s b, Fill.Supports s b → FunSupports (↑(sC ∪ s) : Set A) fun z => C z b)
    (body : ∀ K z q, sC ⊆ K → Supports (↑K : Set A) (Tree.ret z : Tree (thrSigF A F S).R Y) →
      (z, q) ∈ J K → HoledRuns M sem ty (C z) (fun L => sumPost (Q L) (J L)) (fun _ => ∅) K q)
    (hy : Supports (↑D : Set A) (Tree.ret y : Tree (thrSigF A F S).R Y)) (hj : (y, p) ∈ J D) :
    LeR M sem Sp D (Tree.dagger (fun z => C z r) y) (Tree.dagger (fun z => C z r') y) p := by
  have h := HoledRuns.loop (fun _ _ d => hJ d) hsC hC body hy hj
  exact HoledRuns.leR_above_runs hw hm he hi hf hr hr' hle h hs Sp (fun _ => Set.empty_subset _)

/-- Keep both actual return posts alongside the five-clause comparison. -/
example {Φ : Fill A S F H → Tree (thrSigF A F S).R X}
    (heq : Fill.EquivR M sem ty sr r r') (h : HoledRuns M sem ty Φ Q Sp D p) :
    ValidRuns M sem Q Sp D (Φ r) p ∧ ValidRuns M sem Q Sp D (Φ r') p ∧
      EquivR M sem Sp D (Φ r) (Φ r') p :=
  ⟨h.validRuns hw hm he hi hf hr hs, h.validRuns hw hm he hi hf hr' hs,
    h.equivR_runs hw hm he hi hf hr hr' heq hs⟩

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

/-- The calculus application does not assume a typing of the lower region. -/
example (hv : (scRuns T).ValidReg L r' P) (hle : RunEffects.RegLe r r' P)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    {X : Type} [Nominal A X] {Φ : Pool.Fill A I.sig T.Fml (regHoles I Γ l) → T.Tr X}
    {Q : Finset A → Set (X × Part A W T.Fml)} {Sp : Finset A → Set (Part A W T.Fml)}
    {D : Finset A} {p : Part A W T.Fml} (h : Pool.HoledRuns I.Mt T.sem (regTy L P) Φ Q Sp D p) :
    Pool.LeR I.Mt T.sem Sp D (Φ (regFill r)) (Φ (regFill r')) p :=
  hle.holed_runs hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) hv h

end SSA.Designated.Ref

#print axioms SSA.Pool.ValidRuns.dagger_of_body
#print axioms SSA.Pool.HoledRuns.validRuns
#print axioms SSA.Designated.Ref.regFill_hasRuns_iff
#print axioms SSA.Designated.Ref.regFill_leR_iff

#print axioms SSA.Pool.HoledRuns.leR_runs
#print axioms SSA.Pool.HoledRuns.equivR_runs
#print axioms SSA.RunEffects.RegLe.holed_runs
