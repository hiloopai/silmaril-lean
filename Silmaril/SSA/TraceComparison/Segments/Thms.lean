module

public import Silmaril.SSA.TraceComparison.Strength.Thms
public import Silmaril.SSA.Krishnaswami.Seg.NamesMono.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Wait.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Res.Thms
import Silmaril.Proofs.SSA.TraceComparison.Support
import Silmaril.Proofs.SSA.TraceComparison.Factor

/-! Admissibility and unique factorization for **Neel Krishnaswami**'s
*ssa-v2*, (G1–G4). These are new proofs about the pinned segments
and resumptions. See NOTICES/KrishnaswamiSSA. -/

public section

universe v w

universe a u p l

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type p} [Nominal 𝔸 P] {L : Type l} [Nominal 𝔸 L]
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- For a family of genuine segments, invariance outside a common
support entails the two uniform bounds on observed names. The
individual segments already rule out guessing arbitrary names. -/
theorem NSeg.nsupp_iff {δ : DeadAt 𝔸 P L} (s : Finset 𝔸) (f : X → NSeg δ Y) :
    NSupp s (fun x p => (f x).1 p) ↔ ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ x p,
      (f (π • x)).1 (π • p) = Obs.img (π • ·) (π • ·) ((f x).1 p) :=
  TraceProofs.nsupp_iff s f

/-- Admissibility at a named environment is precisely finite support
of the *joint* family in the input and starting position. -/
theorem segN_adm_iff (E : NEnv 𝔸 P L) (f : X → (segN 𝔸 E).T Y) :
    (segN 𝔸 E).Adm f ↔ ∃ s : Finset 𝔸, ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ x p,
      (f (π • x)).1.1 (π • p) = Obs.img (π • ·) (π • ·) ((f x).1.1 p) :=
  exists_congr fun s => NSeg.nsupp_iff s (fun x => (f x).1)

omit [Infinite 𝔸] [Nominal 𝔸 P] [Nominal 𝔸 L] in
/-- The plain monad imposes no admissibility restriction. -/
theorem segPlain_adm {U : Type u} [Nominal 𝔸 U] (st : P → L) (mv : P → Bool → P → Prop)
    (b : U) (f : X → (segPlain 𝔸 st mv b).T Y) : (segPlain 𝔸 st mv b).Adm f :=
  trivial

omit [Infinite 𝔸] [Nominal 𝔸 P] [Nominal 𝔸 L] in
/-- In the plain model even the state map need not have finite support.
The operations do not depend on the actions on the result types. -/
theorem segPlain_unif {U Z : Type u} [Nominal 𝔸 U] [Nominal 𝔸 Z]
    (st : P → L) (mv : P → Bool → P → Prop) (b : U)
    (f : X → (segPlain 𝔸 st mv b).T (Y ⊕ X)) (g : Z → (segPlain 𝔸 st mv b).T (Y ⊕ Z))
    (t : Z → X)
    (h : ∀ z, f (t z) = (segPlain 𝔸 st mv b).bind (g z)
      (Sum.elim (fun y => (segPlain 𝔸 st mv b).ret (Sum.inl y))
        fun z' => (segPlain 𝔸 st mv b).ret (Sum.inr (t z')))) (z : Z) :
    (segPlain 𝔸 st mv b).dagger f (t z) = (segPlain 𝔸 st mv b).dagger g z := by
  exact @ElgotMonad.dagger_unif _ _ (segPlain 𝔸 st mv b) X Y Z (Nominal.discrete 𝔸 X) _
    (Nominal.discrete 𝔸 Z) f g t trivial trivial ⟨∅, fun _ _ _ => rfl⟩ h z

end SSA.Seg

namespace SSA

open Nom

/-- The universal property holds as equality of morphisms, including
uniqueness across all nominal result types. -/
theorem ElgotMonad.Hom.factor_iff {𝔸 : Type a} [DecidableEq 𝔸]
    {M : ElgotMonad.{a, u, v} 𝔸} {N : ElgotMonad.{a, u, w} 𝔸}
    (C : M.Congr) (F : Hom M N) :
    (∃! G : Hom (M.quot C) N, G.comp (mk' M C) = F) ↔
      ∀ {X : Type u} [Nominal 𝔸 X] (m m' : M.T X), C.r m m' → F.app m = F.app m' :=
  TraceProofs.factor_iff C F

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml]

/-- Exactly the morphisms respecting first-segment bisimulation
factor uniquely through the quotient map. The factor is `resLift`. -/
theorem Machine.factors_toRes_iff (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {N : ElgotMonad.{u, u, w} 𝔸}
    (F : ElgotMonad.Hom (fsTree 𝔸 (thrSigF 𝔸 Fml S)) N) :
    (∃! G : ElgotMonad.Hom (M.res Fml hE hI hW) N, G.comp (M.toRes Fml hE hI hW) = F) ↔
      ∀ {X : Type u} [Nominal 𝔸 X] (m m' : FsTree 𝔸 (thrSigF 𝔸 Fml S) X),
        M.Bisim m.1 m'.1 → F.app m = F.app m' :=
  ElgotMonad.Hom.factor_iff (M.resCongr Fml hE hI hW) F

end SSA
