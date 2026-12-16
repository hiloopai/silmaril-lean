module

public import Silmaril.SSA.MixedSafety.Typed.Defs
public import Silmaril.SSA.MixedSafety.Family.Thms
public import Silmaril.SSA.MixedSafety.Reply.Thms

import Silmaril.Proofs.SSA.MixedSafety.Typed

public section
namespace Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.Ref
open scoped ProdAlg

variable {𝔸 W M : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 M]
  {S : Sig} {I : ModelD16 𝔸 S W} (T : ThrModelD16 I)

/-- The concrete representatives of an outcome with no private name. -/
theorem singleton_step {A : ActSig.{0}} [∀ k, Nominal 𝔸 (A.Ret k)] {N : Machine 𝔸 A M}
    {a : A.Act} {x y : A.Ret a.kind} {m n : M} {B : Finset 𝔸}
    (hs : N.step a m = some {Res.mk ∅ (x, m)}) :
    N.ActStep a m B y n ↔ B = ∅ ∧ y = x ∧ n = m :=
  Proofs.SSA.MixedSafety.singleton_step hs

/-- The calculus denotation uses one ghost action, with exactly this continuation. -/
theorem observe_node {A : S.Ty} {l : S.LTy} (P : Fam 𝔸 (I.ty A) W) (d : I.ty A → T.Tr (I.lab l)) :
    (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.observe A P)).bind d =
      SSA.Tree.node (⟨.inl (.inr (.observe A)), P⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) d :=
  Proofs.SSA.MixedSafety.observe_node T P d

variable {N : Machine 𝔸 (I.sig.withView 𝔸) M} {sem : RSem 𝔸 M T.Fml}
  {E : XFam 𝔸 I.sig M T.Fml} {erase see : M → W} {cur : RA.View 𝔸 → M → Prop}

/-- Direct typed observation proof. The machine may see less than the
logic if it still sees every admissible witness. No SC simulation,
assumption on other actions, or restriction on the continuation is used. -/
theorem observeWhen {ok : ∀ A, Fam 𝔸 (I.ty A) W → Prop}
    (hJoin : ∀ m g z, Join m g z → Join (erase m) (erase g) (erase z))
    (hClauses : ∀ A, E (.inr (.observe A)) = none)
    (hRead : ∀ A P, ok A P → ∀ m b, Reads P (erase m) b → Reads P (see m) b)
    (hStep : ∀ A (P : Fam 𝔸 (I.ty A) W) V m,
      N.step ⟨.inr (.observe A), (P, V)⟩ m =
        (read P (see m)).map fun b => {Res.mk ∅ ((b, V), m)}) :
    ObserveWhen (partRel T N sem E erase cur) ok :=
  Proofs.SSA.MixedSafety.observeWhen T hJoin hClauses hRead hStep

end Silmaril.SSA.MixedSafety
