module

public import Silmaril.SSA.Refinement.UniformSwap.RankOpen.Thms
public import Silmaril.SSA.Refinement.RunUniformity.Comparison.Thms

/-!
# Refining SC run equality by well-founded observer tests

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.SC

open _root_.SSA.Designated.Ref
open Nom Pool Pool.UniformSwap SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (T : ThrModel I.toInterpretation N)
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a)

/-- Require both comparisons at the same judgement, part and known set. -/
def EqSem.inter (F G : EqSem T) : EqSem T where
  Rel Q Sp D a b p := F.Rel Q Sp D a b p ∧ G.Rel Q Sp D a b p
  safe c := F.safe c.1
  refl a b c d := ⟨F.refl a b c d, G.refl a b c d⟩
  symm c := ⟨F.symm c.1, G.symm c.2⟩
  trans a b := ⟨F.trans a.1 b.1, G.trans a.2 b.2⟩
  bind m n k f g sub hp c d :=
    ⟨F.bind m n k f g sub hp c.1 (fun u x p v h l => (d u x p v h l).1),
     G.bind m n k f g sub hp c.2 (fun u x p v h l => (d u x p v h l).2)⟩
  dagger n m c b sq _ _ _ base sx hp mem :=
    ⟨F.dagger n m c b (fun u x p v h l => (sq u x p v h l).1) base sx hp mem,
     G.dagger n m c b (fun u x p v h l => (sq u x p v h l).2) base sx hp mem⟩
  fork m n hp a b f g :=
    ⟨F.fork m n hp a b (fun i e x y h j => (f i e x y h j).1) (fun i e x y z h j l => (g i e x y z h j l).1),
     G.fork m n hp a b (fun i e x y h j => (f i e x y h j).2) (fun i e x y z h j l => (g i e x y z h j l).2)⟩
  frame m hp c j := ⟨F.frame m hp c.1 j, G.frame m hp c.2 j⟩
  forget post x y part cmp := ⟨F.forget post x y part cmp.1, G.forget post x y part cmp.2⟩

/-- Keep all five run observations and require both mark comparisons. -/
def EqSem.ranked : EqSem T :=
  EqSem.inter T (EqSem.poolR T he hi hw hl) (EqSem.marks T he hi hw hl)

end SSA.Designated.SC
