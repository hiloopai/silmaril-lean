module

public import Silmaril.SSA.QuotientIteration.Thms
import Silmaril.Proofs.SSA.QuotientIteration.Uniform

/-! # Kleisli and iteration equations for safe pool arrows -/

public section

namespace Silmaril.SSA.QuotientIteration.Arrow

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable (H : Hypotheses M sem) {V : Type u} [Nominal 𝔸 V]

theorem id_seq (f : Arrow M sem X Y) : seq H id f = f :=
  Lift.eq (Lift.seq H Lift.id f.rep_spec) f.rep_spec (fun x => FsTree.ret_bind x f.rep_spec.1)

theorem seq_id (f : Arrow M sem X Y) : seq H f id = f :=
  Lift.eq (Lift.seq H f.rep_spec Lift.id) f.rep_spec (fun x => FsTree.bind_ret (f.rep x))

theorem seq_assoc (f : Arrow M sem X Y) (g : Arrow M sem Y Z) (k : Arrow M sem Z V) :
    seq H (seq H f g) k = seq H f (seq H g k) :=
  Lift.eq (Lift.seq H (Lift.seq H f.rep_spec g.rep_spec) k.rep_spec)
    (Lift.seq H f.rep_spec (Lift.seq H g.rep_spec k.rep_spec))
    (fun x => FsTree.bind_assoc (f.rep x) g.rep_spec.1 k.rep_spec.1)

/-- One unfolding, even for an infinite computation. -/
theorem dagger_fix (f : Arrow M sem X (Y ⊕ X)) :
    dagger H f = seq H f (elim id (dagger H f)) :=
  Lift.eq (Lift.dagger H f.rep_spec) (Lift.seq H f.rep_spec (Lift.elim Lift.id (Lift.dagger H f.rep_spec)))
    (fun x => FsTree.dagger_fix x f.rep_spec.1)

/-- Execute a continuation on the exit branch. -/
theorem dagger_nat (f : Arrow M sem X (Y ⊕ X)) (g : Arrow M sem Y Z) :
    seq H (dagger H f) g =
      dagger H (seq H f (elim (seq H g (pure Sum.inl FsFun.inl)) (pure Sum.inr FsFun.inr))) :=
  Lift.eq (Lift.seq H (Lift.dagger H f.rep_spec) g.rep_spec)
    (Lift.dagger H (Lift.seq H f.rep_spec (Lift.elim (Lift.seq H g.rep_spec (Lift.pure ..)) (Lift.pure ..))))
    (fun x => FsTree.dagger_nat x f.rep_spec.1 g.rep_spec.1)

/-- Flatten two nested loops that use the same state. -/
theorem dagger_codiag (f : Arrow M sem X ((Y ⊕ X) ⊕ X)) :
    dagger H (dagger H f) = dagger H (seq H f (elim id (pure Sum.inr FsFun.inr))) :=
  Lift.eq (Lift.dagger H (Lift.dagger H f.rep_spec))
    (Lift.dagger H (Lift.seq H f.rep_spec (Lift.elim Lift.id (Lift.pure ..))))
    (fun x => FsTree.dagger_codiag x f.rep_spec.1)

variable (f : Arrow M sem X (Y ⊕ X)) (g : Arrow M sem Z (Y ⊕ Z)) (t : Z → X) (ht : FsFun 𝔸 t)

/-- Under a many-to-one state map it suffices for one lift of the
source body to give identical renamed trees on each fiber. The
square with the target body only needs to commute in the quotient. -/
theorem dagger_factors {b : Z → FsTree 𝔸 (thrSigF 𝔸 F S) (Y ⊕ Z)} (hb : Lift g.run b)
    (same : Function.FactorsThrough (fun z => FsTree.bind (b z)
      (Sum.elim (fun y => FsTree.ret (Sum.inl y)) fun i => FsTree.ret (Sum.inr (t i)))) t)
    (sq : ∀ z, f.run (t z) = (seq H g (rename t ht)).run z) (z : Z) :
    (dagger H f).run (t z) = (dagger H g).run z :=
  QuotientIteration.Proofs.dagger_factors H f g t ht hb same sq z

/-- Uniformity for any finitely supported injection, including state
embeddings and isomorphisms. No square of representatives is assumed. -/
theorem dagger_injective (inj : Function.Injective t)
    (sq : ∀ z, f.run (t z) = (seq H g (rename t ht)).run z) (z : Z) :
    (dagger H f).run (t z) = (dagger H g).run z :=
  dagger_factors H f g t ht g.rep_spec (inj.factorsThrough _) sq z

/-- Arbitrary supported state maps are allowed if the square of safe lifts
commutes already in G4. Output equality uses the open-pool quotient. -/
theorem dagger_of_resumption_square
    {f : Arrow M sem X (Y ⊕ X)} {g : Arrow M sem Z (Y ⊕ Z)}
    {a b} (ha : Lift f.run a) (hb : Lift g.run b)
    (t : Z → X) (ht : FsFun 𝔸 t)
    (sq : ∀ z, (M.toRes F H.equivariant H.noInvent H.w1).app (a (t z)) =
      (M.toRes F H.equivariant H.noInvent H.w1).app
        (FsTree.bind (b z)
          (Sum.elim (fun y => FsTree.ret (Sum.inl y)) fun i => FsTree.ret (Sum.inr (t i)))))
    (z : Z) : (Arrow.dagger H f).run (t z) = (Arrow.dagger H g).run z :=
  QuotientIteration.Proofs.dagger_of_resumption_square H ha hb t ht sq z

theorem dagger_pure_right (t : X → X) (ht : FsFun 𝔸 t) (x : X) :
    (Arrow.dagger (Y := Y) H (Arrow.pure (fun z => Sum.inr (t z)) (FsFun.inr.comp ht))).run x =
      toPool M sem (Tree.fs 𝔸 ⊥) :=
  QuotientIteration.Proofs.dagger_pure_right H t ht x

theorem dagger_pure_left (t : X → Y) (ht : FsFun 𝔸 t) (x : X) :
    (Arrow.dagger H (Arrow.pure (fun z => Sum.inl (t z)) (FsFun.inl.comp ht))).run x =
      toPool M sem (FsTree.ret (t x)) :=
  QuotientIteration.Proofs.dagger_pure_left H t ht x

end Silmaril.SSA.QuotientIteration.Arrow
