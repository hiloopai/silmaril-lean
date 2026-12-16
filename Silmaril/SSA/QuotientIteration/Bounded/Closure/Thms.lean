module

public import Silmaril.SSA.QuotientIteration.Bounded.Defs
import Silmaril.Proofs.SSA.QuotientIteration.Bounded.Closure

/-! # Closure of supported pool programs with bounded return names -/

public section

namespace Silmaril.SSA.QuotientIteration.Bounded

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {s d : Finset 𝔸} {m : FsTree 𝔸 (thrSigF 𝔸 F S) X}
    {a : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y}
    {b : Y → FsTree 𝔸 (thrSigF 𝔸 F S) Z}

theorem Returns.safe (h : Returns M sem s m) : Safe M sem m :=
  ⟨s, (h s emp Finset.Subset.rfl).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)⟩

theorem Bound.adm (h : Bound M sem s a) : FsTree.Adm a := ⟨s, h.1⟩

theorem Bound.mono (h : Bound M sem s a) (hs : s ⊆ d) : Bound M sem d a :=
  ⟨h.1.mono (Finset.coe_subset.mpr hs), fun _ _ hd => h.2 _ _ (hs.trans hd)⟩

theorem Bound.returns (h : Bound M sem s a) (x : X) : Returns M sem (s ∪ supp x) (a x) :=
  h.2 _ x Finset.subset_union_left ((supp_supports x).mono (by simp))

theorem Bound.comp (h : Bound M sem s a) {t : Z → X} (ht : FunSupports (↑s : Set 𝔸) t) :
    Bound M sem s (fun z => a (t z)) :=
  ⟨fun π k z => (h.1 π k (t z)).trans (congrArg (fun x => (a x).val) (ht π k z)),
    fun d _ hd hz => h.2 d _ hd (ht.apply_of hd hz)⟩

theorem Returns.mono (h : Returns M sem s m) (hs : s ⊆ d) : Returns M sem d m :=
  Proofs.returns_mono h hs

theorem Bound.const (h : Returns M sem s m) : Bound M sem s (fun _ : Y => m) :=
  Proofs.bound_const h

theorem Bound.ret (s : Finset 𝔸) : Bound (X := X) M sem s FsTree.ret :=
  Proofs.bound_ret s

theorem Bound.elim {c : Z → FsTree 𝔸 (thrSigF 𝔸 F S) Y}
    (ha : Bound M sem s a) (hc : Bound M sem s c) : Bound M sem s (Sum.elim a c) :=
  Proofs.bound_elim ha hc

theorem Returns.bind (h : Returns M sem s m) (ha : Bound M sem s a) :
    Returns M sem s (FsTree.bind m a) :=
  Proofs.returns_bind h ha

theorem Bound.param {c : X → Y → FsTree 𝔸 (thrSigF 𝔸 F S) Z}
    (hc : Bound M sem s (fun p : X × Y => c p.1 p.2)) (hs : s ⊆ d) {x : X}
    (hx : Supports (↑d : Set 𝔸) x) : Bound M sem d (c x) :=
  Proofs.bound_param hc hs hx

theorem Bound.bind (ha : Bound M sem s a) {c : X → Y → FsTree 𝔸 (thrSigF 𝔸 F S) Z}
    (hc : Bound M sem s (fun p : X × Y => c p.1 p.2)) :
    ∃ u, Bound M sem u (fun x => FsTree.bind (a x) (c x)) :=
  Proofs.bound_bind ha hc

theorem Bound.dagger {c : X → FsTree 𝔸 (thrSigF 𝔸 F S) (Y ⊕ X)}
    (hc : Bound M sem s c) : Bound M sem s (FsTree.dagger c) :=
  Proofs.bound_dagger hc

/-- Arbitrary supported maps satisfy uniformity if just the source body
has a bounded lift. The target may return fresh names. -/
theorem dagger_of_bound (H : Hypotheses M sem) {f : Arrow M sem X (Y ⊕ X)} {g : Arrow M sem Z (Y ⊕ Z)}
    {c : Z → FsTree 𝔸 (thrSigF 𝔸 F S) (Y ⊕ Z)} (hc : Lift g.run c) (bd : Bound M sem s c)
    {t : Z → X} (ht : FsFun 𝔸 t) (sq : ∀ z, f.run (t z) = (Arrow.seq H g (Arrow.rename t ht)).run z)
    (z : Z) : (Arrow.dagger H f).run (t z) = (Arrow.dagger H g).run z :=
  Proofs.dagger_of_bound H hc bd ht sq z

/-- Every safe lift with discrete results admits a bound. -/
theorem lift_discrete (H : Hypotheses M sem) (discrete : ∀ (π : FinPerm 𝔸) (y : Y), π • y = y)
    {f : X → PoolClass M sem Y} (ha : Lift f a) : ∃ s, Bound M sem s a :=
  Proofs.lift_discrete H discrete ha

end Silmaril.SSA.QuotientIteration.Bounded
