module

public import Silmaril.SSA.QuotientIteration.Defs
import Silmaril.Proofs.SSA.QuotientIteration.Safety
import Silmaril.Proofs.SSA.QuotientIteration.Congruence

/-! # Safe sequencing and iteration on Neel Krishnaswami's open-pool semantics -/

@[expose] public section

namespace Silmaril.SSA.QuotientIteration

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable (H : Hypotheses M sem)

include H in
theorem safe_at {m : FsTree 𝔸 (thrSigF 𝔸 F S) X} (hs : Safe M sem m)
    {D : Finset 𝔸} (known : Supports (↑D : Set 𝔸) m.val) (p : Part 𝔸 W F) :
    Pool.SafeRet M sem D m.val p :=
  Proofs.safe_at H hs known p

theorem safe_ret (x : X) : Safe M sem (FsTree.ret x) :=
  Proofs.safe_ret x

include H in
theorem safe_bind {m : FsTree 𝔸 (thrSigF 𝔸 F S) X}
    {f : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y}
    (hm : Safe M sem m) (hf : FsTree.Adm f) (hs : ∀ x, Safe M sem (f x)) :
    Safe M sem (FsTree.bind m f) :=
  Proofs.safe_bind H hm hf hs

include H in
theorem safe_dagger {f : X → FsTree 𝔸 (thrSigF 𝔸 F S) (Y ⊕ X)}
    (hf : FsTree.Adm f) (hs : ∀ x, Safe M sem (f x)) (x : X) :
    Safe M sem (FsTree.dagger f x) :=
  Proofs.safe_dagger H hf hs x

variable {m n : FsTree 𝔸 (thrSigF 𝔸 F S) X}

include H in
theorem equiv_at (hm : Safe M sem m) (hn : Safe M sem n) (he : toPool M sem m = toPool M sem n)
    {D : Finset 𝔸} (km : Supports (↑D : Set 𝔸) m.val) (kn : Supports (↑D : Set 𝔸) n.val)
    (p : Part 𝔸 W F) : Pool.Equiv M sem D m.val n.val p :=
  Proofs.equiv_at H hm hn he km kn p

include H in
theorem eq_of_bisim (hm : Safe M sem m) (hn : Safe M sem n) (hb : M.Bisim m.val n.val) :
    toPool M sem m = toPool M sem n :=
  Proofs.eq_of_bisim H hm hn hb

/-- On safe representatives, equality in Krishnaswami's G4 resumption
monad implies equality in the open-pool quotient. -/
theorem eq_of_toRes_eq (hm : Safe M sem m) (hn : Safe M sem n)
    (he : (M.toRes F H.equivariant H.noInvent H.w1).app m =
      (M.toRes F H.equivariant H.noInvent H.w1).app n) :
    toPool M sem m = toPool M sem n :=
  eq_of_bisim H hm hn (Machine.toRes_eq_iff.mp he)

include H in
theorem bind_congr {f g : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y} {k : X → PoolClass M sem Y}
    (hm : Safe M sem m) (hn : Safe M sem n) (he : toPool M sem m = toPool M sem n)
    (hf : Lift k f) (hg : Lift k g) :
    toPool M sem (FsTree.bind m f) = toPool M sem (FsTree.bind n g) :=
  Proofs.bind_congr H hm hn he hf hg

include H in
theorem dagger_congr {f g : X → FsTree 𝔸 (thrSigF 𝔸 F S) (Y ⊕ X)}
    {k : X → PoolClass M sem (Y ⊕ X)} (hf : Lift k f) (hg : Lift k g) (x : X) :
    toPool M sem (FsTree.dagger f x) = toPool M sem (FsTree.dagger g x) :=
  Proofs.dagger_congr H hf hg x

/-- The class has a representative safe at the empty part. Other representatives
of the same class need not be safe. -/
def Eligible (a : PoolClass M sem X) : Prop :=
  ∃ m, Safe M sem m ∧ toPool M sem m = a

/-- Sequence a pool class with an admissible continuation. -/
noncomputable def bind (a : PoolClass M sem X) (ha : Eligible a) (k : Arrow M sem X Y) :
    PoolClass M sem Y :=
  toPool M sem (FsTree.bind ha.choose k.rep)

include H in
theorem bind_eq {a : PoolClass M sem X} (ha : Eligible a) {k : Arrow M sem X Y}
    (hm : Safe M sem m) (he : toPool M sem m = a) {g} (hg : Lift k.run g) :
    bind a ha k = toPool M sem (FsTree.bind m g) :=
  bind_congr H ha.choose_spec.1 hm (ha.choose_spec.2.trans he.symm) k.rep_spec hg

namespace Arrow

theorem eligible (f : Arrow M sem X Y) (x : X) : Eligible (f.run x) :=
  ⟨f.rep x, f.rep_spec.2 x⟩

@[ext] theorem ext {f g : Arrow M sem X Y} (h : ∀ x, f.run x = g.run x) : f = g := by
  cases f; cases g
  cases funext h
  rfl

/-- The embedded pure maps use the source notion of finite support. -/
def pure (t : X → Y) (ht : FsFun 𝔸 t) : Arrow M sem X Y :=
  ofTree (fun x => FsTree.ret (t x)) (FsTree.adm_comp FsTree.adm_ret ht) (fun x => safe_ret (t x))

def id : Arrow M sem X X := pure (fun x => x) FsFun.id

noncomputable def elim (f : Arrow M sem X Z) (g : Arrow M sem Y Z) : Arrow M sem (X ⊕ Y) Z :=
  ofTree (Sum.elim f.rep g.rep) (FsTree.adm_elim f.rep_spec.1 g.rep_spec.1)
    (fun x => match x with | .inl a => (f.rep_spec.2 a).1 | .inr b => (g.rep_spec.2 b).1)

/-- Reindex the continuation branch while leaving the exit value unchanged. -/
noncomputable def rename (t : Z → X) (ht : FsFun 𝔸 t) : Arrow M sem (Y ⊕ Z) (Y ⊕ X) :=
  elim (pure Sum.inl FsFun.inl) (pure (fun z => Sum.inr (t z)) (FsFun.inr.comp ht))

noncomputable def seq (f : Arrow M sem X Y) (g : Arrow M sem Y Z) : Arrow M sem X Z :=
  ofTree (fun x => FsTree.bind (f.rep x) g.rep)
    (FsTree.adm_bind' f.rep_spec.1 g.rep_spec.1)
    (fun x => safe_bind H (f.rep_spec.2 x).1 g.rep_spec.1 (fun y => (g.rep_spec.2 y).1))

/-- Iterate until a left exit. A right result supplies the next state. -/
noncomputable def dagger (f : Arrow M sem X (Y ⊕ X)) : Arrow M sem X Y :=
  ofTree (FsTree.dagger f.rep) (FsTree.adm_dagger f.rep_spec.1)
    (safe_dagger H f.rep_spec.1 (fun x => (f.rep_spec.2 x).1))

theorem seq_run (f : Arrow M sem X Y) (g : Arrow M sem Y Z) (x : X) :
    (seq H f g).run x = bind (f.run x) (f.eligible x) g :=
  (bind_eq H (f.eligible x) (f.rep_spec.2 x).1 (f.rep_spec.2 x).2 g.rep_spec).symm

end Arrow

namespace Lift

theorem ofTree {f : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y} (hf : FsTree.Adm f)
    (hs : ∀ x, Safe M sem (f x)) : Lift (Arrow.ofTree f hf hs).run f :=
  ⟨hf, fun x => ⟨hs x, rfl⟩⟩

theorem pure (t : X → Y) (ht : FsFun 𝔸 t) :
    Lift (Arrow.pure (M := M) (sem := sem) t ht).run (fun x => FsTree.ret (t x)) :=
  ofTree _ _

theorem id : Lift (Arrow.id (M := M) (sem := sem) (X := X)).run FsTree.ret :=
  pure (fun x => x) FsFun.id

theorem elim {f : Arrow M sem X Z} {g : Arrow M sem Y Z} {a b}
    (ha : Lift f.run a) (hb : Lift g.run b) : Lift (f.elim g).run (Sum.elim a b) :=
  ⟨FsTree.adm_elim ha.1 hb.1, fun x => match x with
    | .inl y => ⟨(ha.2 y).1, (ha.2 y).2.trans (f.rep_spec.2 y).2.symm⟩
    | .inr z => ⟨(hb.2 z).1, (hb.2 z).2.trans (g.rep_spec.2 z).2.symm⟩⟩

theorem seq {f : Arrow M sem X Y} {g : Arrow M sem Y Z} {a b}
    (ha : Lift f.run a) (hb : Lift g.run b) :
    Lift (Arrow.seq H f g).run (fun x => FsTree.bind (a x) b) :=
  ⟨FsTree.adm_bind' ha.1 hb.1, fun x => ⟨safe_bind H (ha.2 x).1 hb.1 (fun y => (hb.2 y).1),
    bind_congr H (ha.2 x).1 (f.rep_spec.2 x).1 ((ha.2 x).2.trans (f.rep_spec.2 x).2.symm) hb g.rep_spec⟩⟩

theorem dagger {f : Arrow M sem X (Y ⊕ X)} {a} (ha : Lift f.run a) :
    Lift (Arrow.dagger H f).run (FsTree.dagger a) :=
  ⟨FsTree.adm_dagger ha.1, fun x => ⟨safe_dagger H ha.1 (fun y => (ha.2 y).1) x,
    dagger_congr H ha f.rep_spec x⟩⟩

theorem eq {f g : Arrow M sem X Y} {a b} (ha : Lift f.run a) (hb : Lift g.run b)
    (h : ∀ x, a x = b x) : f = g :=
  Arrow.ext fun x => (ha.2 x).2.symm.trans ((congrArg (toPool M sem) (h x)).trans (hb.2 x).2)

end Lift
end Silmaril.SSA.QuotientIteration
