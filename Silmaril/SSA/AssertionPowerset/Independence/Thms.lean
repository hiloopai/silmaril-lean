module

public import Silmaril.SSA.AssertionPowerset.Independence.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.Independence.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

open SSA.SepAlg

universe u
variable {H X Y Z : Type u} [SSA.SepAlg H] {S T : Set H}
    {A B : Set (Action H)} {c : Beh H X} {d : Beh H Y} {P : Post H X} {Q : Post H Y}

theorem region_valid (va : ∀ a ∈ A, Triple a.pre a.run a.post) (hc : Region A S c P) :
    Triple S c P :=
  Proofs.region_valid va hc

theorem commutes_iff (S : Set H) (c : Beh H X) (d : Beh H Y) :
    Commutes S c d ↔ Agree S (seq c fun x => seq d fun y => ret (x, y))
      (seq d fun y => seq c fun x => ret (x, y)) :=
  Proofs.commutes_iff S c d

theorem seq_commutes (tc : Triple S c P) (cc : Commutes (star S T) c d)
    {k : X → Beh H Z} (ck : ∀ x, Commutes (star (P x) T) (k x) d) :
    Commutes (star S T) (seq c k) d :=
  Proofs.seq_commutes tc cc ck

theorem dagger_commutes {I : Post H X} {R : Post H Z} {f : X → Beh H (Z ⊕ X)}
    (tc : Invariant I f R) (td : Triple T d Q) (cc : ∀ x, Commutes (star (I x) T) (f x) d)
    (x : X) : Commutes (star (I x) T) (dagger f x) d :=
  Proofs.dagger_commutes tc td cc x

/-- Pairwise independence lifts to entire regions, even if the regions cease to be exact. -/
theorem regions_commute (va : ∀ a ∈ A, Triple a.pre a.run a.post)
    (vb : ∀ b ∈ B, Triple b.pre b.run b.post)
    (comm : ∀ a ∈ A, ∀ b ∈ B, Commutes (star a.pre b.pre) a.run b.run)
    (hc : Region A S c P) (hd : Region B T d Q) : Commutes (star S T) c d :=
  Proofs.regions_commute va vb comm hc hd

/-- (M8) The domain restrictions apply across the regions, in both directions. -/
theorem exact_regions_commute (va : ∀ a ∈ A, Triple a.pre a.run a.post)
    (vb : ∀ b ∈ B, Triple b.pre b.run b.post)
    (ea : ∀ a ∈ A, Exact a.pre a.run) (eb : ∀ b ∈ B, Exact b.pre b.run)
    (ab : ∀ a ∈ A, ∀ b ∈ B, NoFree a.pre a.run ∨ NoAlloc b.pre b.run)
    (ba : ∀ b ∈ B, ∀ a ∈ A, NoFree b.pre b.run ∨ NoAlloc a.pre a.run)
    (hc : Region A S c P) (hd : Region B T d Q) : Commutes (star S T) c d :=
  regions_commute va vb (fun a ha b hb =>
    exact_commutes (ea a ha) (eb b hb) (ab a ha b hb) (ba b hb a ha)) hc hd

end Silmaril.SSA.AssertionPowerset
