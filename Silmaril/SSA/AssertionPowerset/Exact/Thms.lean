module

public import Silmaril.SSA.AssertionPowerset.Exact.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.Exact.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

open Silmaril.Relational.UB SSA.SepAlg

universe u
variable {H X Y : Type u} [SSA.SepAlg H] {S T : Set H}
    {c : Beh H X} {d : Beh H Y} {k : X → Beh H Y} {P : Post H X} {R : Post H Y}

theorem exact_iff (S : Set H) (c : Beh H X) :
    Exact S c ↔ ∀ h ∈ S, ∀ g w, Join h g w →
      c w = Catastrophic.defined {p | ∃ a, Out c h p.1 a ∧ Join a g p.2} :=
  Proofs.exact_iff S c

theorem triple_out (hc : Triple S c P) {h : H} (hs : h ∈ S) {x : X} {a : H}
    (o : Out c h x a) : a ∈ P x :=
  Proofs.triple_out hc hs o

theorem exact_triple (hc : Exact S c)
    (post : ∀ h ∈ S, ∀ x a, Out c h x a → a ∈ P x) : Triple S c P :=
  Proofs.exact_triple hc post

theorem out_seq (tc : Triple S c P) (tk : ∀ x, Triple (P x) (k x) R)
    {h : H} (hs : h ∈ S) (y : Y) (b : H) :
    Out (seq c k) h y b ↔ ∃ x a, Out c h x a ∧ Out (k x) a y b :=
  Proofs.out_seq tc tk hs y b

/-- (M8) Exactness composes if the intermediate heap fits every relevant frame. -/
theorem exact_seq (tc : Triple S c P) (tk : ∀ x, Triple (P x) (k x) R)
    (ec : Exact S c) (ek : ∀ x, Exact (P x) (k x))
    (fit : NoAlloc S c ∨ ∀ x, NoFree (P x) (k x)) : Exact S (seq c k) :=
  Proofs.exact_seq tc tk ec ek fit

/-- Exclude address reuse across the two computations in both directions. -/
theorem exact_commutes (ec : Exact S c) (ed : Exact T d)
    (cd : NoFree S c ∨ NoAlloc T d) (dc : NoFree T d ∨ NoAlloc S c) :
    Commutes (star S T) c d :=
  Proofs.exact_commutes ec ed cd dc

theorem noFree_seq (tc : Triple S c P) (tk : ∀ x, Triple (P x) (k x) R)
    (hc : NoFree S c) (hk : ∀ x, NoFree (P x) (k x)) : NoFree S (seq c k) :=
  Proofs.noFree_seq tc tk hc hk

theorem noAlloc_seq (tc : Triple S c P) (tk : ∀ x, Triple (P x) (k x) R)
    (hc : NoAlloc S c) (hk : ∀ x, NoAlloc (P x) (k x)) : NoAlloc S (seq c k) :=
  Proofs.noAlloc_seq tc tk hc hk

end Silmaril.SSA.AssertionPowerset
