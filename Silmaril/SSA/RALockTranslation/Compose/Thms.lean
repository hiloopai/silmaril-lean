module

public import Silmaril.SSA.RALockTranslation.Compose.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Compose

/-! Sequencing, iteration and scheduled parallel composition for Neel Krishnaswami's
named RA locks. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Y Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {R : Set (Y × Heap A)} {τ : A}

omit [Infinite A] in
/-- Rename a critical section with an arbitrary RA thread body. -/
theorem smul_withLock {i : Srt} (π : FinPerm A) (f : Fam A (El i) (WStore A (Val A)))
    (l τ : A) (b : Tree (raLockSig A (Val A) El).R X) :
    π • withLock f l τ b = withLock (π • f) (π l) (π τ) (π • b) :=
  Proofs.smul_withLock π f l τ b

omit [Infinite A] in
/-- Renaming a translated section also renames its *incoming* key. Useful
when the section follows a fork and that key is still unknown. -/
theorem smul_locked {i : Srt} (π : FinPerm A) (f : Fam A (El i) (WStore A (Val A)))
    (l : A) (c : Tree (heapSig A).R X) (τ : A) :
    π • locked f l c τ = locked (π • f) (π l) (π • c) (π τ) :=
  Proofs.smul_locked π f l c τ

/-- Support of a continuation formed from supported heap bodies, uniformly
over both the previous result and the fresh key. -/
theorem supports_locked {i : Srt} (f : Fam A (El i) (WStore A (Val A))) (l : A)
    {k : X → Tree (heapSig A).R Y} {d : Finset A} (hk : FunSupports (↑d : Set A) k) :
    FunSupports (↑(insert l (supp f ∪ d)) : Set A) (fun p : X × A => locked f l (k p.1) p.2) :=
  Proofs.supports_locked f l hk

omit [Nominal A X] in
/-- A lowered heap body has only ordinary memory actions. -/
theorem body_acts (g : Registry A L El) (l : A) (c : Tree (heapSig A).R X) :
    Acts (Registered g) (body El l c) :=
  Proofs.body_acts g l c

omit [Nominal A X] in
/-- Every lowered section has registered transfers, even with retirement. -/
theorem registered_locked (g : Registry A L El) (i : L) (τ : A) (c : Tree (heapSig A).R X) :
    Acts (Registered g) (locked (g.family i) (g.key i) c τ) :=
  Proofs.registered_locked g i τ c

/-- Infer the full scheduled-action discipline for a heap critical section. -/
theorem inside (g : Registry A L El) (i : L) (τ : A)
    {d : Finset A} (hq : Supports (↑d : Set A) Q) {c : Tree (heapSig A).R X}
    (hc : (heapMachine A).Thread (fun a => a.kind ≠ .free) c (star P (guard (g.inv i)))
      (starPost Q (guard (g.inv i)))) :
    (raLockM A (Val A) El).Thread (Registered g)
      (locked (g.family i) (g.key i) c τ) (pre τ P) (result Q) :=
  Proofs.inside g i τ hq hc

/-- Package a supported body postcondition with the unchanged view key. -/
theorem outside_of_body (g : Registry A L El) (τ : A) {c : Tree (heapSig A).R X}
    {q : Finset A} (hq : Supports (↑q : Set A) Q)
    (h : (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) (body El τ c) (pre τ P) (post τ Q)) :
    (raLockM A (Val A) El).Thread (Registered g) (outside El c τ) (pre τ P) (result Q) :=
  Proofs.outside_of_body g τ hq h

/-- Compile an ordinary heap thread between lock operations. -/
theorem outside_thread (g : Registry A L El) (τ : A) {c : Tree (heapSig A).R X}
    (hc : (heapMachine A).Thread (fun a => a.kind ≠ .free) c P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (outside El c τ) (pre τ P) (result Q) :=
  Proofs.outside_thread g τ hc

/-- A continuation is checked on the source heap slice for the result,
at the private view key actually returned by its predecessor. -/
theorem sequence {B : (raLockSig A (Val A) El).Act → Prop}
    {c : Tree (raLockSig A (Val A) El).R (X × A)}
    {k : X × A → Tree (raLockSig A (Val A) El).R (Y × A)} {d r : Finset A}
    (hc : (raLockM A (Val A) El).Thread B c (pre τ P) (result Q))
    (hk : ∀ p, (raLockM A (Val A) El).Thread B (k p) (pre p.2 {h | (p.1, h) ∈ Q}) (result R))
    (hs : FunSupports (↑d : Set A) k) (hr : Supports (↑r : Set A) R) :
    (raLockM A (Val A) El).Thread B (c.bind k) (pre τ P) (result R) :=
  Proofs.sequence hc hk hs hr

/-- Partial correctness of arbitrarily many key-changing critical sections. -/
theorem iteration {B : (raLockSig A (Val A) El).Act → Prop}
    {c : X × A → Tree (raLockSig A (Val A) El).R ((Y ⊕ X) × A)} {d q r : Finset A}
    (hc : ∀ p, (raLockM A (Val A) El).Thread B (c p) (pre p.2 {h | (p.1, h) ∈ Q})
      (result (sumPost R Q)))
    (hs : FunSupports (↑d : Set A) c) (hq : Supports (↑q : Set A) Q)
    (hr : Supports (↑r : Set A) R) (x : X) (τ : A) :
    (raLockM A (Val A) El).Thread B (repeatBody c x τ) (pre τ {h | (x, h) ∈ Q}) (result R) :=
  Proofs.iteration hc hs hq hr x τ

/-- Every designated transfer and memory operation meets the
pinned local action discipline. -/
theorem registered_admissible (g : Registry A L El) (a : (raLockSig A (Val A) El).Act)
    (h : Registered g a) : TAct El (raW A (Val A)) a :=
  Proofs.registered_admissible g a h

/-- Common named-scheduler rule for registered threads. The
private assertions can include held views or a change of key. -/
theorem parallel_registered [DecidableEq L] (g : Registry A L El) {K : Finset A}
    (hK : ∀ i, supp (g.family i) ⊆ K) (he : ∀ i, determinesReply (g.family i) (g.index i))
    {c : Tree (raLockSig A (Val A) El).R X} {d : Tree (raLockSig A (Val A) El).R Y}
    {U V : Set (WStore A (Val A))} {T : Set (X × WStore A (Val A))} {S : Set (Y × WStore A (Val A))}
    (hc : (raLockM A (Val A) El).Thread (Registered g) c U T)
    (hd : (raLockM A (Val A) El).Thread (Registered g) d V S) :
    (lockMachine g.locks).Triple (g.sched.inter c d) (star (up L (star U V)) (LockInv g.locks))
      (starPost (upPost L (parPost A T S)) (LockInv g.locks)) :=
  Proofs.parallel_registered g hK he hc hd

/-- A framed triple on the original named scheduler. Sensitive arguments
are bounded by construction. No support bound on the protected payloads. -/
theorem parallel [DecidableEq L] (g : Registry A L El) {K : Finset A}
    (hK : ∀ i, supp (g.family i) ⊆ K) (he : ∀ i, determinesReply (g.family i) (g.index i))
    {c : Tree (raLockSig A (Val A) El).R (X × A)}
    {d : Tree (raLockSig A (Val A) El).R (Y × A)} {T : Set (Heap A)} {ρ : A}
    (hc : (raLockM A (Val A) El).Thread (Registered g) c (pre τ P) (result Q))
    (hd : (raLockM A (Val A) El).Thread (Registered g) d (pre ρ T) (result R)) :
    (lockMachine g.locks).Triple (g.sched.inter c d)
      (star (up L (star (pre τ P) (pre ρ T))) (LockInv g.locks))
      (starPost (upPost L (parPost A (result Q) (result R))) (LockInv g.locks)) :=
  Proofs.parallel g hK he hc hd

end SSA.RALockTranslation
