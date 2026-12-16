module

public import Silmaril.SSA.RALockTranslation.Retired.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Retired

/-! Composition of heap triples with private retired locations in Neel
Krishnaswami's RA resource model. Uses the existing RARawTriples lowering.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)]
  {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t : Finset A}

omit [Infinite A] in
theorem supports_zeros : Supports (↑(∅ : Finset A) : Set A) (zeros A) :=
  Proofs.supports_zeros

omit [Infinite A] in
theorem supports_retired (ht : Supports (↑t : Set A) Q) :
    Supports (↑t : Set A) (starPost Q (zeros A)) :=
  Proofs.supports_retired ht

/-- The existing retiring representation is exactly a disjoint extension by
a finite all-zero heap. One view is current for both domains. -/
theorem retired_split (τ : A) (h : Heap A) (w : WStore A (Val A)) :
    Represents true τ h w ↔ ∃ k u, k ∈ zeros A ∧ Join h k u ∧ w ∈ scA τ u.val :=
  Proofs.retired_split τ h w

omit [Nominal A X] in
/-- Move retirement into the source heap assertion. -/
theorem retired_post (τ : A) (Q : Set (X × Heap A)) :
    retiredPost τ Q = post τ (starPost Q (zeros A)) :=
  Proofs.retired_post τ Q

omit [Infinite A] [Nominal A X] in
/-- Separate old and new retired locations may be kept in a single private part. -/
theorem retired_idempotent (Q : Set (X × Heap A)) :
    starPost (starPost Q (zeros A)) (zeros A) = starPost Q (zeros A) :=
  Proofs.retired_idempotent Q

/-- All heap operations, including logical free, may run with arbitrary
previously retired locations in the owned part. -/
theorem retired_body (τ : A) (hc : Supports (↑s : Set A) c) (hq : Supports (↑t : Set A) Q)
    (h : (heapMachine A).Triple c P Q) :
    (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) (body El τ c)
      (pre τ (star P (zeros A))) (post τ (starPost Q (zeros A))) :=
  Proofs.retired_body τ hc hq h

omit [Infinite A] in
/-- Exchange two framed resources by separation algebra associativity. -/

theorem swap_parts (P G F : Set (Heap A)) : star (star P G) F = star (star P F) G :=
  Proofs.swap_parts P G F

omit [Infinite A] [Nominal A X] in
/-- Exchange two frames at the same reply. -/
theorem swap_posts (Q : Set (X × Heap A)) (G F : Set (Heap A)) :
    starPost (starPost Q G) F = starPost (starPost Q F) G :=
  Proofs.swap_posts Q G F

/-- Keep retired histories with the private owner, never weakening the
resource required by registered exhale. -/
theorem retired_section {i : Srt} (f : Fam A (El i) (WStore A (Val A))) (e : El i) (l τ : A)
    {G : Set (Heap A)} (hd : f.Determinate) (take : ∀ a, f.sat a ⊆ pre l G)
    (give : pre l G ⊆ f.sat e) {u : Finset A} (hg : Supports (↑u : Set A) G)
    (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q)
    (tr : (heapMachine A).Triple c (star P G) (starPost Q G)) :
    (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) (locked f l c τ)
      (pre τ (star P (zeros A))) (result (starPost Q (zeros A))) :=
  Proofs.retired_section f e l τ hd take give hg hs ht tr

/-- Whole local source section, with free and arbitrary precise guard. -/
theorem translate_retired (l τ : A) {F : Fam A Unit (Heap A)} (hf : F.Determinate)
    (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q)
    (tr : (heapThreads A).Triple (heapSection F c) P Q) :
    (raLockM A (Val A) One).Thread (TAct One (raW A (Val A)))
      (locked (El := One) (i := ()) (resource l F) l c τ)
      (pre τ (star P (zeros A))) (result (starPost Q (zeros A))) :=
  Proofs.translate_retired l τ hf hs ht tr

/-- Retiring transport to the pinned named registry. -/
theorem registered_retired {L : Type} (g : Registry A L El) (i : L) (τ : A)
    (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q)
    (tr : (heapThreads A).Triple (heapSection (heapFamily (g.inv i)) c) P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (locked (g.family i) (g.key i) c τ)
      (pre τ (star P (zeros A))) (result (starPost Q (zeros A))) :=
  Proofs.registered_retired g i τ hs ht tr

/-- Private heap code composes with the retiring lock rule. -/
theorem outside_retired {L : Type} (g : Registry A L El) (τ : A)
    (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q)
    (tr : (heapMachine A).Triple c P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (outside El c τ)
      (pre τ (star P (zeros A))) (result (starPost Q (zeros A))) :=
  Proofs.outside_retired g τ hs ht tr

omit [Infinite A] [Nominal A X] in
/-- Rewriting this equality makes the iteration rule accept an invariant
and exit condition both carrying retired private histories. -/
theorem retire_sum {Y : Type} (R : Set (Y × Heap A)) (Q : Set (X × Heap A)) :
    starPost (sumPost R Q) (zeros A) = sumPost (starPost R (zeros A)) (starPost Q (zeros A)) :=
  Proofs.retire_sum R Q

end SSA.RALockTranslation
