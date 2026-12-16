module

public import Silmaril.SSA.RALockTranslation.Section.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Section

/-! Neel Krishnaswami's critical section, parameterized by a source heap contract.
The bind argument generalizes Model/RALock, §9.4(d). See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {i : Srt}
  {P G : Set (Heap A)} {Q : Set (X × Heap A)} {l τ : A}

theorem resource_determinate (l : A) {F : Fam A Unit (Heap A)} (hf : F.Determinate) :
    (resource l F).Determinate :=
  Proofs.resource_determinate l hf

/-- All branches of the heap tree may allocate, choose, read and write. -/
theorem body_thread (τ : A) {c : Tree (heapSig A).R X}
    (hc : (heapMachine A).Thread (fun a => a.kind ≠ .free) c P Q) :
    (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) (body El τ c) (pre τ P) (post τ Q) :=
  Proofs.body_thread τ hc

/-- It suffices to check the body separately for each pair of heaps
admitting compatible well-formed representations at the two view keys. -/
theorem withLock_fits (f : Fam A (El i) (WStore A (Val A))) (e : El i)
    (hd : f.Determinate) (take : ∀ a, f.sat a ⊆ pre l G) (give : pre l G ⊆ f.sat e)
    {d : Finset A} (hq : Supports (↑d : Set A) Q) {b : Tree (raLockSig A (Val A) El).R X}
    (run : ∀ h ∈ P, ∀ k ∈ G, (star (scA τ h.val) (scA l k.val)).Nonempty →
      (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) b
        (scA l (h.union k).val) (post l (starPost Q G))) :
    (raLockM A (Val A) El).Triple (withLock f l τ b) (pre τ P) (result Q) :=
  Proofs.withLock_fits f e hd take give hq run

/-- Only realizable separated inputs need a body triple. Precision suffices
for release. The acquired heap and returned heap need not have equal domains. -/
theorem withLock_thread (f : Fam A (El i) (WStore A (Val A))) (e : El i)
    (hd : f.Determinate) (take : ∀ a, f.sat a ⊆ pre l G) (give : pre l G ⊆ f.sat e)
    {d : Finset A} (hq : Supports (↑d : Set A) Q) {b : Tree (raLockSig A (Val A) El).R X}
    (hb : (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) b
      (pre l (star P G)) (post l (starPost Q G))) :
    (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) (withLock f l τ b)
      (pre τ P) (result Q) :=
  Proofs.withLock_thread f e hd take give hq hb

/-- Compile a heap critical section for the original named RA machine. -/
theorem locked_thread (I : HInv A (Val A)) (l : A) (i : Srt) (e : El i) (τ : A)
    {d : Finset A} (hq : Supports (↑d : Set A) Q) {c : Tree (heapSig A).R X}
    (hc : (heapMachine A).Thread (fun a => a.kind ≠ .free) c (star P (guard I))
      (starPost Q (guard I))) :
    (raLockM A (Val A) El).Thread (TAct El (raW A (Val A)))
      (locked (viewLock I l i e) l c τ) (pre τ P) (result Q) :=
  Proofs.locked_thread I l i e τ hq hc

/-- Compile a determinate source family, even with a hidden variable footprint. -/
theorem resource_thread (l τ : A) {F : Fam A Unit (Heap A)} (hf : F.Determinate)
    {d : Finset A} (hq : Supports (↑d : Set A) Q) {c : Tree (heapSig A).R X}
    (hc : (heapMachine A).Thread (fun a => a.kind ≠ .free) c (star P (F.sat ()))
      (starPost Q (F.sat ()))) :
    (raLockM A (Val A) One).Thread (TAct One (raW A (Val A)))
      (locked (El := One) (i := ()) (resource l F) l c τ) (pre τ P) (result Q) :=
  Proofs.resource_thread l τ hf hq hc

end SSA.RALockTranslation
