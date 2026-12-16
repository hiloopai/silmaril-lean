module

public import Silmaril.SSA.RALockTranslation.Key.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Key

/-! Keep a caller's view key using fork and join in Neel Krishnaswami's RA
machine. This additional protocol uses the original lock families.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {P G : Set (Heap A)} {Q : Set (X × Heap A)}
  {τ : A} {s t : Finset A}

omit [Infinite A] in
/-- A fixed return key adds at most that key to the heap post's support. -/
theorem supports_post (τ : A) (hq : Supports (↑t : Set A) Q) :
    Supports (↑(insert τ t) : Set A) (post τ Q) :=
  Proofs.supports_post τ hq

omit [Infinite A] in
/-- The temporary view key does not add support to the whole tree. -/
theorem supports_keepKey (τ : A) {k : A → Tree (raLockSig A (Val A) El).R (X × A)}
    (hk : FunSupports (↑s : Set A) k) : Supports (↑(insert τ s) : Set A) (keepKey τ k) :=
  Proofs.supports_keepKey τ hk

/-- Framed partial correctness at the original key. The callee may
change keys arbitrarily often, provided it returns a current view. -/
theorem keepKey_thread (τ : A) {B : (raLockSig A (Val A) El).Act → Prop}
    (fork : B (baseAct A _ El ⟨.fork, τ⟩)) (join : ∀ n, B (baseAct A _ El ⟨.join, (τ, n)⟩))
    {k : A → Tree (raLockSig A (Val A) El).R (X × A)}
    (hk : FunSupports (↑s : Set A) k) (hq : Supports (↑t : Set A) Q)
    (hc : ∀ n, (raLockM A (Val A) El).Thread B (k n) (pre n P) (result Q)) :
    (raLockM A (Val A) El).Thread B (keepKey τ k) (pre τ P) (post τ Q) :=
  Proofs.keepKey_thread τ fork join hk hq hc

/-- Uniform support over the unknown incoming key. -/
theorem supports_entry {i : Srt} (f : Fam A (El i) (WStore A (Val A))) (l : A)
    {b : Tree (raLockSig A (Val A) El).R X} (hs : Supports (↑s : Set A) b) :
    FunSupports (↑(insert l (supp f ∪ s)) : Set A) (fun n => withLock f l n b) :=
  Proofs.supports_entry f l hs

/-- The caller keeps its key. The inner body works at the lock's
key and restores the exact invariant beside its private post. -/
theorem nested_thread {i : Srt} (f : Fam A (El i) (WStore A (Val A))) (e : El i) (l τ : A)
    (hd : f.Determinate) (take : ∀ a, f.sat a ⊆ pre l G) (give : pre l G ⊆ f.sat e)
    (hq : Supports (↑t : Set A) Q) {b : Tree (raLockSig A (Val A) El).R X}
    (hb : (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) b
      (pre l (star P G)) (post l (starPost Q G))) :
    (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) (nested f l τ b)
      (pre τ P) (post τ Q) :=
  Proofs.nested_thread f e l τ hd take give hq hb

/-- Enter a named lock around any registered thread working at its key.
The calling thread will receive a new key. -/
theorem withLock_registered (g : Registry A L El) (i : L) (τ : A) (hq : Supports (↑t : Set A) Q)
    {b : Tree (raLockSig A (Val A) El).R X}
    (hb : (raLockM A (Val A) El).Thread (Registered g) b
      (pre (g.key i) (star P (guard (g.inv i)))) (post (g.key i) (starPost Q (guard (g.inv i))))) :
    (raLockM A (Val A) El).Thread (Registered g) (withLock (g.family i) (g.key i) τ b)
      (pre τ P) (result Q) :=
  Proofs.withLock_registered g i τ hq hb

/-- Enter a named lock as a subcomputation, restoring the surrounding
section's key so that it can release its own guard. -/
theorem nested_registered (g : Registry A L El) (i : L) (τ : A) (hq : Supports (↑t : Set A) Q)
    {b : Tree (raLockSig A (Val A) El).R X}
    (hb : (raLockM A (Val A) El).Thread (Registered g) b
      (pre (g.key i) (star P (guard (g.inv i)))) (post (g.key i) (starPost Q (guard (g.inv i))))) :
    (raLockM A (Val A) El).Thread (Registered g) (nested (g.family i) (g.key i) τ b)
      (pre τ P) (post τ Q) :=
  Proofs.nested_registered g i τ hq hb

end SSA.RALockTranslation
