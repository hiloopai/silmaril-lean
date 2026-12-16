module

public import Silmaril.SSA.RALockTranslation.Separate.Thms
public import Silmaril.SSA.RALockTranslation.Stack.Thms

/-! Acquire and release lists with independent order in Neel Krishnaswami's
RA lock machine. See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
  {P : Set (Heap A)} {Q : Set (X × Heap A)} {s t : Finset A}
  {U : Set (WStore A (Val A))} {V : Set (X × WStore A (Val A))}
  {b : Tree (raLockSig A (Val A) El).R X} (g : Registry A L El)

/-- Private post with a finite set of outstanding view reservations. -/
def heldPost (g : Registry A L El) (τ : A) (Q : Set (X × Heap A)) (K : Finset L) :
    Set (X × WStore A (Val A)) := starPost (post τ Q) (reserves g K)

/-- Acquire the listed locks in list order before b. -/
noncomputable def borrowAll (g : Registry A L El) (τ : A) (b : Tree (raLockSig A (Val A) El).R X) :
    List L → Tree (raLockSig A (Val A) El).R X
  | [] => b
  | i :: is => (borrow (g.family i) (g.key i) τ).bind fun _ => borrowAll g τ b is

/-- Return the locks in reverse list order after b, preserving b's reply. -/
noncomputable def returnAll (g : Registry A L El) (τ : A) (b : Tree (raLockSig A (Val A) El).R X) :
    List L → Tree (raLockSig A (Val A) El).R X
  | [] => b
  | i :: is => (returnAll g τ b is).bind fun x =>
    (returnLock (g.family i) (g.key i) τ).bind fun _ => Tree.ret x

end SSA.RALockTranslation
