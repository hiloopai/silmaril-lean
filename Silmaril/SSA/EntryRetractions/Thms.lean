module

public import Silmaril.SSA.Krishnaswami.Std.Model.Thms
import Silmaril.Proofs.SSA.EntryRetractions.Cross

/-!
# Limits of reversible changes to SSA label entries

New proofs for Neel Krishnaswami's *ssa-v2*, base §4.11 and theory §1.9.
See `NOTICES/KrishnaswamiSSA` for the original release and attribution.
-/

public section
namespace SSA.EntryRetractions
open Nom Ref SSA.Std SepAlg Machine

variable {N : Type} [DecidableEq N] [Infinite N]

section Runs
variable {X Y : Type} [Nominal N X] [Nominal N Y] {c c' : (model N).T X}
    {w w' u u' f q : Heap N} {G B : Finset N} {x : X}

/-- A fixed successful step can be replayed beside any frame that fits at
both ends and does not mention the names it binds. -/
theorem frame_step (h : (model N).M.Step c w B c' u)
    (d : Disjoint B (supp f)) (j : Join w f w') (k : Join u f u') :
    (model N).M.Step c w' B c' u' :=
  Proofs.frame_step h d j k

/-- It suffices to avoid the *keys* allocated along the run. Only the
names bound by the run must also be absent from stored pointers. -/
theorem frame_run (r : (model N).M.Exits c w B x u) :
    ∃ H : Finset N, ∀ f w' u', Disjoint H f.dom → Disjoint B (supp f) →
      Join w f w' → Join u f u' → (model N).M.Exits c w' B x u' :=
  Proofs.frame_run r

/-- In a successful identity round trip, suppose the intermediate heap
consists of an environment-supported part and a part with no ambient keys.
Then a hidden input name entails a hidden name in the intermediate value.
No type, mode or syntactic restriction is needed here. -/
theorem payload_support {w v r : Heap N} {y : Y} {B E : Finset N}
    {send : (model N).T Y} {recv : Y → (model N).T X}
    (hx : ¬ supp (𝔸 := N) x ⊆ G) (scope : FunSupports (↑G : Set N) recv)
    (fold : ∀ f u, Join w f u → (model N).M.out (Tree.bind send recv) u =
      (model N).M.out (Tree.ret x) u)
    (a : (model N).M.Exits send w B y v) (b : (model N).M.Exits (recv y) v E x w)
    (db : Disjoint (B ∪ E) G) (j : Join q r v) (hq : Disjoint q.dom G) (hr : supp (𝔸 := N) r ⊆ G) :
    ¬ supp (𝔸 := N) y ⊆ G :=
  Proofs.payload_support hx scope fold a b db j hq hr

end Runs

end SSA.EntryRetractions
