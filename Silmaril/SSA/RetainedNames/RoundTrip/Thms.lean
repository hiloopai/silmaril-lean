module

public import Silmaril.SSA.RetainedNames.RoundTrip.Defs
import Silmaril.Proofs.SSA.RetainedNames.RoundTrip

/-! # Frame compatibility, restored heaps and retained names -/

@[expose] public section

namespace Silmaril.SSA.RetainedNames

open _root_.SSA Nom SepAlg Machine
open scoped Pointwise

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W ι : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {El : ι → Type u} [∀ i, Nominal 𝔸 (El i)]

omit [Infinite 𝔸] in
/-- Compatibility tests ownership of the known-name component, independently of its contents. -/
theorem known_room (h : W) (K : Finset 𝔸) (g : W × Kn 𝔸) :
    room (h, Kn.some K) g ↔ room h g.1 ∧ g.2 = Kn.none :=
  Proofs.known_room h K g

omit [Infinite 𝔸] in
/-- The §7.5 coverage test can drop a change of K alone after any prefix. -/
theorem merge_known (h : W) (K K' : Finset 𝔸) (z : W × Kn 𝔸) (pre tl gs : List (W × Kn 𝔸)) :
    Cov room (pre ++ (h, Kn.some K) :: (h, Kn.some K') :: z :: tl) gs ↔
    Cov room (pre ++ (h, Kn.some K) :: z :: tl) gs :=
  Cov.merge_left (fun g => (known_room h K' g).trans (known_room h K g).symm) pre tl gs

variable {M : Machine 𝔸 S W} (L : Context 𝔸 El W) (i : ι)
  {P : Set W} {D K : Finset 𝔸}

/-- Both actions refer to the same designated lock. -/
theorem roundTrip_acts : Acts (Allowed M L) (roundTrip S L i) :=
  Proofs.roundTrip_acts L i

/-- The initial tree mentions only names of the family. -/
theorem roundTrip_support :
    Supports (↑(supp (𝔸 := 𝔸) (L.family i)) : Set 𝔸) (roundTrip S L i) :=
  Proofs.roundTrip_support L i

/-- The fixed reply adds no names to the support of the postcondition. -/
theorem restored_support (hP : Supports (↑D : Set 𝔸) P) :
    Supports (↑D : Set 𝔸) (restored L i P) :=
  Proofs.restored_support L i hP

/-- The pinned local rules for take and give compose for any determinate guard. -/
theorem roundTrip_triple (he : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hd : (L.family i).Determinate) (hP : Supports (↑D : Set 𝔸) P) :
    (M.withKnown El).Triple (roundTrip S L i) (kn P) (knPost (restored L i P)) :=
  Proofs.roundTrip_triple L i he hW hd hP

/-- Any heap of the guard witnesses a run from the empty owned heap back to it. -/
theorem roundTrip_exits {r : W} (hr : r ∈ L.guard i) (K : Finset 𝔸) :
    (M.withKnown El).Exits (roundTrip S L i) (emp, Kn.some K)
      (supp r \ (K ∪ supp (L.family i))) (L.reply i) (emp, Kn.some (K ∪ supp r)) :=
  Proofs.roundTrip_exits L i hr K

/-- Restoring the heap need not restore the outcome, even modulo renaming. -/
theorem roundTrip_ne_ret {r : W} (hr : r ∈ L.guard i) (hnew : ¬ supp r ⊆ K) :
    (M.withKnown El).out (roundTrip S L i) (emp, Kn.some K) ≠
      (M.withKnown El).out (Tree.ret (L.reply i)) (emp, Kn.some K) :=
  Proofs.roundTrip_ne_ret L i hr hnew

/-- Two threads on one initially free lock have a scheduled exit restoring the shared state. -/
theorem inter_roundTrip_exits [DecidableEq ι] (σ : (shared M L).Sched) (hi : M.NoInvent)
    (w : W) {F : Finset ι} (free : i ∈ F) :
    (shared M L).Exits (σ.inter (roundTrip S L i) (roundTrip S L i)) (w, Free.some F)
      ∅ (L.reply i, L.reply i) (w, Free.some F) :=
  Proofs.inter_roundTrip_exits L i σ hi w free

end Silmaril.SSA.RetainedNames
