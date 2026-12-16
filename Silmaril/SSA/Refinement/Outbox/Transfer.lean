module

public import Silmaril.SSA.Refinement.Outbox.Defs

import Silmaril.Proofs.SSA.Refinement.Outbox.Recorder
import Silmaril.Proofs.SSA.Refinement.Outbox.Transfer

/-! New Silmaril proof for Neel Krishnaswami's *ssa-v2*, concurrent
refinement §4.11, H3. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.Outbox

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {Sp : Finset A → Set (Part A W F)} {s D : Finset A} {q q' : E.Q} {t i : A}
  {T : Tbl A W F} {o a : Option F} {p r : Part A W F} {x : X}
  {c c' : Tree (thrSigF A F S).R X} {Post : Finset A → Set (X × Part A W F)}

/-- No fixed name is added to the observer. -/
theorem named [MulAction (FinPerm A) E.Q] (h : E.Named D) : (recorder E).Named D :=
  Proofs.named h

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Reachability of an outbox entry is precisely coverage of a recording state. -/
theorem seen_iff {σ : Pool.Cfg A S W F X} (hf : Fits sem σ (E.part q)) :
    Seen M sem E (D, σ, q) q' i x r a ↔
      ∃ g, Covers M sem (recorder E) D σ (.inl q) (.inr (q', .cont i x r a, g)) :=
  Proofs.seen_iff hf

omit [∀ k, Nominal A (S.Arg k)] in
/-- The same observer state, id, value, resources and token are attainable above.
The proof uses only the coverage clause of the finite preorder. -/
theorem transfer [MulAction (FinPerm A) E.Q] (hle : ShowsFinS M sem Sp s c c' p)
    (hs : s ⊆ D) (he : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hx : Seen M sem E (D, Cfg.one T t c p o, q) q' i x r a) :
    Seen M sem E (D, Cfg.one T t c' p o, q) q' i x r a :=
  Proofs.transfer hle hs he ho hf hx

omit [∀ k, Nominal A (S.Arg k)] in
/-- H3 for fixed posts, without a machine, safety or support hypothesis beyond
those of the finite observations. The post need not be equivariant. -/
theorem constant (hle : ShowsFinS M sem Sp s c c' p) {P : Set (X × Part A W F)}
    (hv : Returns M sem (fun _ => P) Sp s c' p) : Returns M sem (fun _ => P) Sp s c p :=
  Proofs.constant hle hv

/-- H3 for indexed posts insensitive to extra names on supported entries.
No monotonicity of the return post is needed. -/
theorem down (hw : NomSepAlg.W1 A W) (hle : LeSRev M sem Sp s c c' p)
    (hi : Independent s Post) (hv : Returns M sem Post Sp s c' p) : Returns M sem Post Sp s c p :=
  Proofs.down hw hle hi hv

/-- Equality on the released four observations gives identical return obligations. -/
theorem returns_iff (hw : NomSepAlg.W1 A W) (he : EquivSRev M sem Sp s c c' p)
    (hi : Independent s Post) : Returns M sem Post Sp s c p ↔ Returns M sem Post Sp s c' p :=
  ⟨down hw he.2 hi, down hw he.1 hi⟩

end SSA.Refinement.Outbox
