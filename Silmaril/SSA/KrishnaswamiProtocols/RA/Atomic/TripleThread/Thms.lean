module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.TripleThread.Defs
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.RA.Atomic.TripleThread

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/TripleThread.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

section Smul

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

omit [Infinite 𝔸] in
/-- A permutation of a sequence, with a continuation that commutes with it. -/
theorem smul_bind_of (π : FinPerm 𝔸) {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    {d d' : X → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R Y} (h : ∀ x, π • d x = d' (π • x)) :
    π • Tree.bind c d = Tree.bind (π • c) d' :=
  proof_smul_bind_of π h

omit [Infinite 𝔸] in
/-- A permutation of a sequence that drops the result. -/
theorem smul_seq (π : FinPerm 𝔸) (c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X)
    (t : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R Y) :
    π • Tree.bind c (fun _ => t) = Tree.bind (π • c) fun _ => π • t :=
  smul_bind_of π fun _ => rfl

omit [Infinite 𝔸] in
/-- A sequence that drops the result is supported by what supports its two trees. -/
theorem supports_seq {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    {t : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R Y} (hc : Supports (↑D : Set 𝔸) c)
    (ht : Supports (↑D : Set 𝔸) t) : Supports (↑D : Set 𝔸) (Tree.bind c fun _ => t) :=
  fun π hπ => by rw [smul_seq, hc π hπ, ht π hπ]

omit [Infinite 𝔸] in
/-- A permutation of a node, with subtrees that commute with it. -/
theorem smul_node_of (π : FinPerm 𝔸) (k : (thrSigF 𝔸 Fml (asig 𝔸)).Kind)
    {v v' : (thrSigF 𝔸 Fml (asig 𝔸)).Arg k}
    {κ κ' : (thrSigF 𝔸 Fml (asig 𝔸)).Ret k → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    (hv : π • v = v') (h : ∀ r, π • κ r = κ' (π • r)) :
    π • Tree.node (R := (thrSigF 𝔸 Fml (asig 𝔸)).R) ⟨k, v⟩ κ =
      Tree.node (R := (thrSigF 𝔸 Fml (asig 𝔸)).R) ⟨k, v'⟩ κ' :=
  proof_smul_node_of π k hv h

end Smul

omit [Infinite 𝔸] in
theorem smul_joinOp (π : FinPerm 𝔸) (a : 𝔸) : π • joinOp Fml a = joinOp Fml (π a) :=
  proof_smul_joinOp π a

omit [Infinite 𝔸] in
theorem smul_stopT (π : FinPerm 𝔸) (X : Type) [Nominal 𝔸 X] :
    π • stopT 𝔸 Fml X = stopT 𝔸 Fml X :=
  smul_node_of π (.inr .stop) rfl fun r => PEmpty.elim r

omit [Infinite 𝔸] in
theorem supports_joinOp {a : 𝔸} {D : Finset 𝔸} (ha : a ∈ D) :
    Supports (↑D : Set 𝔸) (joinOp Fml a) :=
  proof_supports_joinOp ha

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {X : Type} [Nominal 𝔸 X]
  {s : Finset 𝔸} {A : VAssn 𝔸 Fam Fml} {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
  {B : X → VAssn 𝔸 Fam Fml}

/-- The frame rule, with the frame on the left. -/
theorem Protocols.ATriple.frame_left {F : VAssn 𝔸 Fam Fml} (hF : F.Mono) (h : Protocols.ATriple semR app s A c B) :
    Protocols.ATriple semR app s (vstar F A) c fun x => vstar F (B x) :=
  (h.frame hF).conseq subset_rfl (fun _ => vstar_comm) fun _ _ => vstar_comm

/-- Sequencing that drops the result. -/
theorem Protocols.ATriple.seq {Y : Type} [Nominal 𝔸 Y] {t : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R Y}
    {M : X → VAssn 𝔸 Fam Fml} {B : Y → VAssn 𝔸 Fam Fml} (ht : Supports (↑s : Set 𝔸) t)
    (hc : Protocols.ATriple semR app s A c M) (hk : ∀ x, Protocols.ATriple semR app (s ∪ supp x) (M x) t B) :
    Protocols.ATriple semR app s A (Tree.bind c fun _ => t) B :=
  Protocols.ATriple.bind (fun π hπ _ => ht π hπ) hc hk

/-- A fact of the precondition is known. -/
theorem Protocols.ATriple.of_pure {φ : Prop} (h : φ → Protocols.ATriple semR app s A c B) :
    Protocols.ATriple semR app s (fun V => {p | φ ∧ p ∈ A V}) c B :=
  fun D V p hs hV hp => h hp.1 D V p hs hV hp.2

/-- `stop`, from a part of the handle formula. -/
theorem AThread.stop {Qf : Fml} (hA : ∀ V, A V ⊆ semR Qf V) :
    AThread semR app s A (stopT 𝔸 Fml X) Qf := fun _ V _ _ hV hp =>
  rSafeX_stop (fun π _ => smul_stopT π X) hV (hA V hp)

/-- A tree with a triple, then a child. -/
theorem AThread.bind {Y : Type} [Nominal 𝔸 Y] {d : X → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R Y}
    {M : X → VAssn 𝔸 Fam Fml} {Qf : Fml} (hd : FunSupports (↑s : Set 𝔸) d)
    (hc : Protocols.ATriple semR app s A c M)
    (hk : ∀ x, AThread semR app (s ∪ supp x) (M x) (d x) Qf) :
    AThread semR app s A (Tree.bind c d) Qf := fun _ _ _ hs hV hp =>
  RSafeX.bind hd hs (hc.safe hs hV hp) fun D' x V' p' hDD hx hV' hm =>
    hk x D' V' p' (Finset.union_subset (hs.trans hDD) (supp_of_supports_ret hx)) hV' hm

/-! ## `fork` and `join` -/

/-- **The rule of `fork`.**  The child takes a part of `P`, which is precise, and is a child for the
handle formula `Qf`; the parent goes on with the rest and the handle of the new thread. -/
theorem Protocols.ATriple.fork {P Qf : Fml} {F : VAssn 𝔸 Fam Fml}
    {κ : (thrSigF 𝔸 Fml (asig 𝔸)).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    (hs : Supports (↑s : Set 𝔸)
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) κ))
    (hP : RPrecise semR P)
    (hc : AThread semR app s (semR P) (κ (Sum.inr PUnit.unit)) Qf)
    (hp : ∀ a, Protocols.ATriple semR app (insert a s) (vstar F (hdlA Fam a Qf)) (κ (Sum.inl a)) B) :
    Protocols.ATriple semR app s (vstar (semR P) F)
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) κ) B :=
  Protocols.ATriple.proof_fork hs hP hc hp

/-- **The rule of `join`.**  `{ handle(a, Q) } join a { Q }`: the part of the child, at the join of
the two views. -/
theorem Protocols.ATriple.join (hmono : semR.Mono) {a : 𝔸} {Qf : Fml} (ha : a ∈ s) :
    Protocols.ATriple semR app s (hdlA Fam a Qf) (joinOp Fml a) fun _ => semR Qf :=
  Protocols.ATriple.proof_join hmono ha

end Atomic

end RAV

end SSA
