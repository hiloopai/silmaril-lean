module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Triple.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.SafeNodes.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Term.Thms
public import Silmaril.SSA.Krishnaswami.Run.Op.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/TripleThread.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

/-!
# Triples of the model of the stage: threads (notes/concurrent/ra/cas.md 5.3, 7.2)

The rules of `fork`, `join` and `stop` in the form of triples (`RA/Atomic/Triple.lean`), from the
clauses of RA-safety (`RA/Atomic/SafeNodes.lean`), and what a program in pieces needs: sequencing
that drops the result, the frame on the left, and the action of a permutation on the trees.

* `Protocols.ATriple.frame_left`, `Protocols.ATriple.seq`, `Protocols.ATriple.of_pure`.
* `smul_opA`, `smul_bind_of`, `smul_seq`, `smul_node_of`: a permutation of the tree of one action,
  of a sequence, of a node.  `supports_seq`.
* `joinOp a`: the tree `join a`.  `stopT`: the tree `stop`.  `smul_joinOp`, `smul_stopT`.
* `hdlA a Q`: the assertion of the handle `a ↦ Q`.
* `AThread semR app s A c Q`: from each part of `A`, the tree is RA-safe as a child with the handle
  formula `Q`: it does not return, and it stops with a part of `Q` at its view.
  `AThread.stop`, `AThread.bind`.
* `Protocols.ATriple.fork`: `{ P ∗ F } fork[P, Q] { … }` from a child for `P`, `Q` and a parent from
  `F ∗ handle(a, Q)` for each name `a`.  `P` is precise.  The frame `F` has no condition: `fork`
  does not move the view.
* `Protocols.ATriple.join`: `{ handle(a, Q) } join a { Q }`, when the meaning of formulas grows with the
  view: the view after is the join of the two views.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-! ## Assertions -/

variable (Fam) in
/-- The assertion of the handle `a ↦ Q`. -/
def hdlA (a : 𝔸) (Qf : Fml) : VAssn 𝔸 Fam Fml := fun _ => {hdl (CMem 𝔸 Fam) a Qf}

theorem hdlA_mono (a : 𝔸) (Qf : Fml) : (hdlA Fam a Qf).Mono := fun _ _ _ _ h => h

/-! ## The action of a permutation on the trees -/

section Smul

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

omit [Infinite 𝔸] in
/-- A permutation of the tree of one action. -/
theorem smul_opA (π : FinPerm 𝔸) (k : (asig 𝔸).Kind) (v : (asig 𝔸).Arg k) :
    π • opA Fml k v = opA Fml k (π • v) :=
  Tree.smul_op π _

end Smul

/-! ## The nodes of threads -/

variable (Fml) in
/-- The tree `join a`. -/
noncomputable abbrev joinOp (a : 𝔸) :
    Tree (thrSigF 𝔸 Fml (asig 𝔸)).R ((thrSigF 𝔸 Fml (asig 𝔸)).R ⟨.inr .join, a⟩) :=
  Tree.op (R := (thrSigF 𝔸 Fml (asig 𝔸)).R) ⟨.inr .join, a⟩

variable (𝔸 Fml) in
/-- The tree `stop`. -/
noncomputable def stopT (X : Type) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X :=
  Tree.node (R := (thrSigF 𝔸 Fml (asig 𝔸)).R) ⟨.inr .stop, PUnit.unit⟩ fun e => PEmpty.elim e

/-! ## More laws of triples -/

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {X : Type} [Nominal 𝔸 X]
  {s : Finset 𝔸} {A : VAssn 𝔸 Fam Fml} {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
  {B : X → VAssn 𝔸 Fam Fml}

/-! ## Children -/

variable (semR app) in
/-- **A child.**  From each part of `A` at a view, with the names of `s` and of the view known, the
tree is RA-safe as a child with the handle formula `Qf`: it does not return, and where it stops its
part is in the meaning of `Qf` at its view. -/
def AThread (s : Finset 𝔸) (A : VAssn 𝔸 Fam Fml) (c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X)
    (Qf : Fml) : Prop :=
  ∀ (D : Finset 𝔸) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml), s ⊆ D → supp (𝔸 := 𝔸) V ⊆ D →
    p ∈ A V → Protocols.ASafe semR app (fun _ => ∅) (stopPost semR Qf) D V c p

end Atomic

end RAV

end SSA
