module

public import Silmaril.SSA.Krishnaswami.Thread.Seq.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Seq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Seq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-! ## Names -/

section Names

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A permutation that fixes the names of `F` keeps a set apart from `F`. -/
theorem disjoint_map_of_fixes {B F : Finset 𝔸} {ρ : FinPerm 𝔸} (hB : Disjoint B F)
    (hρ : ∀ a ∈ F, ρ a = a) : Disjoint (B.map ρ.toEmbedding) F :=
  proof_disjoint_map_of_fixes hB hρ

variable {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A : Type u} [Nominal 𝔸 A]

/-- Two representatives of an outcome, apart from the names of `τ`, are two representatives of one
outcome with the tokens `τ` and `o`. -/
theorem Res.mk_lpart {B B' : Finset 𝔸} {b b' : A} {w w' : W} {τ : Tok 𝔸 Fml} (o : Obs)
    (h : Res.mk B (b, w) = Res.mk B' (b', w')) (hB : Disjoint B (supp τ))
    (hB' : Disjoint B' (supp τ)) :
    Res.mk B (b, (((w, τ), o) : LPart 𝔸 W Fml)) = Res.mk B' (b', ((w', τ), o)) :=
  Res.proof_mk_lpart o h hB hB'

/-- A representative, apart from the names of `τ`, of an outcome with the tokens `τ` and `o` has
these tokens. -/
theorem Res.of_mk_lpart {B B' : Finset 𝔸} {b b' : A} {q : LPart 𝔸 W Fml} {w' : W}
    {τ : Tok 𝔸 Fml} {o : Obs}
    (h : Res.mk B (b, q) = Res.mk B' (b', (((w', τ), o) : LPart 𝔸 W Fml)))
    (hB : Disjoint B (supp τ)) (hB' : Disjoint B' (supp τ)) :
    ∃ w, q = ((w, τ), o) ∧ Res.mk B (b, w) = Res.mk B' (b', w') :=
  Res.proof_of_mk_lpart h hB hB'

end Names

namespace Tree

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

/-- A support of a tree of the model, as a thread tree, supports the tree. -/
theorem supports_of_thr {s : Set 𝔸} {c : Tree S.R X}
    (hs : Supports s (thr c : Tree (thrSig 𝔸 S).R X)) : Supports s c :=
  proof_supports_of_thr hs

omit [DecidableEq 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A tree of the model that is a node, as a thread tree, is a node of the model. -/
theorem thr_eq_node {c : Tree S.R X} {a : (thrSig 𝔸 S).Act}
    {κ' : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X} (h : thr c = node a κ') :
    ∃ (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree S.R X),
      c = node (⟨k, v⟩ : S.Act) κ ∧ a = ⟨.inl k, v⟩ :=
  proof_thr_eq_node h

end Tree

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

section Def

variable {Fml : Type u} [Nominal 𝔸 Fml] {A : Type u} [Nominal 𝔸 A]

/-- A representative with names apart from the tokens is in `seqSet q O` if it has the tokens of
`q`, and its outcome of the model is in `O`. -/
theorem mem_seqSet {q q' : LPart 𝔸 W Fml} {O : Set (Res 𝔸 (A × W))} {B : Finset 𝔸} {b : A}
    (hB : Disjoint B (supp q.1.2)) :
    Res.mk B (b, q') ∈ seqSet q O ↔ ∃ w', q' = ((w', q.1.2), q.2) ∧ Res.mk B (b, w') ∈ O :=
  proof_mem_seqSet hB

/-- A representative of an outcome in `seqSet q O`, with names apart from those of `q`.  It has the
tokens of `q`, and it gives a representative of an outcome in `O`. -/
theorem of_mem_seqSet {q q' : LPart 𝔸 W Fml} {O : Set (Res 𝔸 (A × W))} {B : Finset 𝔸} {b : A}
    (hmem : Res.mk B (b, q') ∈ seqSet q O) (hsub : B ⊆ supp (b, q'))
    (hd : Disjoint B (supp q)) :
    ∃ w', q' = ((w', q.1.2), q.2) ∧ Res.mk B (b, w') ∈ O ∧ B ⊆ supp (b, w') ∧
      Disjoint B (supp q.1.1) ∧ Disjoint B (supp q.1.2) :=
  proof_of_mem_seqSet hmem hsub hd

@[simp] theorem seqSet_empty (q : LPart 𝔸 W Fml) :
    seqSet q (∅ : Set (Res 𝔸 (A × W))) = ∅ :=
  proof_seqSet_empty q

/-- `seqSet q O` has an outcome if `O` has one. -/
theorem seqSet_eq_empty {q : LPart 𝔸 W Fml} {O : Set (Res 𝔸 (A × W))} :
    seqSet q O = ∅ ↔ O = ∅ :=
  proof_seqSet_eq_empty

/-- `seqSet` is equivariant. -/
theorem seqSet_smul (π : FinPerm 𝔸) (q : LPart 𝔸 W Fml) (O : Set (Res 𝔸 (A × W))) :
    seqSet (π • q) ((π • ·) '' O) = (π • ·) '' seqSet q O :=
  proof_seqSet_smul π q O

/-- The names of an outcome in `seqSet q O` are names of the outcome in `O`, or of the tokens. -/
theorem supp_seqSet_subset {q : LPart 𝔸 W Fml} {O : Set (Res 𝔸 (A × W))}
    {r : Res 𝔸 (A × LPart 𝔸 W Fml)} (hr : r ∈ seqSet q O) {s : Finset 𝔸}
    (hO : ∀ r₀ ∈ O, supp r₀ ⊆ s ∪ supp q.1.1) : supp r ⊆ s ∪ supp q :=
  proof_supp_seqSet_subset hr hO

end Def

variable {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml]

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
@[simp] theorem seq_step_inl (k : S.Kind) (v : S.Arg k) (q : LPart 𝔸 W Fml) :
    (M.seq Fml).step (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) q =
      (M.step ⟨k, v⟩ q.1.1).map (seqSet q) :=
  proof_seq_step_inl k v q

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
@[simp] theorem seq_step_inr (k : ThrKind.{u}) (v : ThrKind.Arg 𝔸 k) (q : LPart 𝔸 W Fml) :
    (M.seq Fml).step (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) q = none :=
  proof_seq_step_inr k v q

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- The step of an action of the model, given as an action. -/
theorem seq_step_act (a : S.Act) (q : LPart 𝔸 W Fml) :
    (M.seq Fml).step (⟨.inl a.kind, a.arg⟩ : (thrSig 𝔸 S).Act) q =
      (M.step a q.1.1).map (seqSet q) := rfl

/-- The sequential machine is equivariant, if the model is. -/
theorem seq_equivariant (h : M.Equivariant) : (M.seq Fml).Equivariant :=
  proof_seq_equivariant h

/-- The sequential machine invents no name, if the model does not. -/
theorem seq_noInvent (h : M.NoInvent) : (M.seq Fml).NoInvent :=
  proof_seq_noInvent h

/-! ## A thread node faults -/

section ThrNode

variable {X : Type u} [Nominal 𝔸 X]

/-- A thread node faults in the sequential machine. -/
theorem seq_faults_thrNode (k : ThrKind.{u}) (v : ThrKind.Arg 𝔸 k)
    (κ : (thrSig 𝔸 S).R ⟨.inr k, v⟩ → Tree (thrSig 𝔸 S).R X) (q : LPart 𝔸 W Fml) :
    (M.seq Fml).Faults (Tree.node (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) κ) q :=
  ⟨_, q, _, κ, Reaches.refl _ _, rfl, rfl⟩

/-- A run that reaches a thread node faults. -/
theorem seq_faults_of_reaches_thrNode {c : Tree (thrSig 𝔸 S).R X} {q q' : LPart 𝔸 W Fml}
    {k : ThrKind.{u}} {v : ThrKind.Arg 𝔸 k}
    {κ : (thrSig 𝔸 S).R ⟨.inr k, v⟩ → Tree (thrSig 𝔸 S).R X}
    (h : (M.seq Fml).Reaches c q (Tree.node (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) κ) q') :
    (M.seq Fml).Faults c q :=
  proof_seq_faults_of_reaches_thrNode h

/-- A thread tree that does not fault in the sequential machine reaches no thread node: a node
that it reaches is an action of the model, and this action does not fault. -/
theorem not_faults_seq_reaches {c : Tree (thrSig 𝔸 S).R X} {q q' : LPart 𝔸 W Fml}
    (hnf : ¬ (M.seq Fml).Faults c q) {a : (thrSig 𝔸 S).Act}
    {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X}
    (h : (M.seq Fml).Reaches c q (Tree.node a κ) q') :
    ∃ (k : S.Kind) (v : S.Arg k), a = ⟨.inl k, v⟩ ∧ M.step ⟨k, v⟩ q'.1.1 ≠ none :=
  proof_not_faults_seq_reaches hnf h

end ThrNode

section SeqAt

variable {X : Type u} [Nominal 𝔸 X] {c : Tree (thrSig 𝔸 S).R X} {P : Set (LPart 𝔸 W Fml)}

theorem SeqAt.mono {P' : Set (LPart 𝔸 W Fml)} (h : M.SeqAt c P) (hP : P' ⊆ P) : M.SeqAt c P' :=
  fun p hp => h p (hP hp)

/-- A tree with a triple in the sequential machine reaches no thread node. -/
theorem Triple.seqAt {Q : Set (X × LPart 𝔸 W Fml)} (h : (M.seq Fml).Triple c P Q) :
    M.SeqAt c P :=
  fun p hp g q hj => (h p hp g q hj).1

/-- A tree with `Ψ_ro` in the sequential machine reaches no thread node. -/
theorem Ro.seqAt (h : (M.seq Fml).Ro c P) : M.SeqAt c P :=
  fun p hp g q hj => (h p hp g q hj).1

/-- A tree with `Ψ_det` in the sequential machine reaches no thread node. -/
theorem Det.seqAt (h : (M.seq Fml).Det c P) : M.SeqAt c P :=
  fun p hp g q hj => (h p hp g q hj).1

/-- A tree with `Ψ_nb` in the sequential machine reaches no thread node. -/
theorem Nb.seqAt {D₀ : Finset 𝔸} (h : (M.seq Fml).Nb D₀ c P) : M.SeqAt c P :=
  fun p hp g q hj => (h p hp g q hj).1

/-- A tree that is valid in the sequential machine reaches no thread node. -/
theorem Holds.seqAt {md : Mode} {ε : Fx} {D₀ : Finset 𝔸} {Q : Set (X × LPart 𝔸 W Fml)}
    (h : (M.seq Fml).Holds md ε D₀ c P Q) : M.SeqAt c P :=
  h.triple.seqAt

/-- From `P`, a run in a frame reaches only actions of the model, which do not fault. -/
theorem SeqAt.reaches (h : M.SeqAt c P) {p g q q' : LPart 𝔸 W Fml} (hp : p ∈ P)
    (hj : Join p g q) {a : (thrSig 𝔸 S).Act} {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X}
    (hr : (M.seq Fml).Reaches c q (Tree.node a κ) q') :
    ∃ (k : S.Kind) (v : S.Arg k), a = ⟨.inl k, v⟩ ∧ M.step ⟨k, v⟩ q'.1.1 ≠ none :=
  not_faults_seq_reaches (h p hp g q hj) hr

end SeqAt

section Runs

variable {X : Type u} [Nominal 𝔸 X]

/-- A step of the model, with names apart from the tokens, is a step of the sequential machine. -/
theorem Step.seq {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸} (h : M.Step c w B c' w')
    {τ : Tok 𝔸 Fml} (hB : Disjoint B (supp τ)) (o : Obs) :
    (M.seq Fml).Step (Tree.thr c) ((w, τ), o) B (Tree.thr c') ((w', τ), o) :=
  Step.proof_seq h hB o

/-- A step of the sequential machine from a tree of the model is a step of the model.  It keeps
the tokens, and its names are apart from them. -/
theorem seq_step_thr {c : Tree S.R X} {q q' : LPart 𝔸 W Fml} {B : Finset 𝔸}
    {t : Tree (thrSig 𝔸 S).R X} (h : (M.seq Fml).Step (Tree.thr c) q B t q') :
    ∃ c' w', t = Tree.thr c' ∧ q' = ((w', q.1.2), q.2) ∧ M.Step c q.1.1 B c' w' ∧
      Disjoint B (supp q.1.2) :=
  proof_seq_step_thr h

/-- A step of the model can be taken with names apart from any finite set. -/
theorem Step.fresh (hE : M.Equivariant) {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (h : M.Step c w B c' w') (D : Finset 𝔸) :
    ∃ ρ : FinPerm 𝔸, M.Step c w (B.map ρ.toEmbedding) (ρ • c') (ρ • w') ∧
      Disjoint (B.map ρ.toEmbedding) D :=
  Step.proof_fresh hE h D

/-- A run of the sequential machine from a tree of the model is a run of the model. -/
theorem seq_reaches_thr {c : Tree S.R X} {q q' : LPart 𝔸 W Fml} {t : Tree (thrSig 𝔸 S).R X}
    (h : (M.seq Fml).Reaches (Tree.thr c) q t q') :
    ∃ c' w', t = Tree.thr c' ∧ q' = ((w', q.1.2), q.2) ∧ M.Reaches c q.1.1 c' w' :=
  proof_seq_reaches_thr h

/-- A run of the model is a run of the sequential machine, after a change of names. -/
theorem Reaches.seq (hE : M.Equivariant) {c c' : Tree S.R X} {w w' : W}
    (h : M.Reaches c w c' w') (τ : Tok 𝔸 Fml) (o : Obs) :
    ∃ π : FinPerm 𝔸,
      (M.seq Fml).Reaches (Tree.thr c) ((w, τ), o) (Tree.thr (π • c')) ((π • w', τ), o) :=
  Reaches.proof_seq hE h τ o

/-- A fault in the sequential machine, of a tree of the model, is a fault of the model. -/
theorem seq_faults_thr {c : Tree S.R X} {q : LPart 𝔸 W Fml}
    (h : (M.seq Fml).Faults (Tree.thr c) q) : M.Faults c q.1.1 :=
  proof_seq_faults_thr h

/-- A fault of the model is a fault in the sequential machine, with any tokens. -/
theorem Faults.seq (hE : M.Equivariant) {c : Tree S.R X} {w : W} (h : M.Faults c w)
    (τ : Tok 𝔸 Fml) (o : Obs) : (M.seq Fml).Faults (Tree.thr c) ((w, τ), o) :=
  Faults.proof_seq hE h τ o

theorem seq_faults_thr_iff (hE : M.Equivariant) {c : Tree S.R X} {w : W} {τ : Tok 𝔸 Fml}
    {o : Obs} : (M.seq Fml).Faults (Tree.thr c) ((w, τ), o) ↔ M.Faults c w :=
  ⟨seq_faults_thr, fun h => h.seq hE τ o⟩

/-- A blocked run in the sequential machine, of a tree of the model, is one of the model. -/
theorem seq_blocked_thr {c : Tree S.R X} {q : LPart 𝔸 W Fml}
    (h : (M.seq Fml).Blocked (Tree.thr c) q) : M.Blocked c q.1.1 :=
  proof_seq_blocked_thr h

/-- A blocked run of the model is one in the sequential machine, with any tokens. -/
theorem Blocked.seq (hE : M.Equivariant) {c : Tree S.R X} {w : W} (h : M.Blocked c w)
    (τ : Tok 𝔸 Fml) (o : Obs) : (M.seq Fml).Blocked (Tree.thr c) ((w, τ), o) :=
  Blocked.proof_seq hE h τ o

theorem seq_blocked_thr_iff (hE : M.Equivariant) {c : Tree S.R X} {w : W} {τ : Tok 𝔸 Fml}
    {o : Obs} : (M.seq Fml).Blocked (Tree.thr c) ((w, τ), o) ↔ M.Blocked c w :=
  ⟨seq_blocked_thr, fun h => h.seq hE τ o⟩

/-- A run that diverges in the sequential machine, of a tree of the model, diverges in the
model. -/
theorem seq_diverges_thr {c : Tree S.R X} {q : LPart 𝔸 W Fml}
    (h : (M.seq Fml).Diverges (Tree.thr c) q) : M.Diverges c q.1.1 :=
  proof_seq_diverges_thr h

/-- A run of the model that diverges does so in the sequential machine, with any tokens. -/
theorem Diverges.seq (hE : M.Equivariant) {c : Tree S.R X} {w : W} (h : M.Diverges c w)
    (τ : Tok 𝔸 Fml) (o : Obs) : (M.seq Fml).Diverges (Tree.thr c) ((w, τ), o) :=
  Diverges.proof_seq hE h τ o

theorem seq_diverges_thr_iff (hE : M.Equivariant) {c : Tree S.R X} {w : W} {τ : Tok 𝔸 Fml}
    {o : Obs} : (M.seq Fml).Diverges (Tree.thr c) ((w, τ), o) ↔ M.Diverges c w :=
  ⟨seq_diverges_thr, fun h => h.seq hE τ o⟩

/-- A run that exits in the sequential machine, of a tree of the model, is a run of the model.
It keeps the tokens, and its names are apart from them. -/
theorem seq_exits_thr {c : Tree S.R X} {q q' : LPart 𝔸 W Fml} {B : Finset 𝔸} {x : X}
    (h : (M.seq Fml).Exits (Tree.thr c) q B x q') :
    ∃ w', q' = ((w', q.1.2), q.2) ∧ M.Exits c q.1.1 B x w' ∧ Disjoint B (supp q.1.2) :=
  proof_seq_exits_thr h

/-- A run of the model that exits, with names apart from the tokens, is a run of the sequential
machine. -/
theorem Exits.seq {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X} (h : M.Exits c w B x w')
    {τ : Tok 𝔸 Fml} (hB : Disjoint B (supp τ)) (o : Obs) :
    (M.seq Fml).Exits (Tree.thr c) ((w, τ), o) B x ((w', τ), o) :=
  Exits.proof_seq h hB o

/-- The runs that exit, in the sequential machine, of a tree of the model: those of the model
with names apart from the tokens, with the tokens carried along. -/
theorem seq_exits_thr_iff {c : Tree S.R X} {w : W} {τ : Tok 𝔸 Fml} {o : Obs}
    {q' : LPart 𝔸 W Fml} {B : Finset 𝔸} {x : X} :
    (M.seq Fml).Exits (Tree.thr c) ((w, τ), o) B x q' ↔
      ∃ w', q' = ((w', τ), o) ∧ M.Exits c w B x w' ∧ Disjoint B (supp τ) :=
  ⟨seq_exits_thr, fun ⟨_, e, h, hB⟩ => e ▸ h.seq hB o⟩

/-- An outcome in the sequential machine, of a tree of the model, is an outcome of the model
with the tokens. -/
theorem seq_exitsTo_thr {c : Tree S.R X} {q : LPart 𝔸 W Fml} {r : Res 𝔸 (X × LPart 𝔸 W Fml)}
    (h : (M.seq Fml).ExitsTo (Tree.thr c) q r) : r ∈ seqSet q {r₀ | M.ExitsTo c q.1.1 r₀} :=
  proof_seq_exitsTo_thr h

/-- An outcome of the model, with the tokens, is an outcome in the sequential machine. -/
theorem ExitsTo.seq (hE : M.Equivariant) {c : Tree S.R X} {q : LPart 𝔸 W Fml}
    {r : Res 𝔸 (X × LPart 𝔸 W Fml)} (h : r ∈ seqSet q {r₀ | M.ExitsTo c q.1.1 r₀}) :
    (M.seq Fml).ExitsTo (Tree.thr c) q r :=
  ExitsTo.proof_seq hE h

theorem seq_exitsTo_thr_iff (hE : M.Equivariant) {c : Tree S.R X} {q : LPart 𝔸 W Fml}
    {r : Res 𝔸 (X × LPart 𝔸 W Fml)} :
    (M.seq Fml).ExitsTo (Tree.thr c) q r ↔ r ∈ seqSet q {r₀ | M.ExitsTo c q.1.1 r₀} :=
  ⟨seq_exitsTo_thr, ExitsTo.seq hE⟩

/-- An outcome of the model, as a representative apart from the tokens, is an outcome in the
sequential machine with the tokens. -/
theorem ExitsTo.seq_mk (hE : M.Equivariant) {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsTo c w (Res.mk B (x, w'))) {τ : Tok 𝔸 Fml} (hB : Disjoint B (supp τ)) (o : Obs) :
    (M.seq Fml).ExitsTo (Tree.thr c) ((w, τ), o) (Res.mk B (x, ((w', τ), o))) :=
  ExitsTo.proof_seq_mk hE h hB o

/-- `out` of a tree of the model in the sequential machine is `out` in the model, with the
tokens. -/
theorem out_seq (hE : M.Equivariant) (c : Tree S.R X) (q : LPart 𝔸 W Fml) :
    (M.seq Fml).out (Tree.thr c) q = (M.out c q.1.1).map (seqOut q) :=
  proof_out_seq hE c q

end Runs

/-! ## The transfer of validity -/

section Transfer

variable {X : Type u} [Nominal 𝔸 X]

/-- An outcome of a tree with a triple has a representative as in the triple, with names apart
from any finite set. -/
theorem Triple.exits_rep {c : Tree S.R X} {P : Set W} {Q : Set (X × W)} (hT : M.Triple c P Q)
    {h g w w' : W} (hh : h ∈ P) (hj : Join h g w) {B : Finset 𝔸} {x : X}
    (hex : M.Exits c w B x w') (D : Finset 𝔸) :
    ∃ B₁ x₁ h' w₁, Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) ∧ Disjoint B₁ (supp g) ∧ Avoids B₁ Q ∧
      Join h' g w₁ ∧ (x₁, h') ∈ Q ∧ Disjoint B₁ D :=
  Triple.proof_exits_rep hT hh hj hex D

/-- A triple of the model is a triple in the sequential machine, with no token. -/
theorem Triple.seq {c : Tree S.R X} {P : Set W} {Q : Set (X × W)} (hT : M.Triple c P Q) :
    (M.seq Fml).Triple (Tree.thr c) (liftS P) (liftQ Q) :=
  Triple.proof_seq hT

/-- A total triple of the model is a total triple in the sequential machine. -/
theorem TripleTotal.seq {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    (hT : M.TripleTotal c P Q) : (M.seq Fml).TripleTotal (Tree.thr c) (liftS P) (liftQ Q) :=
  TripleTotal.proof_seq hT

/-- A triple of the model, in a mode, is one in the sequential machine. -/
theorem TripleM.seq {md : Mode} {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    (hT : M.TripleM md c P Q) : (M.seq Fml).TripleM md (Tree.thr c) (liftS P) (liftQ Q) := by
  cases md with
  | part => exact Triple.seq hT
  | tot => exact TripleTotal.seq hT

/-- `Ψ_ro` of the model is `Ψ_ro` in the sequential machine. -/
theorem Ro.seq (hE : M.Equivariant) {c : Tree S.R X} {P : Set W} (h : M.Ro c P) :
    (M.seq Fml).Ro (Tree.thr c) (liftS P) :=
  Ro.proof_seq hE h

/-- `Ψ_det` of the model is `Ψ_det` in the sequential machine. -/
theorem Det.seq (hE : M.Equivariant) {c : Tree S.R X} {P : Set W} (h : M.Det c P) :
    (M.seq Fml).Det (Tree.thr c) (liftS P) :=
  Det.proof_seq hE h

/-- `Ψ_nb` of the model is `Ψ_nb` in the sequential machine. -/
theorem Nb.seq (hE : M.Equivariant) {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W}
    (h : M.Nb D₀ c P) : (M.seq Fml).Nb D₀ (Tree.thr c) (liftS P) :=
  Nb.proof_seq hE h

/-- What is valid in the model is valid in the sequential machine, with no token. -/
theorem Holds.seq (hE : M.Equivariant) {md : Mode} {ε : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X}
    {P : Set W} {Q : Set (X × W)} (h : M.Holds md ε D₀ c P Q) :
    (M.seq Fml).Holds md ε D₀ (Tree.thr c) (liftS P) (liftQ Q) :=
  ⟨h.1.seq, fun e => (h.2.1 e).seq hE, fun e => (h.2.2.1 e).seq hE, fun e => (h.2.2.2 e).seq hE⟩

/-- Two trees that agree in the model agree in the sequential machine. -/
theorem Agree.seq (hE : M.Equivariant) {c c' : Tree S.R X} {P : Set W} (h : M.Agree c c' P) :
    (M.seq Fml).Agree (Tree.thr c) (Tree.thr c') (liftS P) := by
  rintro p ⟨hp, -, -⟩ g q hj
  rw [out_seq hE, out_seq hE, h p.1.1 hp g.1.1 q.1.1 hj.1.1]

/-- A tree with a triple in the model reaches no thread node, as a thread tree. -/
theorem Triple.seqAt_thr {c : Tree S.R X} {P : Set W} {Q : Set (X × W)} (hT : M.Triple c P Q) :
    M.SeqAt (Tree.thr c) (liftS P : Set (LPart 𝔸 W Fml)) :=
  (hT.seq (Fml := Fml)).seqAt

end Transfer

/-! ## Locality -/

section Local

variable {k : S.Kind} {v : S.Arg k}

/-- An action of the model that may inhale is one in the sequential machine. -/
theorem PersAct.seq (ha : M.PersAct ⟨k, v⟩) :
    (M.seq Fml).PersAct (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) :=
  PersAct.proof_seq ha

/-- A local action of the model is local in the sequential machine. -/
theorem LocalAct.seq (ha : M.LocalAct ⟨k, v⟩) :
    (M.seq Fml).LocalAct (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) :=
  LocalAct.proof_seq ha

/-- A thread node is local in the sequential machine: it faults from every part, and an
action is asked to be local only from the parts on which it does not fault. -/
theorem seq_localAct_thrNode (k : ThrKind.{u}) (v : ThrKind.Arg 𝔸 k) :
    (M.seq Fml).LocalAct (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) :=
  proof_seq_localAct_thrNode k v

/-- A thread node may inhale, in the sequential machine: it faults. -/
theorem seq_persAct_thrNode (k : ThrKind.{u}) (v : ThrKind.Arg 𝔸 k) :
    (M.seq Fml).PersAct (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) :=
  proof_seq_persAct_thrNode k v

/-- If every action of the model may inhale, so does every action of the sequential machine. -/
theorem seq_persAct (h : ∀ a, M.PersAct a) (a : (thrSig 𝔸 S).Act) : (M.seq Fml).PersAct a :=
  proof_seq_persAct h a

/-- If every action of the model is local, so is every action of the sequential machine. -/
theorem seq_localAct (h : ∀ a, M.LocalAct a) (a : (thrSig 𝔸 S).Act) : (M.seq Fml).LocalAct a :=
  proof_seq_localAct h a

end Local

end Machine

end SSA
