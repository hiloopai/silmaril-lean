module

public import Silmaril.SSA.Krishnaswami.Thread.Obs.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Embed.Thms
public import Silmaril.SSA.Krishnaswami.Run.Holds.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Seq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The sequential machine (lab-assertions-threads.md 10.4)

The model, on the parts of the calculus.  An action of the model acts on the state and keeps the
tokens.  A thread node faults.

* `Machine.seqSet q O`: the outcomes `O` of an action from the state of `q`, with the tokens of `q`.  The
  private names are taken apart from the names of the tokens.  `mem_seqSet`, `of_mem_seqSet`,
  `seqSet_eq_empty`, `seqSet_smul`, `supp_seqSet_subset`.
* `Machine.seq M Fml`: the sequential machine.  `seq_step_inl`, `seq_step_inr`, `seq_step_act`.
* `seq_equivariant`, `seq_noInvent`: it is equivariant if the model is, and it invents no name if the
  model does not.
* `seq_faults_thrNode`: a thread node faults.  `not_faults_seq_reaches`: a tree that does not fault reaches
  only actions of the model, and they do not fault.
* `Machine.SeqAt c P`: from `P`, in any frame, `c` reaches no thread node and no fault.  `Triple.seqAt`,
  `Ro.seqAt`, `Det.seqAt`, `Nb.seqAt`, `Holds.seqAt`: each predicate in the sequential machine gives it.
* The runs of `Tree.thr c` from `((w, τ), o)` are the runs of `c` from `w`, with `τ` and `o` carried along.
  From the sequential machine to the model: `seq_step_thr`, `seq_reaches_thr`, `seq_faults_thr`,
  `seq_blocked_thr`, `seq_diverges_thr`, `seq_exits_thr`, `seq_exitsTo_thr`.  From the model, for names apart
  from the tokens: `Step.seq`, `Exits.seq`.  From an equivariant model, in which the names of a run can
  be changed: `Reaches.seq`, `Faults.seq`, `Blocked.seq`, `Diverges.seq`, `ExitsTo.seq`, `ExitsTo.seq_mk`.
* `seq_faults_thr_iff`, `seq_blocked_thr_iff`, `seq_diverges_thr_iff`, `seq_exits_thr_iff`,
  `seq_exitsTo_thr_iff`.  `out_seq`: `out` in the sequential machine is `seqOut` of `out` in the model.
* `Triple.seq`, `TripleTotal.seq`, `TripleM.seq`, `Ro.seq`, `Det.seq`, `Nb.seq`, `Holds.seq`, `Agree.seq`: what
  holds of `c` at `P` in the model holds of `Tree.thr c` at `liftS P` in the sequential machine.  The triple
  needs no hypothesis.  The others need that the model is equivariant.
* `PersAct.seq`, `LocalAct.seq`: a local action of the model is local in the sequential machine.
  `seq_localAct_thrNode`, `seq_persAct_thrNode`: so is a thread node, because it faults.  `seq_persAct`,
  `seq_localAct`: so every action is, if every action of the model is.

Lemmas here that belong elsewhere: `disjoint_map_of_fixes` and `Res.mk_lpart`, `Res.of_mk_lpart` (names),
`Tree.supports_of_thr`, `Tree.thr_eq_node` (`Thread/Embed.lean`), `Step.fresh` (`Run/Names.lean`),
`Triple.exits_rep` (`Run/Triple.lean`).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

/-! ## The machine -/

section Def

variable {Fml : Type u} [Nominal 𝔸 Fml] {A : Type u} [Nominal 𝔸 A]

/-- The outcomes `O` of an action from the state of `q`, with the tokens of `q`.  An outcome is taken
with private names apart from the names of the tokens. -/
def seqSet (q : LPart 𝔸 W Fml) (O : Set (Res 𝔸 (A × W))) : Set (Res 𝔸 (A × LPart 𝔸 W Fml)) :=
  {r | ∃ B b w', Res.mk B (b, w') ∈ O ∧ Disjoint B (supp q.1.2) ∧
    r = Res.mk B (b, ((w', q.1.2), q.2))}

end Def

/-- The sequential machine: the model on the parts of the calculus.  An action of the model acts
on the state and keeps the tokens.  A thread node faults. -/
def seq (M : Machine 𝔸 S W) (Fml : Type u) [Nominal 𝔸 Fml] :
    Machine 𝔸 (thrSig 𝔸 S) (LPart 𝔸 W Fml) where
  step a q :=
    match a with
    | ⟨.inl k, v⟩ => (M.step ⟨k, v⟩ q.1.1).map (seqSet q)
    | ⟨.inr _, _⟩ => none

variable {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml]

variable (M) in
/-- From `P`, in any frame, the thread tree `c` reaches no thread node and no fault: it does not
fault in the sequential machine. -/
def SeqAt {X : Type u} [Nominal 𝔸 X] (c : Tree (thrSig 𝔸 S).R X) (P : Set (LPart 𝔸 W Fml)) :
    Prop :=
  ∀ p ∈ P, ∀ g q, Join p g q → ¬ (M.seq Fml).Faults c q

/-! ## The runs of a tree of the model -/

section Runs

variable {X : Type u} [Nominal 𝔸 X]

/-- `out` of the model, with the tokens of `q`: `⊥` is kept, and an outcome is taken with the
tokens. -/
def seqOut (q : LPart 𝔸 W Fml) (Os : Set (Option (Res 𝔸 (X × W)))) :
    Set (Option (Res 𝔸 (X × LPart 𝔸 W Fml))) :=
  {r | (r = none ∧ none ∈ Os) ∨ ∃ r', r = some r' ∧ r' ∈ seqSet q {r₀ | some r₀ ∈ Os}}

end Runs

end Machine

end SSA
