module

public import Silmaril.SSA.MemoryDialects.Typed.Defs
public import Silmaril.SSA.Krishnaswami.Conc.Closed.Thms
import Silmaril.Proofs.SSA.MemoryDialects.Typed.Replay
import Silmaril.Proofs.SSA.MemoryDialects.Typed.Ladder

public section
namespace Silmaril.Proofs.SSA.MemoryDialects.Typed

open _root_.SSA _root_.SSA.Nom
open Silmaril.SSA.MemoryDialects Silmaril.SSA.MemoryDialects.Typed

variable {X : Type} [Nominal Nat X] {σ σ' : State X} {h h' : Store}
  {aux : Nat → Bool} {s s' : World Slot} {e : Event Slot} {es : List (Event Slot)}

open _root_.SSA.Ref
open scoped Pointwise SSA.ProdAlg

theorem transfer {Pre : Set Store} {Q : Set (X × Store)}
    (tr : I.M.withSched.Triple (SSA.run σ) Pre Q) (pre : h ∈ Pre) : Sound σ h Q := by
  intro g w aux s es σ' w' s' b p frame eq log obs free
  have path := (Observations.completed_of_safe (M := scObs s) free).mp (to_full obs)
  obtain ⟨noFault, post⟩ := tr h pre g w frame
  have noPool : ¬ I.M.PoolFaults σ w :=
    fun bad => noFault (Machine.faults_of_poolFaults
      (Machine.withGhost_equivariant SSA.Std.equivariant) bad)
  obtain ⟨heap, replies, reaches, exits⟩ := replay log eq path noPool
  exact ⟨heap, replies, reaches, fun bad => noPool ⟨_, _, reaches, bad⟩,
    fun x done => Machine.exits_of_poolExits (exits x done),
    fun x done => post _ _ _ (Machine.exits_of_poolExits (exits x done))⟩

variable {Γ : Ctx SSA.Std.sig} {l k : SSA.Std.sig.LTy} {L : LTyR T.parts Γ l}
  {γ : I.env Γ}

private theorem at_entry {c : T.Tr (I.lab l)} {D : Finset Nat}
    (incl : supp h ⊆ D) (hs : SafeAt L γ D c (mainPart h)) :
    Sound (St.init (SSA.Tree.forget c)) h (Machine.plus (postD L γ (Obs.obs ⊤ ∅))) := by
  refine transfer (Pre := {h}) ?_ rfl
  apply I.mt_sub.withSched.triple
  refine Machine.run_triple_safeT (tot := False) (sem := T.sem) (lvl := T.lvl)
    (Model.mt_equivariant SSA.Std.equivariant) SSA.Heap.w1 (supports_postD L γ _) ?_
  rintro _ rfl
  exact ⟨D, incl, (Machine.SafeD.safeT (fun f => f) T.lvl hs ⊤ ∅).conseq
    (fun _ _ _ hy => ⟨hy, False.elim⟩) fun _ _ => subset_rfl⟩

theorem valid_region {P : CAssn T Γ} {r : CTm T Γ l .reg}
    (valid : CValidReg L r P) (pre : mainPart h ∈ P.sat γ) :
    Sound (St.init (SSA.Tree.forget (r.den γ))) h (Machine.plus (postD L γ (Obs.obs ⊤ ∅))) := by
  let D := supp h ∪ (supp (𝔸 := Nat) γ ∪ supp (𝔸 := Nat) (mainPart h).1)
  apply at_entry (D := D) Finset.subset_union_left
  exact valid γ _ pre D (Finset.subset_union_left.trans Finset.subset_union_right)
    (Finset.subset_union_right.trans Finset.subset_union_right)

theorem valid_label {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} {a : I.lab k}
    (valid : CValidLab L t M) (pre : mainPart h ∈ M.at γ a) :
    Sound (St.init (SSA.Tree.forget (t.den γ a))) h (Machine.plus (postD L γ (Obs.obs ⊤ ∅))) := by
  let D := supp h ∪ ((supp (𝔸 := Nat) γ ∪ supp (𝔸 := Nat) a) ∪ supp (𝔸 := Nat) (mainPart h).1)
  apply at_entry (D := D) Finset.subset_union_left
  exact valid γ a _ pre D (Finset.subset_union_left.trans Finset.subset_union_right)
    (Finset.subset_union_right.trans Finset.subset_union_right)

theorem valid_total {A : SSA.Std.sig.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
    {r : CTm T [] (.arr A) .reg}
    (valid : CValidRegT (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P)
    (pre : mainPart h ∈ P.sat (PUnit.unit : I.env [])) :
    let init := St.init (SSA.Tree.forget (r.den (PUnit.unit : I.env [])))
    Sound init h (Machine.plus (exitPostT Q)) ∧
      ∀ g w, SepAlg.Join h g w → ¬ I.M.PoolDiverges init w ∧ ¬ I.M.PoolDeadlocks init w := by
  have tr := I.mt_sub.withSched.tripleTotal
    (valid.run_tripleTotal SSA.Std.equivariant SSA.Heap.w1 (Pre := {h}) (by
      rintro _ rfl
      exact pre))
  refine ⟨transfer tr.1 rfl, fun g w frame => ?_⟩
  obtain ⟨nd, nb⟩ := tr.2 h rfl g w frame
  have he : I.M.Equivariant := Machine.withGhost_equivariant SSA.Std.equivariant
  exact ⟨fun bad => nd (Machine.diverges_of_poolDiverges he bad),
    fun bad => nb (Machine.blocked_of_poolDeadlocks he bad)⟩

end Silmaril.Proofs.SSA.MemoryDialects.Typed
