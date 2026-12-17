module

public import Silmaril.SSA.LoopConversion.HeapCoverage.Thms
public import Silmaril.SSA.LocalDivergence.Runs.Observer.Joined.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Contact.Order.Thms

/-! Composition of supported computations in Neel Krishnaswami's SC order on runs.
The intermediate types can contain nominal values that are not label parameters. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Pool Designated.SC.Std
open scoped ProdAlg
noncomputable section

variable {A X Y Z V : Type} [DecidableEq A] [Infinite A]
  [Nominal A X] [Nominal A Y] [Nominal A Z] [Nominal A V]

abbrev State (A : Type) [DecidableEq A] [Infinite A] := Part A (Heap A) (thr A).Fml
abbrev Post (A : Type) [DecidableEq A] [Infinite A] (X : Type) := Finset A →o Set (X × State A)

def known (J : Set (X × State A)) : Post A X :=
  ⟨Machine.namesPost J, fun _ _ sub _ mem => ⟨mem.1, mem.2.trans sub⟩⟩

def branch (V : Type) (J : Post A X) : Post A (V ⊕ X) :=
  ⟨fun D => sumPost Set.univ (J D), by
    rintro D U sub ⟨_ | _, _⟩ h
    · trivial
    exact J.monotone sub h⟩

def anyPost (A : Type) [DecidableEq A] [Infinite A] (X : Type) : Post A X :=
  ⟨fun _ => Set.univ, fun _ _ _ => subset_rfl⟩

structure Arrow (s : Finset A) (P : Post A X) (Q : Post A Y) where
  run : X → (thr A).Tr Y
  sup : FunSupports (↑s : Set A) run
  safe : ∀ D x p, s ⊆ D → Supports (↑D : Set A) (Tree.ret x : (thr A).Tr X) → (x, p) ∈ P D →
    (model A).Mt.SafeDRev (thr A).sem Q (fun _ => ∅) D (run x) p

namespace Arrow
variable {s D : Finset A} {P : Post A X} {Q : Post A Y} {R : Post A Z} {T : Post A V}

def seq (a : Arrow s P Q) (b : Arrow s Q R) : Arrow s P R :=
  ⟨fun x => Tree.bind (a.run x) b.run, support_bind a.sup b.sup, fun D x p sub hx h =>
    SafeDRev.bind b.sup sub (a.safe D x p sub hx h) (fun U y q i => b.safe U y q (sub.trans i))⟩

def ident (s : Finset A) (P : Post A X) : Arrow s P P :=
  ⟨Tree.ret, fun π _ x => Tree.smul_ret π x, fun _ _ _ _ h j => safeD_retRev h j⟩

def edge (a : Arrow s P Q) : Arrow s (branch V P) (branch V Q) :=
  ⟨hat a.run, by
    rintro π hp (y|x)
    · exact Tree.smul_ret π _
    exact support_bind a.sup (fun ρ _ v => Tree.smul_ret ρ (Sum.inr v : V ⊕ Y)) π hp x, by
    rintro D (x|x) p sub hx h
    · exact safeD_retRev (supports_ret_inl.mpr (supports_ret_inl.mp hx)) trivial
    exact SafeDRev.bind (sd := s) (fun π _ y => Tree.smul_ret π _) sub
      (a.safe D x p sub (supports_ret_inr.mp hx) h)
      (fun _ _ _ _ hy mem => safeD_retRev (supports_ret_inr.mpr hy) mem)⟩

def loop (a : Arrow s P (branch Y P)) : Arrow s P (anyPost A Y) :=
  ⟨Tree.dagger a.run, a.sup.dagger, fun _ _ _ hs hx mem => SafeDRev.dagger a.sup a.safe hs hx mem⟩

def Below (a b : Arrow s P Q) : Prop :=
  ∀ D x p, s ⊆ D → Supports (↑D : Set A) (Tree.ret x : (thr A).Tr X) → (x, p) ∈ P D →
    LeRet (model A).Mt (thr A).sem D (a.run x) (b.run x) p

theorem valid (a : Arrow s P Q) {x : X} {p : State A}
    (sub : s ⊆ D) (hx : Supports (↑D : Set A) (Tree.ret x : (thr A).Tr X)) (h : (x, p) ∈ P D) :
    ValidRuns (model A).Mt (thr A).sem (fun _ => Set.univ) (fun _ => ∅) D (a.run x) p :=
  ((a.safe D x p sub hx h).conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)).validRuns
    (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)

theorem Below.trans {a b c : Arrow s P Q} (f : Below a b) (g : Below b c) : Below a c :=
  fun D x p h hx mem => (f D x p h hx mem).trans (g D x p h hx mem)

theorem Below.pre (a : Arrow s P Q) {b c : Arrow s Q R} (f : Below b c) : Below (a.seq b) (a.seq c) :=
  fun D x p sub hx mem => LeR.bind_right Heap.w1 (Designated.Ref.Model.mt_persAct Std.localActD16 Heap.w1)
    mt_equivariant mt_noInvent (thr A).sem_smul
    (fun _ _ h => Q.monotone h) (fun _ _ _ => subset_rfl) b.sup c.sup sub (a.safe D x p sub hx mem)
    (fun U y q i => f U y q (sub.trans i))

theorem Below.post {a b : Arrow s P Q} (f : Below a b) (c : Arrow s Q R) : Below (a.seq c) (b.seq c) :=
  fun D x p sub hx mem => LeRet.bind_left Heap.w1 (Designated.Ref.Model.mt_persAct Std.localActD16 Heap.w1)
    mt_equivariant mt_noInvent (thr A).sem_smul
    c.sup sub (f D x p sub hx mem) ((a.seq c).valid sub hx mem) ((b.seq c).valid sub hx mem)

theorem Below.feedback {a b : Arrow s P (branch Y P)} (le : Below a b) : Below a.loop b.loop :=
  fun _ _ _ sub hx mem => LeRet.dagger Heap.w1 (Designated.Ref.Model.mt_persAct Std.localActD16 Heap.w1)
    mt_equivariant mt_noInvent (thr A).sem_smul
    (fun _ _ h => P.monotone h) a.sup b.sup a.safe b.safe le sub hx mem

theorem ext {a b : Arrow s P Q} (h : a.run = b.run) : a = b := by
  cases a; cases b; cases h; rfl

theorem assoc (a : Arrow s P Q) (b : Arrow s Q R) (c : Arrow s R T) :
    (a.seq b).seq c = a.seq (b.seq c) :=
  ext (funext fun x => Tree.bind_assoc (a.run x) _ _)

theorem ident_seq (a : Arrow s P Q) : (ident s P).seq a = a :=
  ext (funext fun _ => Tree.ret_bind _ _)

theorem edge_seq (a : Arrow s P Q) (b : Arrow s Q R) : (a.seq b).edge (V := V) = a.edge.seq b.edge := by
  apply ext
  funext z
  cases z <;> simp only [edge, seq, hat, Sum.elim_inl, Sum.elim_inr, Tree.bind_assoc, Tree.ret_bind]

theorem roll (a : Arrow s P Q) (b : Arrow s Q (branch V P)) :
    (a.seq b).loop = a.seq (b.seq a.edge).loop :=
  ext (funext (LoopConversion.slide a.run b.run))


theorem Below.tag {a b : Arrow s P Q} (f : Below a b) : Below (a.edge (V := V)) b.edge := by
  rintro D (y|x) p sub h mem
  · exact LeR.refl (a.edge.valid sub h mem)
  exact LeRet.bind_left Heap.w1 (Designated.Ref.Model.mt_persAct Std.localActD16 Heap.w1)
    mt_equivariant mt_noInvent (thr A).sem_smul (fun π _ y => Tree.smul_ret π (Sum.inr y : V ⊕ Y)) sub
    (f D x p sub (supports_ret_inr.mp h) mem) (a.edge.valid sub h mem) (b.edge.valid sub h mem)

/-- The saved state has a pure projection onto the converted parameter. -/
def projection (f : Z → Y) (hs : FunSupports (↑s : Set A) f)
    (mem : ∀ D z p, (z, p) ∈ R D → (f z, p) ∈ Q D) : Arrow s R Q :=
  ⟨fun z => Tree.ret (f z), fun π fix z => by rw [Tree.smul_ret, hs π fix z], by
    intro D z p sub hz h
    refine safeD_retRev ?_ (mem _ _ _ h)
    intro π hπ
    rw [Tree.smul_ret, hs π (fun i m => hπ i (sub m)), supp_supports z π
      (fun i m => hπ i (SSA.Ref.supp_of_supports_ret hz m))]⟩

variable (f : Z → Y) (hs : FunSupports (↑s : Set A) f)
  (mem : ∀ D z p, (z, p) ∈ R D → (f z, p) ∈ Q D)
  (a : Arrow s P R) (r : Arrow s R P) (h : Arrow s P Q)
  (c : Arrow s P (branch V P)) (d : Arrow s Q (branch V Q))

include hs mem in
private theorem uniform (b : Arrow s R (branch V R)) :
    Pool.UnifHypRev (model A).Mt (thr A).sem R Q s b.run d.run f :=
  ⟨Heap.w1, Designated.Ref.Model.mt_persAct Std.localActD16 Heap.w1, mt_equivariant, mt_noInvent,
    (thr A).sem_smul, fun _ _ u => R.monotone u, fun _ _ u => Q.monotone u,
    b.sup, d.sup, hs, b.safe, d.safe, mem⟩

private theorem edge_projection :
    ((projection f hs mem).edge (V := V)).run = Tree.rmap f := by
  funext y
  cases y with
  | inl _ => rfl
  | inr _ => exact Tree.ret_bind _ _

/-- Instrument both sides of a semantic round comparison with a save and an undo.
The reexecution need only include the chosen outcome. -/
theorem forward
    (undo : Below (a.seq r) (ident s P))
    (project : Below h (a.seq (projection f hs mem)))
    (possible : Below (projection f hs mem) (r.seq h))
    (square : Below (h.seq d) (c.seq h.edge)) :
    Below (h.seq d.loop) c.loop := by
  let k := projection f hs mem
  let b := (r.seq c).seq a.edge
  have round : Below (k.seq d) (b.seq k.edge) := by
    have step := (possible.post d)
    rw [assoc] at step
    have next := step.trans (square.pre r)
    rw [← assoc r c] at next
    have side := (project.tag (V := V)).pre (r.seq c)
    rw [edge_seq, ← assoc] at side
    exact next.trans side
  have H := uniform f hs mem d b
  have map : (k.edge (V := V)).run = Tree.rmap f := edge_projection f hs mem
  have unif : Below (k.seq d.loop) b.loop := by
    intro D z p sub hz m
    change LeRet _ _ _ (Tree.bind (Tree.ret (f z)) _) _ _
    rw [Tree.ret_bind]
    refine LeRet.unif' H ?_ sub hz m
    intro U y q i known adm
    have atEntry := round U y q i known adm
    change LeRet _ _ _ (Tree.bind (Tree.ret (f y)) d.run) (Tree.bind _ k.edge.run) _ at atEntry
    rwa [Tree.ret_bind, map] at atEntry
  have compare := (project.post d.loop)
  rw [assoc] at compare
  have old := (undo.post c).feedback
  rw [ident_seq, assoc, roll] at old
  exact (compare.trans (unif.pre a)).trans old

/-- For reverse simulation, exclude recurring contact at the
auxiliary backedge using names or absence of live children. -/
theorem backward {R₀ : Set (Z × State A)}
    (adm : ∀ D z p, (z, p) ∈ known R₀ D → (f z, p) ∈ Q D)
    (save : Arrow s P (known R₀)) (restore : Arrow s (known R₀) P)
    (stable : ∀ π : FinPerm A, (∀ i ∈ s, π i = i) → ∀ z p,
      (z, p) ∈ R₀ → (π • z, π • p) ∈ R₀)
    (guard : KeepsNames s R₀ f ∨ ∀ x, Pool.UniformSwap.Joined ∅ (((restore.seq c).seq save.edge).run x))
    (undo : Below (ident s P) (save.seq restore))
    (project : Below (save.seq (projection f hs adm)) h)
    (certain : Below (restore.seq h) (projection f hs adm))
    (square : Below (c.seq h.edge) (h.seq d)) :
    Below c.loop (h.seq d.loop) := by
  let k := projection f hs adm
  let b := (restore.seq c).seq save.edge
  have round : Below (b.seq k.edge) (k.seq d) := by
    have side := (project.tag (V := V)).pre (restore.seq c)
    rw [edge_seq, ← assoc, assoc restore c h.edge] at side
    have step := certain.post d
    rw [assoc] at step
    exact side.trans ((square.pre restore).trans step)
  have H := uniform f hs adm d b
  have map : (k.edge (V := V)).run = Tree.rmap f := edge_projection f hs adm
  have unif : Below b.loop (k.seq d.loop) := by
    intro D z p sub hz m
    change LeRet _ _ _ _ (Tree.bind (Tree.ret (f z)) _) _
    rw [Tree.ret_bind]
    have no : ¬ Pool.UniformSwap.Contact.Recurs (model A).Mt (thr A).sem R₀ s b.run f := by
      rcases guard with names | joined
      · exact Pool.UniformSwap.Contact.not_recurs_of_keepsNames names
      exact (Pool.UniformSwap.JoinedBatches.of_joined R₀ joined).not_recurs
    refine Pool.UniformSwap.Contact.leRet H stable ?_ (finiteBranching _) no sub hz m
    intro U y q i hy hyq
    have atEntry := round U y q i hy hyq
    change LeRet _ _ _ (Tree.bind _ k.edge.run) (Tree.bind (Tree.ret (f y)) d.run) _ at atEntry
    rwa [Tree.ret_bind, map] at atEntry
  have old := (undo.post c).feedback
  rw [ident_seq, assoc, roll] at old
  have compare := project.post d.loop
  rw [assoc] at compare
  exact old.trans ((unif.pre save).trans compare)

end Arrow
end
end SSA.LoopConversion.SilentTransfer.Proofs
