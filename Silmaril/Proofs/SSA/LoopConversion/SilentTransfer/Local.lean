module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Arrow
public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Outcomes

/-! Compose terminating private heap computations and lift their order
to Neel Krishnaswami's pool tests with the actual thread and lock tokens. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Pool Designated.SC.Std
open scoped ProdAlg
noncomputable section

variable {A X Y Z : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y] [Nominal A Z]
  {s D : Finset A} {P : Set (X × State A)} {Q : Set (Y × State A)} {R : Set (Z × State A)}
  {x : X} {y : Y} {p : State A} {w v : Heap A}

structure LocalMap (s : Finset A) (P : Set (X × State A)) (Q : Set (Y × State A)) where
  run : X → (model A).T Y
  sup : FunSupports (↑s : Set A) run
  acts : ∀ x, Acts (StableAct (model A).Mt) (run x)
  all : ∀ {x p}, (x, p) ∈ P → Complete (run x) p.1
  post : ∀ {x p y v}, (x, p) ∈ P → Ex (run x) p.1 y v → (y, (v, p.2)) ∈ Q

namespace LocalMap

variable (a : LocalMap s P Q) (b : LocalMap s Q R)

theorem supported (sub : s ⊆ D) (hx : Supports (↑D : Set A) (Tree.ret x : (thr A).Tr X)) :
    Supports (↑D : Set A) (a.run x) :=
  (a.sup.apply x).mono (Finset.coe_subset.mpr (Finset.union_subset sub (SSA.Ref.supp_of_supports_ret hx)))

theorem hasExit (hx : (x, p) ∈ P) : ∃ y v, Ex (a.run x) p.1 y v := by
  obtain ⟨_, y, v, ex⟩ := exists_exit mt_noInvent (a.sup.apply x) (a.all hx).confined.2
    (fun ⟨_, _, l, _, _, _, bad⟩ => Store.bridge.i0 l _ bad) (a.all hx).ends
  rw [noNames (a.acts x) ex] at ex
  exact ⟨y, v, ex⟩

theorem compose_exit {z : Z} :
    Ex (Tree.bind (a.run x) b.run) w z v ↔ ∃ y u, Ex (a.run x) w y u ∧ Ex (b.run y) u z v :=
  bind_exit mt_equivariant (a.sup.apply x) b.sup (a.acts x) b.acts

def seq : LocalMap s P R where
  run x := Tree.bind (a.run x) b.run
  sup := support_bind a.sup b.sup
  acts x := (a.acts x).bind b.acts
  all {x p} h := by
    refine ⟨confined_bind mt_equivariant (a.sup.apply x) (a.all h).confined b.acts
      (fun _ _ e => (b.all (a.post h e)).confined.2), fun div => ?_⟩
    rcases (bind_div mt_equivariant (a.sup.apply x) b.sup (a.acts x)).mp div with bad|⟨_, _, e, bad⟩
    · exact (a.all h).ends bad
    exact (b.all (a.post h e)).ends bad
  post h e := by
    obtain ⟨_, _, u, v⟩ := (a.compose_exit b).mp e
    have out := b.post (a.post h u) v
    exact out

def pure (f : X → Y) (hs : FunSupports (↑s : Set A) f) (mem : ∀ x p, (x, p) ∈ P → (f x, p) ∈ Q) :
    LocalMap s P Q where
  run x := Tree.ret (f x)
  sup π hp x := by rw [Tree.smul_ret, hs π hp]
  acts _ := Acts.ret _ _
  all _ := .ret _ _
  post h e := by
    obtain ⟨_, rfl, rfl⟩ := (exits_ret_iff _).mp e
    exact mem _ _ h

def lift : Arrow s (known P) (known Q) where
  run x := Tree.thrF (a.run x)
  sup π hp x := by rw [Tree.smul_thrF, a.sup π hp]
  safe D x p sub hx m := by
    have sc := a.supported sub hx
    have hc := (a.all m.1).confined
    have hs : SafeRetRev (model A).Mt (thr A).sem D (Tree.thrF (a.run x)) p := safe Heap.w1 sc hc
    have he : (model A).Mt.EndsIn (fun _ => {z | (z.1, (z.2, p.2)) ∈ Q}) D
        (Tree.thrF (a.run x) : (thr A).Tr Y) p.1 := by
      intro U e v path
      rw [Tree.cut_thrF] at path
      obtain ⟨_, y, _, seg, tail⟩ := path.of_bind
      obtain ⟨rfl, rfl, _⟩ := tail.of_ret
      obtain ⟨B, ex⟩ := seg.exits_alone Heap.w1 (Designated.Ref.Model.mt_persAct Std.localActD16 Heap.w1) sc hc.2
      rw [noNames hc.1 ex] at ex
      exact ⟨y, rfl, a.post m.1 ex⟩
    refine ((hs.of_ends he).namesAt Heap.w1 m.2).conseq ?_ (fun _ _ h => h.1)
    rintro U ⟨y, v, t⟩ ⟨⟨_, ok, rfl⟩, hp⟩
    exact ⟨ok, hp⟩

theorem lift_seq : (a.seq b).lift = a.lift.seq b.lift :=
  Arrow.ext (funext fun x => Tree.thrF_bind (a.run x) b.run)

theorem below (b : LocalMap s P Q)
    (incl : ∀ {x p y v}, (x, p) ∈ P → Ex (a.run x) p.1 y v → Ex (b.run x) p.1 y v) :
    Arrow.Below a.lift b.lift := by
  intro D x p sub hx m
  have ca := a.all m.1
  have cb := b.all m.1
  have sa := a.supported sub hx
  have sb := b.supported sub hx
  have hp : supp p.1 ⊆ D := by
    have h := m.2
    rw [supp_prod] at h
    exact Finset.subset_union_left.trans h
  have le : LeRet (model A).Mt (thr A).sem D (Tree.thrF (a.run x)) (Tree.thrF (b.run x)) (p.1, emp) := by
    apply (leRet_iff Heap.w1 mt_equivariant mt_noInvent (thr A).sem_smul Store.bridge.i0
      sa sb ca.confined cb.confined hp).mpr
    refine ⟨?_, fun div => (ca.ends div).elim⟩
    rintro _ ⟨_, y, v, e, rfl⟩
    obtain rfl := noNames ca.confined.1 e
    exact ⟨_, y, v, incl m.1 e, rfl⟩
  have j : Join ((p.1, emp) : State A) (emp, p.2) p := ⟨join_emp _, join_comm (join_emp _)⟩
  exact le.frame (p := (p.1, emp)) Heap.w1 (thr A).sem_smul (safe Heap.w1 sa ca.confined)
    (safe Heap.w1 sb cb.confined) j

end LocalMap
end
end SSA.LoopConversion.SilentTransfer.Proofs
