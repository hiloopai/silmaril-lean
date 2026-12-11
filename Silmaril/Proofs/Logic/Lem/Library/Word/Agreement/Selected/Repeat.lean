module

public import Silmaril.Logic.Lem.Recursion.Source
public import Silmaril.Logic.Lem.Standard.Thms

public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Proofs
open Core Elaboration Recursion
variable {s : Scope} {t : Surface.Target} {ts : Surface.Targets} {b : Source.Binding} {a : String}

private abbrev ty := NatMatch.Kind.repeat.type
private abbrev sig (a : String) : Elaboration.Signature := ⟨[a],ty⟩

private theorem noSpine {q : Elaboration.Signature} (e : q = sig a) {z} (p : Spine.Focus z q.result) : False := by
  subst q
  cases p with
  | next _ u =>
    cases u with
    | next _ v => cases v

private theorem mono {u : Ty 0} (e : Elaboration.Signature.mk [] u = sig a) : False := by
  cases congrArg Elaboration.Signature.params e

private theorem noIteration {ps : List String} (i : Iteration.Kind) (u v : Ty ps.length)
    (e : Elaboration.Signature.mk ps (.arr u (i.type v)) = sig a) : False := by
  have eq : ps = [a] := congrArg Elaboration.Signature.params e
  subst ps
  have h := eq_of_heq (Elaboration.Signature.mk.inj e).2
  cases i <;> cases h

private theorem onlyNatMatch {w : World} {sp p after} (pending : s.pending.lookup (Source.name b) = some (sig a))
    (h : Source.Declares t w s ⟨sp, .value (.recursive ts [b])⟩ p after) :
    NatMatch.Declares t w s ⟨sp, .value (.recursive ts [b])⟩ p after := by
  rcases h with g | l | o | r | n | i | x | y
  · obtain ⟨_,_,_,d,_,_,eq,_⟩ := g
    cases eq
    obtain ⟨j,hj⟩ := List.get_of_mem (d.covers b (by simp))
    have spec := (d.member j).spec
    rw [hj, pending] at spec
    exact (mono (Option.some.inj spec.symm)).elim
  · obtain ⟨_,_,q,_,eq,_⟩ := l
    cases eq
    exact (noSpine (q.specification.pending pending) q.pos).elim
  · obtain ⟨_,⟨_,_,q,_,eq,_⟩,_⟩ := o
    cases eq
    exact (noSpine (q.specification.pending pending) q.code.arms.pos).elim
  · obtain ⟨_,_,q,eq,_⟩ := r
    cases eq
    exact (mono (Option.some.inj (q.spec.symm.trans pending))).elim
  · exact n
  · obtain ⟨_,_,q,eq,_⟩ := i
    cases eq
    exact (mono (q.specification.pending pending)).elim
  · obtain ⟨_,_,q,eq,_⟩ := x
    cases eq
    exact (mono (q.specification.pending pending)).elim
  · obtain ⟨_,⟨_,_,q,eq,_⟩,_⟩ := y
    cases eq
    exact (noIteration q.kind q.slot.dict q.state (q.slot.basis.pending pending)).elim

private def repeatAt (v : Frame) (k : Key) : Prop :=
  ∃ c : v.frag.Const ⟨1, ty⟩, v.lookup k = some ⟨_,c⟩ ∧
    v.runtime _ c = fun (δ : TyEnv 1) => @List.replicate (δ 0).carrier

private theorem repeat_output {v : Frame} (q : NatMatch.Plan v s b)
    (pending : s.pending.lookup (Source.name b) = some (sig a))
    (u : NatMatch.Program v.frag q.kind) : repeatAt (q.output (u.table v.runtime)) (s.key (Source.name b)) := by
  rcases q with ⟨k,x,eq,fr,vis,split,arms⟩
  have same := Option.some.inj (eq.symm.trans pending)
  have hx : x = a := List.cons.inj (congrArg Elaboration.Signature.params same) |>.1
  subst x
  have hk : k.type = ty := eq_of_heq (Elaboration.Signature.mk.inj same).2
  cases k <;> try { cases hk }
  cases u
  refine ⟨.inr .fresh, ?_, rfl⟩
  simp only [NatMatch.Plan.output, Source.batch, World.frame, World.batch, NatMatch.Plan.names, ite_true]
  rfl

private theorem repeatAt_extend {v w : World} (f : Extension v w) {k} (h : repeatAt v.frame k) :
    repeatAt w.frame k := by
  obtain ⟨c, hc, eq⟩ := h
  refine ⟨f.hom _ c, f.lookup hc, ?_⟩
  have tr {D : TypeModel} (e : w.types = D) : w.runtimeAt e _ (f.hom _ c) = w.runtime _ (f.hom _ c) := by
    cases e; rfl
  exact (tr f.types_eq).symm.trans ((congrFun (congrFun f.runtime_reduct _) c).trans eq)

theorem replicate {ss sp p} (d : Lem.Standard.Linked t ss)
    (job : Job.install s ⟨sp, .value (.recursive ts [b])⟩ p ∈ d.development.files.jobs)
    (pending : s.pending.lookup (Source.name b) = some ⟨[a], NatMatch.Kind.repeat.type⟩) :
    ∃ c : d.development.world.frag.Const ⟨1,NatMatch.Kind.repeat.type⟩, d.development.world.lookup (s.key (Source.name b)) = some ⟨_,c⟩ ∧
      d.development.world.runtime _ c = fun (δ : TyEnv 1) => @List.replicate (δ 0).carrier := by
  obtain ⟨w,v,f,_,_,h⟩ := Source.declaredAt d.development (d.prepared.governsRecursion ts [b])
    (d.development.installed job)
  obtain ⟨_,_,q,eq,_,_,u,_,out⟩ := onlyNatMatch pending h
  cases eq
  apply repeatAt_extend f
  rw [← f.reductFrame_eq, out]
  exact repeat_output q.toPlan pending u

end Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Proofs
