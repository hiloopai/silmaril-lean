module

public import Silmaril.Logic.Lem.Recursion.Signed.Equations

public section
namespace Silmaril.Logic.Lem.Recursion.Signed.Proofs
open Core

theorem targets_iff {D : TypeModel} {F : Fragment} {a i : Ty 0} (u : Body F a i)
    (N : Model (F.sum (Spine.decl (type a i)))) : ClosedTargets (sides u) N ↔ Valid u N := by
  rw [closedTargets_iff]
  have hs : (Spine.self (type a i)).value N Fin.elim0 = N _ (.inr .fresh) Fin.elim0 :=
    eq_of_heq (Ref.eval_term _ _ N Fin.elim0 _)
  have h : (sides u ()).1.value N Fin.elim0 = (sides u ()).2.value N Fin.elim0 ↔ Valid u N := by
    unfold sides
    rw [hs, Term.value, Spine.bindSelf_eval]
    rfl
  refine ⟨fun eq => h.mp (eq () Fin.elim0), fun eq _ δ => ?_⟩
  have hd : δ = Fin.elim0 := funext fun j => j.elim0
  subst δ
  exact h.mpr eq

theorem portable {w v : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}
    (o : Origin w s b) (q : Checked w o.body)
    (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (tail : Elaboration.Extension (w.install (o.primitives q)) v)
    (A : (Development.Signature.mk v (Development.follow P tail
      (C.extend Hom.left (Development.primitives (solutions o.body))))).Model) :
    v.lookup (s.key (Source.name b)) = some ⟨⟨0, o.ty⟩, tail.hom _ (.inr .fresh)⟩ ∧
      letI := A.val.types
      let N := A.val.terms.reduct tail.hom
      ∃ (h : @V A.val.types o.index = Int) (p : Program w.frag o.base),
        p.Validates (N.reduct Hom.left) h o.body ∧ N.reduct Hom.right = p.table (N.reduct Hom.left) h ∧
        Valid o.body N ∧ ClosedTargets (sides o.body) N := by
  let _ := A.val.types
  let D := C.extend Hom.left (Development.primitives (solutions o.body))
  have adm := ((Development.inclusion P tail D).reduct A).property
  change A.val.reduct (Development.inclusion P tail D).hom ∈ D.admitted at adm
  erw [Development.inclusion_hom, Development.Contract.admitted_extend] at adm
  obtain ⟨⟨h, p, ok⟩, eq⟩ := adm.2.1
  exact ⟨tail.lookup (o.lookup q), h, p, ok, (p.valid_iff ok _).mp eq, eq, (targets_iff _ _).mpr eq⟩

end Silmaril.Logic.Lem.Recursion.Signed.Proofs
