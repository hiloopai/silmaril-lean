module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Equations
import Silmaril.Logic.Lem.Core.Library.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch.Proofs
open Core

variable {I : TypeModel} {F : Fragment} {k : Kind} {d : Nat} {Γ : Ctx 1 d}
  (e : Arms F k) (g : Hom Data.fragment F) (N : Model (F.sum (Spine.decl k.type)))
  (std : N.reduct (g.comp Hom.left) = Data.model)

private theorem self (δ : TyEnv 1) (ρ : Env δ Γ) :
    (Spine.self k.type).eval N δ ρ = N _ (.inr .fresh) δ := eq_of_heq (Ref.eval_term _ _ N δ _)

include std

private theorem add (δ : TyEnv 1) (j : Nat) :
    (k.add (g.comp Hom.left)).eval N δ ((emptyEnv δ).push (a := .nat) j) = j + k.offset := by
  cases k <;> simp only [Kind.add, Term.eval, Term.eval_map, std, Data.eval_succ] <;> rfl

private theorem small (i : Fin k.offset) (δ : TyEnv 1) :
    (e.sides g (some i)).1.value N δ = (e.sides g (some i)).2.value N δ ↔
      k.pin i (N _ (.inr .fresh) δ) = e.small (N.reduct Hom.left) δ (N _ (.inr .fresh) δ) i := by
  simp only [Arms.sides, Term.value, Term.eval, Term.eval_map, std, Data.eval_numeral, self, Spine.bindSelf_eval]
  cases k <;> rfl

private theorem large (δ : TyEnv 1) :
    (e.sides g none).1.value N δ = (e.sides g none).2.value N δ ↔
      ∀ j, k.pin (j + k.offset) (N _ (.inr .fresh) δ) =
        e.large (N.reduct Hom.left) δ (N _ (.inr .fresh) δ) j := by
  simp only [Arms.sides, Term.value, Term.eval, self, Spine.bindSelf_eval]
  apply Iff.trans funext_iff
  apply forall_congr'
  intro j
  erw [add g N std]
  cases k <;> rfl

theorem targets_iff : e.Targets g N ↔ e.Valid N := by
  unfold Arms.Targets
  rw [closedTargets_iff]
  constructor
  · intro h δ
    exact ⟨fun i => (small e g N std i δ).mp (h _ δ), (large e g N std δ).mp (h _ δ)⟩
  · rintro h (_|i) δ
    · exact (large e g N std δ).mpr (h δ).2
    · exact (small e g N std i δ).mpr ((h δ).1 i)

omit std

theorem portable {w v : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}
    (o : Origin w s b) (q : Program w.frag o.kind)
    (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (tail : Elaboration.Extension (w.install (o.primitives q)) v)
    (A : (Development.Signature.mk v (Development.follow P tail
      (C.extend Hom.left (Development.primitives o.arms.solutions)))).Model)
    (data : @Model.reduct A.val.types _ _ v.data A.val.terms = @Data.model A.val.types) :
    v.lookup (s.key (Source.name b)) = some ⟨⟨1, o.kind.type⟩, tail.hom _ (.inr .fresh)⟩ ∧
      letI := A.val.types
      let N := A.val.terms.reduct tail.hom
      ∃ u : Program w.frag o.kind, N.reduct Hom.right = u.table (N.reduct Hom.left) ∧
        o.arms.Valid N ∧ o.arms.Targets w.data N := by
  let _ := A.val.types
  let D := C.extend Hom.left (Development.primitives o.arms.solutions)
  have dc := (Development.inclusion P tail D).data
  have adm := ((Development.inclusion P tail D).reduct A).property
  change A.val.reduct (Development.inclusion P tail D).hom ∈ D.admitted at adm
  erw [Development.inclusion_hom P tail D] at adm dc
  erw [← dc] at data
  erw [Development.Contract.admitted_extend] at adm
  obtain ⟨⟨u, ok⟩, eq⟩ := adm.2.1
  let N := A.val.terms.reduct tail.hom
  have valid : o.arms.Valid N := eq
  exact ⟨tail.lookup (o.lookup q), u, (u.valid_iff ok _).mp eq, valid,
    (targets_iff o.arms w.data N data).mpr valid⟩

end Silmaril.Logic.Lem.Recursion.NatMatch.Proofs
