module

public import Silmaril.Logic.HOL4.FromLem.Word.Signed.Ordinary.Defs
public import Silmaril.Logic.Lem.Library.Numbers.Conversions.Thms

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Word.Signed.Ordinary

open Silmaril.Logic HOL4 HOL4.FromLem.Word HOL4.FromLem.Word.Signed
open Silmaril.Logic.HOL4.FromLem.Word.Signed.Ordinary
open Silmaril.Logic.Lem.Standard.VerifiedTargets
open Lem Lem.Library Lem.Library.Numbers Lem.Elaboration
variable {ss : Sources} (d : Lem.Standard.Linked .hol ss)

private theorem digits : toString (32 : Nat) = "32" ∧ toString (64 : Nat) = "64" := by
  constructor <;> cbv <;> rw [Nat.repr_of_ge (by decide), Nat.repr_of_lt (by decide)]
  all_goals simp only [String.singleton_eq_ofList, ← String.ofList_append]; congr 1; simp

private theorem magnitude_lookup : d.prepared.numbers.lookup (magnitude d).key = some (magnitude d) := rfl

private theorem word_lookup (w : Width) :
    d.prepared.numbers.lookup (readInt d w).key = some (readInt d w) ∧
    d.prepared.numbers.lookup (writeNat d w).key = some (writeNat d w) ∧
    d.prepared.numbers.lookup (negate d w).key = some (negate d w) := by
  simp only [Lem.Standard.Prepared.numbers, Rational.catalogue, Numbers.catalogue, words, wordOps, digits.1, digits.2]
  cases w <;> exact ⟨rfl, rfl, rfl⟩

variable {d} {op : Numbers.Op (types d)}
private theorem realized (c : Slot d op) (member : d.prepared.numbers.lookup op.key = some op) :
    op.Realized (world d).frame := by
  obtain ⟨j, mem, ok⟩ := List.any_eq_true.mp c.site
  unfold hasSite at ok
  split at ok
  · obtain ⟨k, rfl⟩ := of_decide_eq_true ok
    exact (d.number mem (by rw [k]; exact member)).2
  · contradiction

private theorem eval_slot {n : Nat} {Γ : Core.Ctx 0 n} (c : Slot d op) (member : d.prepared.numbers.lookup op.key = some op)
    (ρ : @Core.Env _ _ (types d) Fin.elim0 Γ) :
    letI := types d
    c.term.eval (runtime d) Fin.elim0 ρ = op.value := by
  let _ := types d
  obtain ⟨_, sym, found, law⟩ := realized c member
  have eq := Option.some.inj (c.ref.found.symm.trans ((congrArg _ c.key).trans found))
  have ident : c.ref.symbol = sym := eq_of_heq (Sigma.mk.inj eq).2
  unfold Slot.term Indreln.Binders.global
  rw [ident]
  exact (eq_of_heq ((Core.Ref.mk _ sym Core.Ty.param).eval_term op.ty.subst_id (runtime d) Fin.elim0 ρ)).trans (law _)

variable {w : Width}
variable (u : Parts d w) (ρ : @Core.Env 0 1 (types d) Fin.elim0 (ctx w))

private theorem eval_single {a : Core.Ty 0} (t : Arg d w a) :
    letI := types d
    (single t).eval (runtime d) Fin.elim0 ρ = t.eval (runtime d) Fin.elim0 ρ :=
  letI := types d
  Classes.Dictionary.project_pack _ _ ρ (data d).hom (data d).agrees (fun _ : Fin 1 => t) 0

private theorem eval_less :
    letI := types d
    u.less.eval (runtime d) Fin.elim0 ρ = (fun (x y : Int) => decide (x < y)) := by
  let _ := types d
  refine (Classes.Dictionary.project_pack _ _ ρ _ (data d).agrees u.methods 1).trans ?_
  change (((Scalar.External.comparison .integer .lt).term).map (scalar d).hom).eval (runtime d) Fin.elim0 ρ = _
  erw [(scalar d).eval]; rfl

private theorem eval_zero :
    letI := types d
    (zero d w).eval (runtime d) Fin.elim0 ρ = (0 : Int) := by
  let _ := types d
  simp only [zero, Core.Term.eval, eval_single, (scalar d).eval]
  erw [(scalar d).eval]; rfl

private def expected (d : Lem.Standard.Linked .hol ss) (w : Width) :
    @Core.Val _ (types d) Fin.elim0 (Client.scheme w).body :=
  match w with | .w32 => BitVec.signExtend 32 | .w64 => BitVec.signExtend 64

private theorem cast_value {v : Nat} (n : Nat) (x : BitVec v) :
    (if decide (x.toInt < 0) then -BitVec.ofNat n x.toInt.natAbs else BitVec.ofNat n x.toInt.natAbs) = x.signExtend n := by
  simpa using Numbers.Conversions.cast_value n x

private theorem eval_body :
    letI := types d
    u.body.value (runtime d) Fin.elim0 = expected d w := by
  let _ := types d
  funext x
  simp only [Parts.body, Core.Term.value, Core.Term.eval]
  erw [eval_less u, eval_zero, eval_single,
    (data d).eval, eval_slot u.read (word_lookup d _).1, eval_slot u.abs (magnitude_lookup d),
    eval_slot u.write (word_lookup d w).2.1, eval_slot u.neg (word_lookup d w).2.2, Core.Data.eval_cond]
  cases w
  · exact cast_value 32 x
  · exact cast_value 64 x

variable {c : (world d).frag.Const (Client.scheme w)} (h : Checked d w c)

theorem definition_eq {T : Core.TypeModel} {m : @Core.Model T (world d).frag}
    {P : Development.InstallPolicy} {C : Development.Contract _}
    (adm : Core.Interpretation.mk T m ∈ (Development.follow P d.development.files.extension C).admitted) :
    m _ c Fin.elim0 = h.parts.body.value m Fin.elim0 := by
  let _ := T
  have eq : (expanded d w c).value m Fin.elim0 = m _ c Fin.elim0 :=
    (unfold_eval d.development.files.extension adm (retain w) (Indreln.Binders.global c) Fin.elim0 _).trans
      (eq_of_heq ((Core.Ref.mk _ c Core.Ty.param).eval_term (Client.scheme w).body.subst_id m Fin.elim0
        (Γ := Fin.elim0) _))
  exact eq.symm.trans (congrFun (h.agrees T m) Fin.elim0)

private theorem transport {a : World} {T : Core.TypeModel} (e : a.types = T) :
    Core.Interpretation.mk T (a.runtimeAt e) = Core.Interpretation.mk a.types a.runtime := by cases e; rfl

private theorem cast_apply {a : World} {T : Core.TypeModel} (e : a.types = T)
    {A B : Core.Ty 0} (c : a.frag.Const ⟨0, .arr A B⟩) (x : @Core.Val 0 T Fin.elim0 A) :
    cast (congrArg (fun t => @Core.Val 0 t Fin.elim0 B) e)
      (a.runtime _ c Fin.elim0 (cast (congrArg (fun t => @Core.Val 0 t Fin.elim0 A) e.symm) x)) =
      a.runtimeAt e _ c Fin.elim0 x := by cases e; rfl

include h in
theorem signed : Client.run d w c = BitVec.signExtend (2 ^ w.level) := by
  have ok : Core.Interpretation.mk (world d).types (world d).runtime ∈ (Development.adapted d.development).contract.admitted :=
    (Development.adaptedModel d.development).property
  have eq : runtime d _ c Fin.elim0 = expected d w :=
    (definition_eq h (m := runtime d) ((transport (types_eq d)).symm ▸ ok)).trans (eval_body h.parts)
  funext x
  cases w <;> exact (cast_apply (types_eq d) c x).trans (congrFun eq x)

end Silmaril.Proofs.Logic.HOL4.FromLem.Word.Signed.Ordinary
