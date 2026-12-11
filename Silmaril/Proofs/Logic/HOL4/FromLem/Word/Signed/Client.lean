module

public import Silmaril.Logic.HOL4.FromLem.Word.Signed.Client.Defs
public import Silmaril.Logic.HOL4.FromLem.Word.Signed.Thms
public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains.Thms

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Word.Signed.Client

open Silmaril.Logic HOL4 HOL4.FromLem.Word HOL4.FromLem.Word.Signed
open Silmaril.Logic.HOL4.FromLem.Word.Signed.Client
open Lem Lem.Standard.VerifiedTargets

section

variable {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
  {w : Width} {k : Elaboration.Key} {q : QName} (u : Checked d w k q)

theorem definition_eq {T : Core.TypeModel} {M : @Core.Model T d.development.world.frag}
    {P : Development.InstallPolicy} {C : Development.Contract _}
    (adm : Core.Interpretation.mk T M ∈ (Development.follow P d.development.files.extension C).admitted) :
    M _ u.exported.symbol Fin.elim0 = M _ u.original.symbol Fin.elim0 := by
  let _ := T
  have value (c : d.development.world.frag.Const (Client.scheme w)) :
      (body d w k c).value M Fin.elim0 = M _ c Fin.elim0 :=
    (unfold_eval d.development.files.extension adm (· != k) (Indreln.Binders.global c) Fin.elim0 _).trans
      (eq_of_heq ((Core.Ref.mk _ c Core.Ty.param).eval_term (Client.scheme w).body.subst_id M Fin.elim0
        (Γ := Fin.elim0) _))
  exact (value _).symm.trans ((congrFun (u.agrees T M) Fin.elim0).trans (value _))

theorem run_eq : run d w u.exported.symbol = run d w u.original.symbol := by
  funext x
  unfold run
  rw [definition_eq u (Development.adaptedModel d.development).property]

variable {O : TypeOps} (H : Families O)

theorem via_iff : u.via H = resize H (input w).level w.level ↔
    run d w u.original.symbol = BitVec.signExtend (2 ^ w.level) := by
  have input_eq (x : BitVec (2 ^ (input w).level)) :
      u.via H (bits H (input w).level x) = bits H w.level (run d w u.original.symbol x) := by
    unfold Checked.via Function.comp
    rw [run_eq, show fromBits H _ (bits H _ x) = x from (equiv H _).left_inv x]
  constructor
  · intro eq
    funext x
    apply bits_injective H w.level
    rw [← input_eq, eq, resize_bits]
  · intro eq
    funext y
    obtain ⟨x, rfl⟩ := (equiv H _).surjective y
    exact (input_eq x).trans (by rw [eq]; exact (resize_bits H _ _ x).symm)

end

open HOL4.FromLem HOL4.FromLem.Basic HOL4.FromLem.Basic.Lowering

variable {ss : Lem.Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
  {O : TypeOps} (B : FromLem.Library O) (unused : O Datatype.Maybe.head = none)
  (free : Word.free (Domains.pin B unused).ops)
  (H : Families (Domains.pin B unused).ops)
  (std : @FromLem.Standard _ d.development.world.types (Domains.pin B unused).library H)

theorem models (cs : Domains.Accepted d) :
    ∃ m : @HOL.TermModel _ _ (families H).toHOL,
      let K := KernelModel.mk (families H) m
      K.restrict (Product.sig (Domains.library B unused free)) = Product.model (Word.standard H free std) ∧
      (∀ i, Domains.Realizes B unused free H std cs K i) ∧
      (∀ k l, Law H k l (native H m (visible _) k l)) ∧
      (∀ w τ, (kernelRoom _).Sat (.mk K) ((client _ w).equation τ).lower) := by
  obtain ⟨⟨G, m⟩, parent, old⟩ := Domains.models B unused free H std cs
  have fam : G = families H := congrArg Model.families parent
  subst G
  obtain ⟨n, same, law, ok⟩ := extend_clients H m
  refine ⟨n, (same _ ?_).trans parent, fun i σ ν => ?_, law, ok⟩
  · intro q h
    simp only [keys, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl
  · let D := Domains.decl B unused free i
    have keep := same D.target (by
      intro q h
      simp only [keys, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> rfl)
    obtain ⟨v, hv, e⟩ := old i σ ν
    let t := D.ref (Γ := []) σ
    let after := KernelModel.mk (families H) n
    let before := KernelModel.mk (families H) m
    refine ⟨v, (t.eval_lower_iff after ν _ v).mpr ?_, e⟩
    have eval : t.closed (before.restrict D.target) = v := (t.eval_lower_iff before ν _ v).mp hv
    exact eq_of_heq ((congrArg (fun M => HEq (t.closed M) v) keep).mpr (heq_of_eq eval))

end Silmaril.Proofs.Logic.HOL4.FromLem.Word.Signed.Client
