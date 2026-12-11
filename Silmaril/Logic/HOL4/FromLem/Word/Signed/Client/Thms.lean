module

public import Silmaril.Logic.HOL4.FromLem.Word.Signed.Client.Defs
public import Silmaril.Logic.HOL4.FromLem.Word.Signed.Thms
public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains.Thms
import Silmaril.Proofs.Logic.HOL4.FromLem.Word.Signed.Client

public section

/-! # Meaning of a checked signed cast in an arbitrary Standard history -/

namespace Silmaril.Logic.HOL4.FromLem.Word.Signed.Client.Checked

open Lem

variable {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
  {w : Width} {k : Elaboration.Key} {q : QName} (u : Checked d w k q)

/-- The ordinary Num body need not be executed or assumed correct in order
to verify the wrapper in every admitted interpretation. -/
theorem definition_eq {T : Core.TypeModel} {M : @Core.Model T d.development.world.frag}
    {P : Development.InstallPolicy} {C : Development.Contract _}
    (adm : Core.Interpretation.mk T M ∈ (Development.follow P d.development.files.extension C).admitted) :
    M _ u.exported.symbol Fin.elim0 = M _ u.original.symbol Fin.elim0 :=
  Proofs.Logic.HOL4.FromLem.Word.Signed.Client.definition_eq u adm

theorem run_eq : run d w u.exported.symbol = run d w u.original.symbol :=
  Proofs.Logic.HOL4.FromLem.Word.Signed.Client.run_eq u

variable {O : TypeOps} (H : Families O)

/-- The full source obligation is exactly sign extension by the ordinary export. -/
theorem via_iff : u.via H = resize H (input w).level w.level ↔
    run d w u.original.symbol = BitVec.signExtend (2 ^ w.level) :=
  Proofs.Logic.HOL4.FromLem.Word.Signed.Client.via_iff u H

variable (m : @HOL.TermModel _ _ (families H).toHOL)
  {S : Signature (ops O)} (decl : S.lookup key = some (Signed.scheme O))
  (f : FreshName S) (c : Checked d w k f.key)

/-- With both conversion contracts, satisfaction of the generated
equation characterizes evaluation to the linked function on all inputs. -/
theorem kernel_iff (src : run d w c.original.symbol = BitVec.signExtend (2 ^ w.level))
    (ok : Law H (input w).level w.level (native H m decl (input w).level w.level))
    (ν : @HOL.FreeEnv _ (families H).toHOL) :
    letI := (families H).toHOL
    letI := m
    let D := wrapper decl (input w).level w.level f
    (∃ v, HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (D.ref (Γ := []) Fin.elim0).lower.tm
      (D.scheme.type.subst Fin.elim0).lower v ∧ HEq v (c.via H)) ↔
      (kernelRoom _).Sat (.mk ⟨families H, m⟩) (D.equation Fin.elim0).lower := by
  rw [(c.via_iff H).mpr src]
  exact wrapper_iff H m decl _ _ f ok ν

end Silmaril.Logic.HOL4.FromLem.Word.Signed.Client.Checked

namespace Silmaril.Logic.HOL4.FromLem.Word.Signed.Client

open Basic Basic.Lowering

variable {ss : Lem.Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
  {O : TypeOps} (B : FromLem.Library O) (unused : O Datatype.Maybe.head = none)
  (free : Word.free (Domains.pin B unused).ops)
  (H : Families (Domains.pin B unused).ops)
  (std : @FromLem.Standard _ d.development.world.types (Domains.pin B unused).library H)

/-- Keep all six checked comparisons, both signed cast equations and the
imported product operations in the very same interpretation. -/
theorem models (cs : Domains.Accepted d) :
    ∃ m : @HOL.TermModel _ _ (families H).toHOL,
      let K := KernelModel.mk (families H) m
      K.restrict (Product.sig (Domains.library B unused free)) = Product.model (Word.standard H free std) ∧
      (∀ i, Domains.Realizes B unused free H std cs K i) ∧
      (∀ k l, Law H k l (native H m (visible _) k l)) ∧
      (∀ w τ, (kernelRoom _).Sat (.mk K) ((client _ w).equation τ).lower) :=
  Proofs.Logic.HOL4.FromLem.Word.Signed.Client.models B unused free H std cs

end Silmaril.Logic.HOL4.FromLem.Word.Signed.Client
