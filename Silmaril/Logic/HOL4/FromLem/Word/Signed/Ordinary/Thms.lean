module

public import Silmaril.Logic.HOL4.FromLem.Word.Signed.Ordinary.Defs
import Silmaril.Proofs.Logic.HOL4.FromLem.Word.Signed.Ordinary

public section

/-! # Signed conversions in a linked Standard history -/

namespace Silmaril.Logic.HOL4.FromLem.Word.Signed.Ordinary

open Lem

open Lem.Library.Scalar in
example : (scalarCmp _ (.external (.comparison .integer .lt)) (.external (.comparison .integer .gt))).isNone :=
  rfl

example : (scalarCmp _ (.numeral 0) (.numeral 1)).isNone := rfl
example : (scalarCmp _ (.numeral 0) (.numeral 0)).isSome := rfl

variable {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss} {w : Width}
  {c : (world d).frag.Const (Client.scheme w)}

/-- The actual definition equals the inspected dictionary expression in
every model satisfying the history. Primitive values are still abstract. -/
theorem Checked.definition_eq (h : Checked d w c)
    {T : Core.TypeModel} {m : @Core.Model T (world d).frag}
    {P : Development.InstallPolicy} {C : Development.Contract _}
    (adm : Core.Interpretation.mk T m ∈ (Development.follow P d.development.files.extension C).admitted) :
    m _ c Fin.elim0 = h.parts.body.value m Fin.elim0 :=
  Proofs.Logic.HOL4.FromLem.Word.Signed.Ordinary.definition_eq h adm

/-- Standard installs the required values. No equation for the Num
export, class dictionary or printer is a hypothesis. -/
theorem Checked.signed (h : Checked d w c) :
    Client.run d w c = BitVec.signExtend (2 ^ w.level) :=
  Proofs.Logic.HOL4.FromLem.Word.Signed.Ordinary.signed h

theorem Cast.signed (u : Cast d w) :
    Client.run d w u.client.exported.symbol = BitVec.signExtend (2 ^ w.level) :=
  u.client.run_eq.trans u.original.signed

variable {O : TypeOps} (H : Families O) (m : @HOL.TermModel _ _ (families H).toHOL)

/-- The native primitive still needs its law at the selected instance. -/
theorem Cast.kernel_iff (u : Cast d w)
    (ok : Law H (input w).level w.level (native H m (visible O) (input w).level w.level))
    (ν : @HOL.FreeEnv _ (families H).toHOL) :
    letI := (families H).toHOL
    letI := m
    let f := Signed.client O w
    (∃ v, HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (f.ref (Γ := []) Fin.elim0).lower.tm
      (f.scheme.type.subst Fin.elim0).lower v ∧ HEq v (u.client.via H)) ↔
      (kernelRoom _).Sat (.mk ⟨families H, m⟩) (f.equation Fin.elim0).lower :=
  Client.Checked.kernel_iff H m (visible O) (clientName O w) u.client u.original.signed ok ν

open Basic Basic.Lowering

variable (L : FromLem.Library O) (unused : O Datatype.Maybe.head = none)
  (free : Word.free (Domains.pin L unused).ops) (G : Families (Domains.pin L unused).ops)
  (std : @FromLem.Standard _ d.development.world.types (Domains.pin L unused).library G)

/-- One interpretation for products and all eight functions. Domains.available
supplies the carrier and freshness hypotheses for any linked development. -/
theorem Batch.models (b : Batch d) :
    ∃ m : @HOL.TermModel _ _ (families G).toHOL,
      letI := (families G).toHOL
      letI := m
      let K := KernelModel.mk (families G) m
      K.restrict (Product.sig (Domains.library L unused free)) = Product.model (Word.standard G free std) ∧
      (∀ i, Domains.Realizes L unused free G std b.comparisons K i) ∧
      (∀ k l, Law G k l (native G m (visible _) k l)) ∧
      (∀ (v : Width) (ν : HOL.FreeEnv _),
        let f := Signed.client (Domains.pin L unused).ops v
        ∃ y, HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (f.ref (Γ := []) Fin.elim0).lower.tm
          (f.scheme.type.subst Fin.elim0).lower y ∧ HEq y ((b.casts v).client.via G)) := by
  obtain ⟨m, old, compares, law, holds⟩ := Client.models L unused free G std b.comparisons
  exact ⟨m, old, compares, law, fun v ν =>
    ((b.casts v).kernel_iff G m (law _ _) ν).mpr (holds v Fin.elim0)⟩

end Silmaril.Logic.HOL4.FromLem.Word.Signed.Ordinary
