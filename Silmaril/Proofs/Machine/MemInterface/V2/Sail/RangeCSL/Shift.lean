module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Shift.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Shift.Proofs

open Silmaril.SSA.RangeCSL
open _root_.SSA.Ref _root_.SSA.SepAlg
open scoped _root_.SSA.ProdAlg

theorem shift (n : BitVec 64) (old : Nat → BitVec 8) :
    let s := input old
    let u := endpoint (port n) (call n) s
    Silmaril.Isotope.LambdaSSA.Semantics.Tm.Eval
      (Bulk.SSA.instr (Bulk.attach .all (Bulk.SC.base Unit) (port n)) ()
        (fun (_ : Empty) _ _ _ _ => False))
      (regs n) (Bulk.SSA.lower move 0 1 2) s (Bulk.SSA.result 1) u ∧
    Bulk.SC.execution () (call n) s u ∧
    ∀ x, u x = if In 1 n.toNat x then some (old (x-1)) else some (old x) := by
  let p := port n
  let s := input old
  let c := call n
  let pol := p.policy () s
  let h := slice whole 0 (1+n.toNat) s
  have guard : Bulk.Allowed pol c := by
    apply private_allowed
    · intro a ha
      change a = 1 ∨ some 0 = some a at ha
      have b := n.isLt
      change a < 2^64 ∧ a+n.toNat ≤ 2^64 ∧ 0 ≤ a ∧ a+n.toNat ≤ 1+n.toNat ∧ _
      simp only [Option.some.injEq] at ha
      exact ⟨by omega, by omega, by omega, by omega, fun _ _ => ⟨rfl, rfl⟩⟩
    · intro _ e; cases e
  have owns : OwnsCall h c := (memmove some 0 (1+n.toNat) s (d := 1) (a := 0)
    (n := n.toNat) (by omega) (by omega)).1
  have hv : Agrees h s := by
    intro x b hb
    simp only [h, slice] at hb
    split at hb <;> cases hb
    rfl
  let model := Concurrent.model p.fresh pol
  let T := Concurrent.threads p.fresh pol
  let Γ : _root_.SSA.Ctx Concurrent.sig := [.base .call, .base .resource]
  let v : _root_.SSA.Tm Concurrent.sig .pure Γ (.base .call) := .var .z
  let e : _root_.SSA.Tm Concurrent.sig .pure Γ (.base .resource) := .var (.s .z)
  let γ : model.env Γ := ((PUnit.unit, h), c)
  let q := stPart T h
  let cmd := Bulk.SSA.request move 1 0 n
  have dec : Bulk.SSA.decode move (.pair (regs n 0) (.pair (regs n 1) (regs n 2))) = some cmd :=
    Bulk.SSA.decode_args move 1 0 n
  have vv : model.val v γ = c := by
    simp only [Model.val, Model.var, v, γ, Γ]
    rfl
  have ee : model.val e γ = h := by
    simp only [Model.val, Model.var, e, γ, Γ]
    rfl
  let _ : _root_.SSA.SepAlg (_root_.SSA.LPart Nat (Concurrent.Resource (Option (BitVec 8))) T.Fml) :=
    (inferInstance : _root_.SSA.NomSepAlg Nat (_root_.SSA.LPart Nat
      (Concurrent.Resource (Option (BitVec 8))) T.Fml)).toSepAlg
  have pre : q ∈ ((liftA T ((Concurrent.spec p.fresh pol).preAt v e)).star .emp).sat γ := by
    refine ⟨q, _, ⟨?_, rfl, rfl⟩, rfl, join_emp q⟩
    change Bulk.Allowed pol (model.val v γ) ∧ OwnsCall (model.val e γ) (model.val v γ) ∧ h = model.val e γ
    rw [vv, ee]
    exact ⟨guard, owns, rfl⟩
  obtain ⟨run, _, _⟩ := Concurrent.framed_ssa pol (Bulk.SC.base Unit) p ()
    (fun (_ : Empty) _ _ _ _ => False) move 0 1 2 (regs n) s cmd dec
    v e .emp γ q vv id pre hv
  obtain ⟨loop, _, _⟩ := sc_rule (fun (_ : Unit) _ => policy n) () s guard owns (join_emp h) hv
  refine ⟨(run _ _).mpr ⟨rfl, rfl⟩, (loop _).mpr rfl, ?_⟩
  intro x
  simp only [endpoint, port, Bulk.SC.port, call, Bulk.paint, Bulk.Op.input, Bulk.Input.get,
    Nat.add_zero, Nat.zero_add, id_eq, input, In]

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Shift.Proofs
