module

public import Silmaril.SSA.MLIRSSA.CF.Indexed.Defs

public section

namespace Silmaril.Proofs.MLIRSSA.CF.Indexed

open Silmaril.MLIRSSA.CF
open Silmaril.MLIRSSA.CF.Indexed
open MLIR.Arith (Width)
open MLIR.Pure (OpSignature Operands)
open MLIR.CF (Block Terminator Edge)
open _root_.SSA.Indexed (Dialect Region Expr Flat)
open _root_.SSA.Indexed.MLIR (Layout)

variable {O : OpSignature} {D : List (List Width)} {I R Γ A : List Width}
  {X J : SSA.Ctx (vocab O)} {d : Dialect}

private theorem pair_right {a b c : (vocab O).Ty} (x : SSA.Tm (vocab O) .pure X a)
    (y : SSA.Tm (vocab O) .pure X b) (z : SSA.Tm (vocab O) .pure X c)
    (h : b = c) (e : HEq y z) : HEq (SSA.Tm.pair x y) (SSA.Tm.pair x z) := by
  cases h
  cases e
  rfl

private theorem tuple_args (ρ : Refs O Γ X) : {A : List Width} → (vs : Operands Γ A) →
    HEq (SSA.Indexed.Iter.tuple (S := vocab O) (ε := .pure)
      (fun i => .base (A.get i)) (fun i => .var (ρ (operand vs i)))) (args ρ vs).tm
  | [], .nil => HEq.rfl
  | [_], .cons _ _ => HEq.rfl
  | _ :: w :: ws, .cons x xs =>
      pair_right (.var (ρ x)) _ _ (layout_eq_packet (w :: ws)).symm (tuple_args ρ xs)

private theorem expand_cast {a b : (vocab O).Ty} (h : a = b) (x : Expr d (vocab O) .pure X a) :
    HEq (h ▸ x : Expr d (vocab O) .pure X b).expand x.expand := by cases h; rfl

theorem arguments_expand (s : Layout d) (ρ : Refs O Γ X) (vs : Operands Γ A) :
    (arguments s ρ vs).expand = (args ρ vs).tm :=
  eq_of_heq ((expand_cast (layout_eq_packet A).symm _).trans (tuple_args ρ vs))

private theorem jump_expand (s : Layout d) (ρ : Refs O Γ X) (e : Edge (Label D) Γ) :
    (Indexed.jump (R := R) s ρ e).expand = (jump ρ e).rgn :=
  congrArg (SSA.Rgn.br (dest O R e.label)) (arguments_expand s ρ e.args)

theorem terminate_expand (s : Layout d) (ρ : Refs O Γ X) (t : Terminator (Label D) R Γ) :
    (Indexed.terminate s ρ t).expand = (terminate ρ t).2.rgn := by
  cases t with
  | ret vs => exact congrArg (SSA.Rgn.br (finish O D R)) (arguments_expand s ρ vs)
  | br e => exact jump_expand s ρ e
  | condBr x a b =>
    apply congrArg (SSA.Rgn.let_ (ε := .pure) (.pop (S := vocab O) .test (.var (ρ x))))
    exact congrArg₂ (SSA.Rgn.case (ε := .pure) (.var .z))
      (jump_expand s (weaken (weaken ρ)) a) (jump_expand s (weaken (weaken ρ)) b)

theorem body_expand (s : Layout d) (ρ : Refs O Γ X) (b : Block O (Label D) Γ R) :
    (body s ρ b).expand = (lower ρ b).2.rgn := by
  induction b generalizing X with
  | terminator t => exact terminate_expand s ρ t
  | letOp p vs b ih =>
    exact congrArg₂ (SSA.Rgn.let_ (ε := .pure))
      (congrArg (SSA.Tm.pop (S := vocab O) (.op p)) (arguments_expand s ρ vs)) (ih (extend ρ))

private theorem unpack_expand : (A : List Width) → {X : SSA.Ctx (vocab O)} → (v : SSA.Var X (layout A)) →
    (k : ∀ {Y}, SSA.Ren X Y → Refs O A Y → Region d (vocab O) Y J) →
    (Indexed.unpack A v k).expand = unpack A v (fun τ ρ => (k τ ρ).expand)
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | _ :: w :: ws, _, v, k =>
      congrArg (SSA.Rgn.letpair (ε := .pure) (.var v))
        (unpack_expand (w :: ws) .z (fun τ ρ =>
          k (fun _ x => τ (.s (.s x))) (consRef (τ (.s .z)) ρ)))

theorem successor_expand (s : Layout d) (g : Graph O D I R) (l : Label D A) :
    (successor s g l).expand = succBlock g l := by
  simp only [successor, unpack_expand, body_expand, succBlock]

private theorem tabulate_map {P Q : (vocab O).Ty → Type} (u : ∀ {T}, P T → Q T) :
    (D : List (List Width)) → (f : ∀ {A}, Label D A → P (layout A)) →
    ∀ {T} (l : SSA.Var (internal O D) T),
      u (tabulate P D f l) = tabulate Q D (fun a => u (f a)) l
  | [], _, _, l => nomatch l
  | _ :: _, _, _, .z => rfl
  | _ :: D, f, _, .s l => tabulate_map (P := P) (Q := Q) u D (fun x => f (.tail x)) l

theorem emit_expand (s : Layout d) (g : Graph O D I R) : (emit s g).expand = lexical g := by
  apply congrArg₂ (SSA.Rgn.wh (internal O D))
  · change (Indexed.entry s g).expand = Silmaril.MLIRSSA.CF.entry g
    simp only [Indexed.entry, unpack_expand, body_expand, Silmaril.MLIRSSA.CF.entry]
  · funext T l
    let P (a : (vocab O).Ty) := Region d (vocab O) [a, layout I] (targets O D R)
    let Q (a : (vocab O).Ty) := SSA.Rgn (vocab O) [a, layout I] (targets O D R)
    change (tabulate P D (successor s g) l).expand = tabulate Q D (succBlock g) l
    rw [tabulate_map (P := P) (Q := Q) (fun r => r.expand)]
    simp only [successor_expand]

end Silmaril.Proofs.MLIRSSA.CF.Indexed
