module

public import Silmaril.SSA.Krishnaswami.Model.RAState.Hist.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Model.RAState.Store

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAState.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.RA

open Nom SepAlg

namespace Store

variable {𝔸 𝕍 : Type}

theorem ext_val {h h' : Store 𝔸 𝕍} (e : h.val = h'.val) : h = h' :=
  proof_ext_val e

@[simp] theorem empty_val (a : 𝔸) : (empty : Store 𝔸 𝕍).val a = none :=
  proof_empty_val a

variable [DecidableEq 𝔸]

theorem union_val (h g : Store 𝔸 𝕍) (a : 𝔸) : (union h g).val a = (h.val a).or (g.val a) :=
  proof_union_val h g a

theorem union_comm {h g : Store 𝔸 𝕍} (hd : ∀ a, h.val a = none ∨ g.val a = none) :
    union h g = union g h :=
  proof_union_comm hd

theorem union_assoc (a b c : Store 𝔸 𝕍) : union (union a b) c = union a (union b c) :=
  proof_union_assoc a b c

theorem put_val (w : Store 𝔸 𝕍) (a : 𝔸) (o : Option (Cell 𝔸 𝕍)) (x : 𝔸) :
    (w.put a o).val x = if x = a then o else w.val x :=
  proof_put_val w a o x

@[simp] theorem put_val_self (w : Store 𝔸 𝕍) (a : 𝔸) (o : Option (Cell 𝔸 𝕍)) :
    (w.put a o).val a = o :=
  proof_put_val_self w a o

theorem put_val_ne (w : Store 𝔸 𝕍) {a x : 𝔸} (o : Option (Cell 𝔸 𝕍)) (h : x ≠ a) :
    (w.put a o).val x = w.val x :=
  proof_put_val_ne w o h

variable [Nominal 𝔸 𝕍]

omit [DecidableEq 𝔸] in
@[simp] theorem smul_val (π : FinPerm 𝔸) (w : Store 𝔸 𝕍) (a : 𝔸) :
    (π • w).val a = π • w.val (π⁻¹ a) :=
  proof_smul_val π w a

omit [DecidableEq 𝔸] in
theorem smul_val_apply (π : FinPerm 𝔸) (w : Store 𝔸 𝕍) (a : 𝔸) :
    (π • w).val (π a) = π • w.val a := by
  rw [smul_val, FinPerm.inv_apply_self]

instance : Nominal 𝔸 (Store 𝔸 𝕍) where
  one_smul w := ext_val (funext fun a => by
    rw [smul_val, inv_one, FinPerm.one_apply, one_smul])
  mul_smul π σ w := ext_val (funext fun a => by
    rw [smul_val, smul_val, smul_val, mul_inv_rev, FinPerm.mul_apply, mul_smul])
  exists_supports := by exact proof_exists_supports

theorem smul_union (π : FinPerm 𝔸) (h g : Store 𝔸 𝕍) :
    π • union h g = union (π • h) (π • g) :=
  proof_smul_union π h g

theorem smul_put (π : FinPerm 𝔸) (w : Store 𝔸 𝕍) (a : 𝔸) (o : Option (Cell 𝔸 𝕍)) :
    π • w.put a o = (π • w).put (π a) (π • o) :=
  proof_smul_put π w a o

instance : NomSepAlg 𝔸 (Store 𝔸 𝕍) where
  Join := IsJoin
  emp := empty
  join_comm := fun ⟨hd, e⟩ => ⟨fun a => (hd a).symm, e.trans (union_comm hd)⟩
  join_assoc := by exact proof_join_assoc
  join_emp h := ⟨fun _ => Or.inr rfl, ext_val (funext fun a => by
    show h.val a = (h.val a).or none
    cases h.val a <;> rfl)⟩
  join_func := fun ⟨_, e⟩ ⟨_, e'⟩ => e.trans e'.symm
  join_cancel := by exact proof_join_cancel
  join_smul := by exact proof_join_smul

end Store

end SSA.RA
