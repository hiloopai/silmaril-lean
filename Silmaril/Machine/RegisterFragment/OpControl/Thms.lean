module

public import Silmaril.Machine.RegisterFragment.OpControl.Defs

/-!
# Opcode-partial address-aware fragments: the squares

* **Total inclusion is fully faithful**: `Full` and `Faithful` instances of `CFrag.toOp`, from
  `CFrag.toOpFullyFaithful`. `OpCFrag.supportAdjunction : support ⊣ CFrag.toOp` is in `Defs`.
* **Inclusion square, on the nose**:
  `CFrag.toOp_comp_forget : CFrag.toOp ⋙ OpCFrag.forget = CFrag.forget ⋙ Frag.toOp`.
* **Support square, up to natural isomorphism**:
  `OpCFrag.supportForgetNatIso : support ⋙ CFrag.forget ≅ forget ⋙ OpFrag.support` (`Defs`);
  its components are identity-framed relabellings of supported opcodes
  (`OpCFrag.supportForgetIso_hom_reindex`, `…_frame`). It is not an equality: the supported
  opcodes of `forget X` are a subtype over a different `Option.isSome` proposition.
* `OpCFrag.forget_obj_sem_eq_none_iff`: forgetting the address keeps unsupported opcodes
  unsupported, and no others.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFragment

open CategoryTheory

universe u

variable {M : Type u → Type u} [Functor M] [LawfulFunctor M]

instance : (CFrag.toOp (M := M)).Full := CFrag.toOpFullyFaithful.full
instance : (CFrag.toOp (M := M)).Faithful := CFrag.toOpFullyFaithful.faithful

/-- **Inclusion square**: including every opcode commutes with forgetting the address. -/
theorem CFrag.toOp_comp_forget :
    CFrag.toOp ⋙ OpCFrag.forget = CFrag.forget ⋙ (Frag.toOp (M := M)) := rfl

@[simp] theorem OpCFrag.supportHomEquiv_reindex {X : OpCFrag M} {Y : CFrag M}
    (g : OpCFrag.support.obj X ⟶ Y) (j : Y.Inst) :
    (OpCFrag.supportHomEquiv X Y g).reindex j = (g.reindex j).1 := rfl

@[simp] theorem OpCFrag.supportForgetIso_hom_reindex (X : OpCFrag M)
    (j : (OpFrag.support.obj (OpCFrag.forget.obj X)).Inst) :
    ((OpCFrag.supportForgetIso X).hom.reindex j).1 = j.1 := rfl

@[simp] theorem OpCFrag.supportForgetIso_hom_frame (X : OpCFrag M) :
    (OpCFrag.supportForgetIso X).hom.frame = RegisterFrame.id X.State := rfl

@[simp] theorem OpCFrag.forget_map_reindex {X Y : OpCFrag M} (f : X ⟶ Y) :
    (OpCFrag.forget.map f).reindex = f.reindex := rfl

@[simp] theorem OpCFrag.forget_map_frame {X Y : OpCFrag M} (f : X ⟶ Y) :
    (OpCFrag.forget.map f).frame = f.frame := rfl

/-- Forgetting the address keeps exactly the unsupported opcodes unsupported. -/
theorem OpCFrag.forget_obj_sem_eq_none_iff (X : OpCFrag M) (i : X.Inst) :
    (OpCFrag.forget.obj X).sem i = none ↔ X.sem i = none :=
  Option.map_eq_none_iff

end Silmaril.Machine.RegisterFragment
