module

public import Silmaril.SSA.MLIRSSA.CF.Blocks.Thms
public import Silmaril.SSA.MLIRSSA.Defs
public import Silmaril.SSA.IndexedProducts.Values

/-! Enumerating typed block labels and comparing their indexed and binary payloads. -/

@[expose] public section

namespace Silmaril.MLIRSSA.CF

open MLIR.Arith (Width Env)
open MLIR.Pure (OpSignature)
open MLIR.CF (Frame Edge Terminator Cfg)
open SSA.IndexedProducts (Variant splitVariant BSum sumEquiv)

variable {L K : List Width → Type} {D : List (List Width)} {Γ R I : List Width}
  {O : OpSignature}

/-- An enumeration or permutation must respect parameter profiles. -/
abbrev Relabel (L K : List Width → Type) := (A : List Width) → L A ≃ K A

namespace Relabel

variable (f : Relabel L K)

def inverse : Relabel K L := fun A => (f A).symm

def frame (x : Frame L) : Frame K := ⟨f _ x.label, x.args⟩

def edge (e : Edge L Γ) : Edge K Γ := ⟨f _ e.label, e.args⟩

def term : Terminator L R Γ → Terminator K R Γ
  | .br e => .br (edge f e)
  | .condBr x a b => .condBr x (edge f a) (edge f b)
  | .ret vs => .ret vs

def cfg (g : Cfg O L I R) : Cfg O K I R :=
  ⟨g.entry.mapTerm (term f), fun l => (g.block ((f _).symm l)).mapTerm (term f)⟩

end Relabel

def splitFrame (A : List Width) (D : List (List Width)) :
    Frame (Label (A :: D)) ≃ Env A ⊕ Frame (Label D) where
  toFun | ⟨.head, v⟩ => .inl v | ⟨.tail l, vs⟩ => .inr ⟨l, vs⟩
  invFun | .inl v => ⟨.head, v⟩ | .inr fr => ⟨.tail fr.label, fr.args⟩
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro (v | ⟨l, vs⟩) <;> rfl

/-- Internal destinations are a finite tagged family of heterogeneous packets. -/
def indexedFrames : (D : List (List Width)) →
    Frame (Label D) ≃ Variant (fun i => Payload (D.get i))
  | [] =>
    { toFun := fun fr => nomatch fr.label
      invFun := fun x => Fin.elim0 x.1
      left_inv := fun fr => nomatch fr.label
      right_inv := fun x => Fin.elim0 x.1 }
  | A :: D => (splitFrame A D).trans (((payloadEquiv A).sumCongr (indexedFrames D)).trans
      (splitVariant (fun i => Payload ((A :: D).get i))).symm)

/-- Compare the padded, newest-on-right lexical record with the unpadded
binary coproduct of block packets and a separate external result. -/
def binaryExits (ev : MLIR.Pure.Eval O) (D : List (List Width)) (R : List Width) :
    (interp ev).ty (SSA.lty (targets O D R)).erase ≃
      BSum (fun i => Payload (D.get i)) ⊕ Payload R :=
  (replyEquiv ev D R).symm.trans
    (((indexedFrames D).trans (sumEquiv _)).sumCongr (payloadEquiv R))

end Silmaril.MLIRSSA.CF
