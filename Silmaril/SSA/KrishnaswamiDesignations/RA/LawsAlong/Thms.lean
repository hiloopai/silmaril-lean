module

public import Silmaril.SSA.Krishnaswami9BA.RA.LawsAlong.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlong.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.RA.LawsAlong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/LawsAlong.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

universe u

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

namespace RAV

open _root_.SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The heap rules at the standard model -/

open _root_.SSA.Std (SEOpD16)

section Std

variable {V : RA.View 𝔸} {p : Mem 𝔸} {n : Finset 𝔸} {l : 𝔸}

theorem mt_ne_none {f : SEOpD16} {v : (Std.asigD16 𝔸).Arg f} {w : Heap 𝔸}
    (h : (Std.machD16 𝔸).step ⟨f, v⟩ w ≠ none) :
    (SC.Std.model 𝔸).Mt.step (ActSig.Act.mk (S := (SC.Std.model 𝔸).sig) (.inl f) v) w ≠ none :=
  proof_mt_ne_none h

theorem supports_unit (n : Finset 𝔸) :
    Supports (↑n : Set 𝔸) (Tree.ret PUnit.unit : (SC.Std.model 𝔸).T PUnit) :=
  proof_supports_unit n

theorem supports_readT (hl : l ∈ n) :
    Supports (↑n : Set 𝔸) (Tree.op (SC.Std.readA l) : (SC.Std.model 𝔸).T (Val 𝔸)) :=
  proof_supports_readT hl

theorem supports_allocT {v : Val 𝔸} (hv : supp v ⊆ n) :
    Supports (↑n : Set 𝔸) (Tree.op (SC.Std.allocA v) : (SC.Std.model 𝔸).T 𝔸) :=
  proof_supports_allocT hv

/-- `read`, along a changing frame, in the RA machine: a read of a cell of the part, at a view
that is current for the part, is the last value. -/
theorem along_read {v : Val 𝔸} (hc : Cur V p) (hv : (erase p).val l = some v) (hV : supp V ⊆ n)
    (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V ((SC.Std.model 𝔸).act SEOpD16.read l) (Tree.ret v) p :=
  proof_along_read hc hv hV hp

/-- `write-same`, along a changing frame: a write of the last value of a cell of the part does
nothing that is seen. -/
theorem along_write_same {v : Val 𝔸} (hc : Cur V p) (hv : (erase p).val l = some v)
    (hV : supp V ⊆ n) (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V ((SC.Std.model 𝔸).act SEOpD16.write (l, v)) (Tree.ret PUnit.unit) p :=
  proof_along_write_same hc hv hV hp

/-- `write-write`, along a changing frame: of two writes to a cell of the part, the second is
seen. -/
theorem along_write_write {v v' : Val 𝔸} (hc : Cur V p) (hl : l ∈ p.dom) (hv : supp v ⊆ n)
    (hv' : supp v' ⊆ n) (hV : supp V ⊆ n) (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((SC.Std.model 𝔸).act SEOpD16.write (l, v)) fun _ => (SC.Std.model 𝔸).act SEOpD16.write (l, v'))
      ((SC.Std.model 𝔸).act SEOpD16.write (l, v')) p :=
  proof_along_write_write hc hl hv hv' hV hp

/-- `write-free`, along a changing frame: a write to a cell of the part that is then freed is
not seen. -/
theorem along_write_free {v : Val 𝔸} (hc : Cur V p) (hl : l ∈ p.dom) (hv : supp v ⊆ n)
    (hV : supp V ⊆ n) (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((SC.Std.model 𝔸).act SEOpD16.write (l, v)) fun _ => (SC.Std.model 𝔸).act SEOpD16.free l)
      ((SC.Std.model 𝔸).act SEOpD16.free l) p :=
  proof_along_write_free hc hl hv hV hp

/-- `alloc-write`, along a changing frame: a cell that is made and then written is made with the
value written. -/
theorem along_alloc_write {v v' : Val 𝔸} (hc : Cur V p) (hv : supp v ⊆ n) (hv' : supp v' ⊆ n)
    (hV : supp V ⊆ n) (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((SC.Std.model 𝔸).act SEOpD16.alloc v) fun x =>
        Tree.bind ((SC.Std.model 𝔸).act SEOpD16.write (x, v')) fun _ => Tree.ret x)
      ((SC.Std.model 𝔸).act SEOpD16.alloc v') p :=
  proof_along_alloc_write hc hv hv' hV hp

/-- `alloc-free`, along a changing frame: a cell that is made and then freed is not seen. -/
theorem along_alloc_free {v : Val 𝔸} (hc : Cur V p) (hv : supp v ⊆ n) (hV : supp V ⊆ n)
    (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((SC.Std.model 𝔸).act SEOpD16.alloc v) fun x => (SC.Std.model 𝔸).act SEOpD16.free x)
      (Tree.ret PUnit.unit) p :=
  proof_along_alloc_free hc hv hV hp

/-- `commute`, along a changing frame: two actions of the standard model, from a part that has two
separate parts from the erasure of each of which one of them does not fault, can be done in either
order. -/
theorem along_commute {Z : Type} [Nominal 𝔸 Z] (a b : (Std.asigD16 𝔸).Act)
    {f : (Std.asigD16 𝔸).R a → (Std.asigD16 𝔸).R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {p_a p_b pab r : Mem 𝔸}
    (hc : Cur V p) (hsa : supp a ⊆ n) (hsb : supp b ⊆ n) (hV : supp V ⊆ n) (hp : supp p ⊆ n)
    (h0a : (Std.machD16 𝔸).step a (erase p_a) ≠ none) (h0b : (Std.machD16 𝔸).step b (erase p_b) ≠ none)
    (jab : Join p_a p_b pab) (jr : Join pab r p) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((SC.Std.model 𝔸).act a.kind a.arg) fun x =>
        Tree.bind ((SC.Std.model 𝔸).act b.kind b.arg) fun y => Tree.ret (f x y))
      (Tree.bind ((SC.Std.model 𝔸).act b.kind b.arg) fun y =>
        Tree.bind ((SC.Std.model 𝔸).act a.kind a.arg) fun x => Tree.ret (f x y)) p :=
  proof_along_commute a b hf hc hsa hsb hV hp h0a h0b jab jr

end Std

end RAV

end SSA.Designated
