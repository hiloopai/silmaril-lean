module

public import Silmaril.SSA.Krishnaswami9BA.RA.LawsAlong.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.LawsAlong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/LawsAlong.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- `let x = a; k x` does not fault from `w` if `a` does not and `k x` does not after each step
of `a`. -/
theorem not_faults_bind_op {a : S.Act} {k : S.R a → Tree S.R X} {w : W} (h0 : M.step a w ≠ none)
    (hk : ∀ B x w', M.Step (Tree.op a) w B (Tree.ret x) w' → ¬ M.Faults (k x) w') :
    ¬ M.Faults (Tree.bind (Tree.op a) k) w :=
  proof_not_faults_bind_op h0 hk

/-- Two local actions, from a part that has two separate parts from each of which one of them does
not fault: the first and then the second do not fault. -/
theorem not_faults_two {a b : S.Act} {k : S.R a → S.R b → Tree S.R X}
    (hk : ∀ x y w, ¬ M.Faults (k x y) w) (la : M.LocalAct a) (lb : M.LocalAct b)
    {h_a h_b hab r h : W} (h0a : M.step a h_a ≠ none) (h0b : M.step b h_b ≠ none)
    (jab : Join h_a h_b hab) (jr : Join hab r h) :
    ¬ M.Faults (Tree.bind (Tree.op a) fun x => Tree.bind (Tree.op b) fun y => k x y) h :=
  proof_not_faults_two hk la lb h0a h0b jab jr

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- `c ; d` is supported by the names that support `c` and `d`. -/
theorem supports_bind_self {n : Finset 𝔸} {c : Tree S.R X} {d : X → Tree S.R Y}
    (hc : Supports (↑n : Set 𝔸) c) (hd : FunSupports (↑n : Set 𝔸) d) :
    Supports (↑n : Set 𝔸) (Tree.bind c d) :=
  proof_supports_bind_self hc hd

end Machine

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)
  {X : Type} [Nominal 𝔸 X]

variable {R}

theorem AgreeAt.symm {s : Finset 𝔸} {V : RA.View 𝔸} {c c' : Tree S.R X} {p : Mem}
    (h : R.AgreeAt s V c c' p) : R.AgreeAt s V c' c p :=
  AgreeAt.proof_symm h

/-- **(RA-Q) along a changing frame, from the SC rule.**  Two trees that show the same in the SC
machine from the erasure of the part, beside every environment with names, show the same,
erased, in the RA machine at a view that is current for the part, if neither faults from the
erasure of the part. -/
theorem agreeAt_of_agreeNom {s : Finset 𝔸} {V : RA.View 𝔸} {c c' : Tree S.R X} {p : Mem}
    (h : M.AgreeNom s c c' (R.erase p)) (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p))
    (hnf' : ¬ M.Faults c' (R.erase p)) (hsc : Supports (↑s : Set 𝔸) c)
    (hsc' : Supports (↑s : Set 𝔸) c') (hV : supp V ⊆ s) (hp : supp p ⊆ s) :
    R.AgreeAt s V c c' p :=
  proof_agreeAt_of_agreeNom h hc hnf hnf' hsc hsc' hV hp

end Over

/-! ## The heap rules at the standard model -/

open _root_.SSA.Std (SEOpD16)

section Std

variable {V : RA.View 𝔸} {p : Mem 𝔸} {n : Finset 𝔸} {l : 𝔸}

theorem supp_erase_le (hp : supp p ⊆ n) : supp (𝔸 := 𝔸) (erase p) ⊆ n :=
  proof_supp_erase_le hp

theorem mt_ne_none {f : SEOpD16} {v : (Std.asigD16 𝔸).Arg f} {w : Heap 𝔸}
    (h : (Std.machD16 𝔸).step ⟨f, v⟩ w ≠ none) :
    (Std.modelD16 𝔸).Mt.step (ActSig.Act.mk (S := (Std.modelD16 𝔸).sig) (.inl f) v) w ≠ none :=
  proof_mt_ne_none h

theorem supports_unit (n : Finset 𝔸) :
    Supports (↑n : Set 𝔸) (Tree.ret PUnit.unit : (Std.modelD16 𝔸).T PUnit) :=
  proof_supports_unit n

theorem supports_readT (hl : l ∈ n) :
    Supports (↑n : Set 𝔸) (Tree.op (Std.readAD16 l) : (Std.modelD16 𝔸).T (Val 𝔸)) :=
  proof_supports_readT hl

theorem supports_allocT {v : Val 𝔸} (hv : supp v ⊆ n) :
    Supports (↑n : Set 𝔸) (Tree.op (Std.allocAD16 v) : (Std.modelD16 𝔸).T 𝔸) :=
  proof_supports_allocT hv

/-- `read`, along a changing frame, in the RA machine: a read of a cell of the part, at a view
that is current for the part, is the last value. -/
theorem along_read {v : Val 𝔸} (hc : Cur V p) (hv : (erase p).val l = some v) (hV : supp V ⊆ n)
    (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V ((Std.modelD16 𝔸).act SEOpD16.read l) (Tree.ret v) p :=
  proof_along_read hc hv hV hp

/-- `write-same`, along a changing frame: a write of the last value of a cell of the part does
nothing that is seen. -/
theorem along_write_same {v : Val 𝔸} (hc : Cur V p) (hv : (erase p).val l = some v)
    (hV : supp V ⊆ n) (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V ((Std.modelD16 𝔸).act SEOpD16.write (l, v)) (Tree.ret PUnit.unit) p :=
  proof_along_write_same hc hv hV hp

/-- `write-write`, along a changing frame: of two writes to a cell of the part, the second is
seen. -/
theorem along_write_write {v v' : Val 𝔸} (hc : Cur V p) (hl : l ∈ p.dom) (hv : supp v ⊆ n)
    (hv' : supp v' ⊆ n) (hV : supp V ⊆ n) (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((Std.modelD16 𝔸).act SEOpD16.write (l, v)) fun _ => (Std.modelD16 𝔸).act SEOpD16.write (l, v'))
      ((Std.modelD16 𝔸).act SEOpD16.write (l, v')) p :=
  proof_along_write_write hc hl hv hv' hV hp

/-- `write-free`, along a changing frame: a write to a cell of the part that is then freed is
not seen. -/
theorem along_write_free {v : Val 𝔸} (hc : Cur V p) (hl : l ∈ p.dom) (hv : supp v ⊆ n)
    (hV : supp V ⊆ n) (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((Std.modelD16 𝔸).act SEOpD16.write (l, v)) fun _ => (Std.modelD16 𝔸).act SEOpD16.free l)
      ((Std.modelD16 𝔸).act SEOpD16.free l) p :=
  proof_along_write_free hc hl hv hV hp

/-- `alloc-write`, along a changing frame: a cell that is made and then written is made with the
value written. -/
theorem along_alloc_write {v v' : Val 𝔸} (hc : Cur V p) (hv : supp v ⊆ n) (hv' : supp v' ⊆ n)
    (hV : supp V ⊆ n) (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((Std.modelD16 𝔸).act SEOpD16.alloc v) fun x =>
        Tree.bind ((Std.modelD16 𝔸).act SEOpD16.write (x, v')) fun _ => Tree.ret x)
      ((Std.modelD16 𝔸).act SEOpD16.alloc v') p :=
  proof_along_alloc_write hc hv hv' hV hp

/-- `alloc-free`, along a changing frame: a cell that is made and then freed is not seen. -/
theorem along_alloc_free {v : Val 𝔸} (hc : Cur V p) (hv : supp v ⊆ n) (hV : supp V ⊆ n)
    (hp : supp p ⊆ n) :
    (overT 𝔸).AgreeAt n V
      (Tree.bind ((Std.modelD16 𝔸).act SEOpD16.alloc v) fun x => (Std.modelD16 𝔸).act SEOpD16.free x)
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
      (Tree.bind ((Std.modelD16 𝔸).act a.kind a.arg) fun x =>
        Tree.bind ((Std.modelD16 𝔸).act b.kind b.arg) fun y => Tree.ret (f x y))
      (Tree.bind ((Std.modelD16 𝔸).act b.kind b.arg) fun y =>
        Tree.bind ((Std.modelD16 𝔸).act a.kind a.arg) fun x => Tree.ret (f x y)) p :=
  proof_along_commute a b hf hc hsa hsb hV hp h0a h0b jab jr

end Std

end RAV

end SSA
