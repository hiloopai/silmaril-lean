module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBody.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnOutput.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LocShellResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms

@[expose] public section

/-! # Proofs: the explicit resolved body of a `KTree`

See `Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBody.Thms` for the statements. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem const_k (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Resolve.const (tconst t b) = .ok (kIntConst t b) := by
  cases t
  · have h : Resolve.intBits 32 (Literal.intSpelling b) = .ok b.toNat :=
      Literal.intBits_intSpelling (N := 32) (by decide) b
    simp only [tconst, kIntConst, Resolve.const, bind, Except.bind]
    rw [h]
    rfl
  · have h : Resolve.intBits 64 (Literal.intSpelling b) = .ok b.toNat :=
      Literal.intBits_intSpelling (N := 64) (by decide) b
    simp only [tconst, kIntConst, Resolve.const, bind, Except.bind]
    rw [h]
    rfl

theorem tree {t : Silmaril.Wasm.IntType} {nf n : Nat} (hn : 2 ≤ n) :
    ∀ c : KTree t, c.callsBelow nf = true → ResolvesBodyC nf n c.tcode c.bcode
  | .param k, _ => ResolvesBodyC.ofL (ResolvesBodyL.localGet (by omega))
  | .lit b, _ => ResolvesBodyC.const (const_k t b)
  | .bin o a b, h => by
    simp only [KTree.callsBelow, Bool.and_eq_true] at h
    exact .append (.append (tree hn a h.1) (tree hn b h.2)) (.ofL (ResolvesBodyL.binOp n t o))
  | .call j a b, h => by
    simp only [KTree.callsBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .append (.append (tree hn a h.1.2) (tree hn b h.2)) (.call h.1.1)

theorem toCore_tree {t : Silmaril.Wasm.IntType} {nf : Nat} (hnf : nf ≤ 2 ^ 32) (c : KTree t)
    (hc : c.callsBelow nf = true) : Bridge.toCoreInstrs c.bcode = .ok c.code := by
  obtain ⟨bb, h1, h2⟩ := ResolvesBodyC.ktree (n := 2) (le_refl 2) hnf c hc
  rw [ResolvesBodyC.unique (tree (le_refl 2) c hc) h1]
  exact h2

theorem resolve_k (fs : List (String × KFn))
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) (R : MFn → List Target.BInstr)
    (hR : ∀ p ∈ fs, R (kmfn p.2) = p.2.2.bcode) :
    Resolve.module_ {} (ktreesLowered fs) =
      .ok (multiOutput (fs.map fun p => (p.1, kmfn p.2)) R) := by
  rw [ktreesLowered_eq_multi]
  refine resolve_multiLowered_output _ R fun q hq => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  simp only [List.length_map]
  rw [hR p hp]
  exact tree (by simp [kmfn]) p.2.2 (hc p hp)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyP
