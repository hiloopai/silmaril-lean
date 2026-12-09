module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LocShellResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms

@[expose] public section

/-! # Proofs: production resolution of the `LCall` family's bodies

See `Silmaril.Wasm.Wax.Full.Decompile.Param.LCallResolve.Thms` for the statements. Every step is
a merged closure lemma of `ResolvesBodyC` (#9867) or `ResolvesBodyL` (`LocShellResolve`), by
structural recursion on the tree and on the list of writes. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallResolveP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem const_lc (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Resolve.const (tconst t b) = .ok (lcConst t b) := by
  cases t
  · have h : Resolve.intBits 32 (Literal.intSpelling b) = .ok b.toNat :=
      Literal.intBits_intSpelling (N := 32) (by decide) b
    simp only [tconst, lcConst, Resolve.const, bind, Except.bind]
    rw [h]
    rfl
  · have h : Resolve.intBits 64 (Literal.intSpelling b) = .ok b.toNat :=
      Literal.intBits_intSpelling (N := 64) (by decide) b
    simp only [tconst, lcConst, Resolve.const, bind, Except.bind]
    rw [h]
    rfl

theorem tree {t : Silmaril.Wasm.IntType} {nf n : Nat} :
    ∀ c : LCTree t n, c.callsBelow nf = true → ResolvesBodyC nf n c.tcode c.bcode
  | .local k, _ => ResolvesBodyC.ofL (ResolvesBodyL.localGet k.isLt)
  | .lit b, _ => ResolvesBodyC.const (const_lc t b)
  | .bin o a b, h => by
    simp only [LCTree.callsBelow, Bool.and_eq_true] at h
    exact .append (.append (tree a h.1) (tree b h.2)) (.ofL (ResolvesBodyL.binOp n t o))
  | .call j a b, h => by
    simp only [LCTree.callsBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .append (.append (tree a h.1.2) (tree b h.2)) (.call h.1.1)

theorem writes {t : Silmaril.Wasm.IntType} {nf n : Nat} :
    ∀ ws : List (Fin n × LCTree t n), (∀ w ∈ ws, w.2.callsBelow nf = true) →
      ResolvesBodyC nf n
        (ws.flatMap fun w => w.2.tcode ++ [.localSet (.id (Convert.localName w.1.val))])
        (ws.flatMap fun w => w.2.bcode ++ [.localSet w.1.val])
  | [], _ => .ofL (ResolvesBodyL.nil n)
  | w :: ws, h => by
    simp only [List.flatMap_cons]
    exact .append (.append (tree w.2 (h w (by simp))) (.ofL (ResolvesBodyL.localSet w.1.isLt)))
      (writes ws fun x hx => h x (by simp [hx]))

theorem body {nf : Nat} (f : LCFn) (hc : f.callsBelow nf = true) :
    ResolvesBodyC nf (2 + f.nl) (lcTcode f) (lcBcode f) := by
  simp only [LCFn.callsBelow, Bool.and_eq_true, List.all_eq_true] at hc
  exact .append (writes f.ws hc.1) (tree f.e hc.2)

theorem toCore_const_lc (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Bridge.toCoreInstrs [.const (lcConst t b)] = .ok [.intConst t b] := by
  obtain ⟨bc, h1, h2⟩ := ResolvesBodyC.constInt (nf := 0) (n := 0) t b
  have h := ResolvesBodyC.unique h1 (ResolvesBodyC.const (const_lc t b))
  cases h
  exact h2

theorem toCore_tree {t : Silmaril.Wasm.IntType} {nf n : Nat} (hnf : nf ≤ 2 ^ 32)
    (hn : n ≤ 2 ^ 32) :
    ∀ c : LCTree t n, c.callsBelow nf = true → Bridge.toCoreInstrs c.bcode = .ok c.code
  | .local k, _ => toCore_localGet (by omega)
  | .lit b, _ => toCore_const_lc t b
  | .bin o a b, h => by
    simp only [LCTree.callsBelow, Bool.and_eq_true] at h
    exact toCore_app (toCore_app (toCore_tree hnf hn a h.1) (toCore_tree hnf hn b h.2))
      (toCore_binOp t o)
  | .call j a b, h => by
    simp only [LCTree.callsBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    exact toCore_app (toCore_app (toCore_tree hnf hn a h.1.2) (toCore_tree hnf hn b h.2))
      (toCore_call (by omega))

theorem toCore_writes {t : Silmaril.Wasm.IntType} {nf n : Nat} (hnf : nf ≤ 2 ^ 32)
    (hn : n ≤ 2 ^ 32) :
    ∀ ws : List (Fin n × LCTree t n), (∀ w ∈ ws, w.2.callsBelow nf = true) →
      Bridge.toCoreInstrs (ws.flatMap fun w => w.2.bcode ++ [.localSet w.1.val]) =
        .ok (ws.flatMap fun w => w.2.code ++ [.localSet ⟨Convert.idx w.1.val⟩])
  | [], _ => by simp [Bridge.toCoreInstrs]
  | w :: ws, h => by
    simp only [List.flatMap_cons]
    exact toCore_app (toCore_app (toCore_tree hnf hn w.2 (h w (by simp)))
      (toCore_localSet (by omega))) (toCore_writes hnf hn ws fun x hx => h x (by simp [hx]))

theorem toCore_body {nf : Nat} (hnf : nf ≤ 2 ^ 32) (f : LCFn) (hc : f.callsBelow nf = true) :
    Bridge.toCoreInstrs (lcBcode f) = .ok (lcCode f) := by
  have hn : 2 + f.nl ≤ 2 ^ 32 := Nat.le_of_lt f.bounded
  simp only [LCFn.callsBelow, Bool.and_eq_true, List.all_eq_true] at hc
  exact toCore_app (toCore_writes hnf hn f.ws hc.1) (toCore_tree hnf hn f.e hc.2)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallResolveP
