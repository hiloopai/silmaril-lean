module

public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs

@[expose] public section

/-! # Rendering packed memory accesses

Reduce the call, cast and labelled immediates at their production precedences, then
compare the resulting strings as character lists. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Convert.Packed

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Convert

theorem render_packedLoad (n prec : Nat) (t : Wasm.IntType) (w : Wasm.PackSize) (s : Wasm.Signedness)
    (x : Wasm.MemIdx) (a : Wasm.MemArg) (p : Instr Loc) (addr : String)
    (hp : Render.expr n Render.pAssign p = .ok addr) :
    Render.expr n prec (packedLoad t w s x a p) =
      .ok (Render.paren (prec > Render.pAs)
        (s!"{memName x.toNat}.load{w.width}({addr}, offset: {a.offset.val}, align: {2 ^ a.align.val})" ++
         s!" as {Render.numType (intNumType t)}_{Render.signage (signage s)}")) := by
  simp [packedLoad, memoryAccess, mk, method, ident, L, Located.noLoc, Instr.noLoc, Instr.ofDesc,
    Render.expr, Render.exprs, Render.desc, hp, Render.isIntLit, Render.castType,
    Render.pPostfix, Render.pAs, bind, Except.bind, pure, Except.pure]
  congr 1
  rw [← String.toList_inj]
  simp [Render.paren, show ∀ z : String, toString z = z from fun _ => rfl]

theorem render_packedStore (n prec : Nat) (t : Wasm.IntType) (w : Wasm.PackSize)
    (x : Wasm.MemIdx) (a : Wasm.MemArg) (p v : Instr Loc) (addr value : String)
    (hp : Render.expr n Render.pAssign p = .ok addr)
    (hv : Render.expr n Render.pAssign v = .ok value) :
    Render.expr n prec (packedStore t w x a p v) =
      .ok (Render.paren (prec > Render.pPostfix)
        (s!"{memName x.toNat}.store{w.width}({addr}, ({value} : {Render.numType (intNumType t)}), " ++
         s!"offset: {a.offset.val}, align: {2 ^ a.align.val})")) := by
  cases t <;> simp [packedStore, memoryAccess, mk, method, ident, L, Located.noLoc,
    Instr.noLoc, Instr.ofDesc, Render.expr, Render.exprs, Render.desc, hp, hv, Render.isIntLit,
    numType, intNumType, Render.valType, Render.numType, bind, Except.bind, pure, Except.pure]
  all_goals
    congr 1
    rw [← String.toList_inj]
    simp [Render.paren, show ∀ z : String, toString z = z from fun _ => rfl]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Convert.Packed
