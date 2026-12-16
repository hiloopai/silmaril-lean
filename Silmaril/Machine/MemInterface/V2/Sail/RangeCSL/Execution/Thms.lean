module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Execution.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeCSL.Execution

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL

open Silmaril.SSA.RangeCSL _root_.SSA.SepAlg
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Tm)
open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom)
open Silmaril.X86.MemoryModel.Tso (Mem)

variable {V T S E Φ : Type} {h f g w : Heap V} {c : Bulk.Call} {m : Bulk.Mask}
variable {I : Interface.{0,0}}

theorem permissions_unchanged (fresh : BitVec 8 → V) (o : OwnsCall h c) (x : Nat) :
    ((after fresh c h).get x).map (fun b => (b.q, b.held)) =
      (h.get x).map (fun b => (b.q, b.held)) :=
  Proofs.permissions_unchanged fresh o x

theorem inside (fresh : BitVec 8 → V) (o : OwnsCall h c) {v : Nat → V}
    (hv : Agrees h v) {i : Nat} (hi : i < c.count) :
    (after fresh c h).get (c.dst+i) = some (byte whole ((c.op.input fresh).get v i)) :=
  Proofs.inside fresh o hv hi

theorem outside (fresh : BitVec 8 → V) {x : Nat} (hx : ¬ In c.dst c.count x) :
    (after fresh c h).get x = h.get x :=
  Proofs.outside fresh hx

theorem fill_initialized {P : Type} {h : Heap (Bulk.Cell P)} {d n i : Nat} {v : Int}
    (hi : i < n) : (after Bulk.Cell.fresh ⟨d, .memset v, n⟩ h).get (d+i) =
      some (byte whole ⟨BitVec.ofInt 8 v, true, none⟩) :=
  Proofs.fill_initialized hi

theorem copy_representation {P : Type} {h : Heap (Bulk.Cell P)} {v : Nat → Bulk.Cell P}
    {a i : Nat} (o : OwnsCall h c) (hv : Agrees h v) (e : c.op.source = some a)
    (hi : i < c.count) :
    (after Bulk.Cell.fresh c h).get (c.dst+i) = some (byte whole (v (a+i))) :=
  Proofs.copy_representation o hv e hi

theorem handler_rule (M : Extension.Model I T E) (p : Bulk.Port T M.State V)
    (k : (Bulk.api m).Cmd) (t : T) (s : M.State) (ok : Bulk.Allowed (p.policy t s) k.val)
    (o : OwnsCall h k.val) (j : Join h f w) (hv : Agrees w (p.view s)) :
    (∀ r e u, (Bulk.attach m M p).extra t k r e s u ↔
      r = .ok k.val.dst ∧ e = (t,k.val,r) ∧ u = endpoint p k.val s) ∧
    Join (after p.fresh k.val h) f (after p.fresh k.val w) ∧
    Agrees (after p.fresh k.val w) (p.view (endpoint p k.val s)) :=
  Proofs.handler_rule M p k t s ok o j hv

theorem ssa_rule (M : Extension.Model I T E) (p : Bulk.Port T M.State V) (t : T)
    (base : Bulk.SSA.Instr Φ M.State) (k : Bulk.SSA.Prim m) (d x n : Nat) (env : Env Atom)
    (s : M.State) (cmd : (Bulk.api m).Cmd)
    (decode : Bulk.SSA.decode k (.pair (env d) (.pair (env x) (env n))) = some cmd)
    (ok : Bulk.Allowed (p.policy t s) cmd.val) (o : OwnsCall h cmd.val)
    (j : Join h f w) (hv : Agrees w (p.view s)) :
    (∀ (r : Value Atom) u, Tm.Eval (Bulk.SSA.instr (Bulk.attach m M p) t base)
      env (Bulk.SSA.lower k d x n) s r u ↔
      r = Bulk.SSA.result cmd.val.dst ∧ u = endpoint p cmd.val s) ∧
    Join (after p.fresh cmd.val h) f (after p.fresh cmd.val w) ∧
    Agrees (after p.fresh cmd.val w) (p.view (endpoint p cmd.val s)) :=
  Proofs.ssa_rule M p t base k d x n env s cmd decode ok o j hv

theorem sc_rule (policy : T → Mem → Bulk.Policy) (t : T) (s : Mem)
    {h f w : Heap (Option (BitVec 8))} (ok : Bulk.Allowed (Bulk.SC.checked (policy t s) s) c)
    (o : OwnsCall h c) (j : Join h f w) (hv : Agrees w s) :
    (∀ u, Bulk.SC.execution t c s u ↔ u = endpoint (Bulk.SC.port policy) c s) ∧
    Join (after some c h) f (after some c w) ∧
    Agrees (after some c w) (endpoint (Bulk.SC.port policy) c s) :=
  Proofs.sc_rule policy t s ok o j hv

theorem stable {p : Bulk.Port T S V} {s u : S} (run : Interference p f s g u)
    (j : Join h f w) (hv : Agrees w (p.view s)) :
    ∃ z, Join h g z ∧ Agrees z (p.view u) :=
  Proofs.stable run j hv

theorem private_allowed (lo hi : Nat) (ordinary : Nat → Bool) (v : Mem) (c : Bulk.Call)
    (spans : ∀ a, a = c.dst ∨ c.op.source = some a →
      a < 2^64 ∧ a+c.count ≤ 2^64 ∧ lo ≤ a ∧ a+c.count ≤ hi ∧
      ∀ i, i < c.count → (v (a+i)).isSome = true ∧ ordinary (a+i) = true)
    (sep : ∀ a, c.op = .memcpy a → Bulk.disjoint c.dst a c.count = true) :
    Bulk.Allowed (Bulk.SC.checked (Bulk.SC.privateRegion lo hi ordinary) v) c :=
  Proofs.private_allowed lo hi ordinary v c spans sep

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL
