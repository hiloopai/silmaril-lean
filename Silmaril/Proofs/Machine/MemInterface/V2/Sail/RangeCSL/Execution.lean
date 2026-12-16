module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Execution.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Proofs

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
      (h.get x).map (fun b => (b.q, b.held)) := by
  by_cases hx : In c.dst c.count x
  · obtain ⟨b, hb⟩ := o.dst x hx
    simp only [after, patch, ite_eq_left hx, hb, Option.map_some, byte]
  · simp only [after, patch, ite_eq_right hx]

theorem inside (fresh : BitVec 8 → V) (o : OwnsCall h c) {v : Nat → V}
    (hv : Agrees h v) {i : Nat} (hi : i < c.count) :
    (after fresh c h).get (c.dst+i) = some (byte whole ((c.op.input fresh).get v i)) := by
  have hx : In c.dst c.count (c.dst+i) := by unfold In; omega
  simp only [after, patch, ite_eq_left hx, written_eq fresh o hv hx, Nat.add_sub_cancel_left]

theorem outside (fresh : BitVec 8 → V) {x : Nat} (hx : ¬ In c.dst c.count x) :
    (after fresh c h).get x = h.get x := by
  exact ite_eq_right hx

theorem fill_initialized {P : Type} {h : Heap (Bulk.Cell P)} {d n i : Nat} {v : Int}
    (hi : i < n) : (after Bulk.Cell.fresh ⟨d, .memset v, n⟩ h).get (d+i) =
      some (byte whole ⟨BitVec.ofInt 8 v, true, none⟩) := by
  exact ite_eq_left (show In d n (d+i) by unfold In; omega)

theorem copy_representation {P : Type} {h : Heap (Bulk.Cell P)} {v : Nat → Bulk.Cell P}
    {a i : Nat} (o : OwnsCall h c) (hv : Agrees h v) (e : c.op.source = some a)
    (hi : i < c.count) :
    (after Bulk.Cell.fresh c h).get (c.dst+i) = some (byte whole (v (a+i))) := by
  rw [inside _ o hv hi]
  cases op : c.op <;> simp [op, Bulk.Op.source] at e
  all_goals subst a; rfl

theorem handler_rule (M : Extension.Model I T E) (p : Bulk.Port T M.State V)
    (k : (Bulk.api m).Cmd) (t : T) (s : M.State) (ok : Bulk.Allowed (p.policy t s) k.val)
    (o : OwnsCall h k.val) (j : Join h f w) (hv : Agrees w (p.view s)) :
    (∀ r e u, (Bulk.attach m M p).extra t k r e s u ↔
      r = .ok k.val.dst ∧ e = (t,k.val,r) ∧ u = endpoint p k.val s) ∧
    Join (after p.fresh k.val h) f (after p.fresh k.val w) ∧
    Agrees (after p.fresh k.val w) (p.view (endpoint p k.val s)) := by
  obtain ⟨spec, _, hj, hv'⟩ := port_rule p t s ok o j hv
  refine ⟨?_, hj, hv'⟩
  intro r e u
  change (e = _ ∧ p.spec t k.val s = some (r,u)) ↔ _
  rw [spec]
  constructor
  · rintro ⟨he, eq⟩
    cases Option.some.inj eq
    exact ⟨rfl, he, rfl⟩
  · rintro ⟨rfl, he, rfl⟩
    exact ⟨he, rfl⟩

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
    Agrees (after p.fresh cmd.val w) (p.view (endpoint p cmd.val s)) := by
  obtain ⟨_, loop, hj, hv'⟩ := port_rule p t s ok o j hv
  refine ⟨?_, hj, hv'⟩
  intro r u
  rw [Bulk.SSA.eval_loop, decode]
  constructor
  · rintro ⟨cmd', e, run, val⟩
    cases Option.some.inj e
    rw [loop] at run
    exact ⟨val, (Prod.mk.inj (Option.some.inj run)).2.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨cmd, rfl, loop, rfl⟩

theorem sc_rule (policy : T → Mem → Bulk.Policy) (t : T) (s : Mem)
    {h f w : Heap (Option (BitVec 8))} (ok : Bulk.Allowed (Bulk.SC.checked (policy t s) s) c)
    (o : OwnsCall h c) (j : Join h f w) (hv : Agrees w s) :
    (∀ u, Bulk.SC.execution t c s u ↔ u = endpoint (Bulk.SC.port policy) c s) ∧
    Join (after some c h) f (after some c w) ∧
    Agrees (after some c w) (endpoint (Bulk.SC.port policy) c s) := by
  obtain ⟨spec, _, hj, hv'⟩ := port_rule (Bulk.SC.port policy) t s ok o j hv
  refine ⟨?_, hj, hv'⟩
  intro u
  rw [Bulk.SC.execution_iff policy t c s u ok, spec]
  exact ⟨fun e => (Prod.mk.inj (Option.some.inj e)).2.symm, fun e => by rw [e]⟩

theorem stable {p : Bulk.Port T S V} {s u : S} (run : Interference p f s g u)
    (j : Join h f w) (hv : Agrees w (p.view s)) :
    ∃ z, Join h g z ∧ Agrees z (p.view u) := by
  induction run generalizing w with
  | nil => exact ⟨w, j, hv⟩
  | cons t c o ok _ ih =>
    obtain ⟨guard, _, rfl⟩ := (Bulk.spec_ok _ _ _ _ _ _).mp ok
    obtain ⟨_, _, hj, hv'⟩ := port_rule p t _ guard o (join_comm j) hv
    exact ih (join_comm hj) hv'

theorem private_allowed (lo hi : Nat) (ordinary : Nat → Bool) (v : Mem) (c : Bulk.Call)
    (spans : ∀ a, a = c.dst ∨ c.op.source = some a →
      a < 2^64 ∧ a+c.count ≤ 2^64 ∧ lo ≤ a ∧ a+c.count ≤ hi ∧
      ∀ i, i < c.count → (v (a+i)).isSome = true ∧ ordinary (a+i) = true)
    (sep : ∀ a, c.op = .memcpy a → Bulk.disjoint c.dst a c.count = true) :
    Bulk.Allowed (Bulk.SC.checked (Bulk.SC.privateRegion lo hi ordinary) v) c := by
  let p := Bulk.SC.checked (Bulk.SC.privateRegion lo hi ordinary) v
  have valid (a : Nat) (e : a = c.dst ∨ c.op.source = some a) :
      p.valid p.writable a c.count = true := by
    obtain ⟨l, r, ll, rr, h⟩ := spans a e
    simp only [Bulk.valid_iff, p, Bulk.SC.checked, Bulk.SC.privateRegion, min_self,
      Bulk.SC.mapped, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    exact ⟨l, r, ⟨ll, rr⟩, fun i hi => (h i hi).1⟩
  refine ⟨valid _ (.inl rfl), fun a e => valid a (.inr e), sep, ?_⟩
  have plain (a : Nat) (e : a = c.dst ∨ c.op.source = some a) :
      (List.range c.count).all (fun i => ordinary (a+i)) = true :=
    List.all_eq_true.mpr fun i hi => ((spans a e).2.2.2.2 i (List.mem_range.mp hi)).2
  cases e : c.op.source with
  | none =>
    simp [Bulk.SC.checked, Bulk.SC.privateRegion]
    exact fun i hi => ((spans _ (.inl rfl)).2.2.2.2 i hi).2
  | some a =>
    simp [Bulk.SC.checked, Bulk.SC.privateRegion, plain a (.inr e)]
    exact fun i hi => ((spans _ (.inl rfl)).2.2.2.2 i hi).2

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Proofs
