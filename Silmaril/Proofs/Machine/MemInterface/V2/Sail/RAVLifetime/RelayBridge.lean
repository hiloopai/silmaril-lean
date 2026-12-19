module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.RelayDefs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayControl
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayRaw
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Clocks
import all Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Checked

/-! Instance of the cut-by-cut coupling for the two typed serial programs. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs
open Silmaril.X86.MemoryModel.Tso (Byte Execution)
open _root_.SSA (Val)
open _root_.SSA.RAV (Views erase)
open SchedulerRA (value)
open LifetimeOwnership
open RAVLifetime.Proofs (same load split_word)
variable {a : Nat} {c : Cell} {z : Data} {g : History} {V : View} {b v : Byte}
    {ps : List Job} {es : List Event} {τ : RAVLifetime.Pool (Val Nat)} {h k : Alloc.Heap}

theorem mask (ds : List Byte) (h : Alloc.Heap) : (entry b ds g h).ledger.heap h.bytes = h := by
  cases h
  dsimp only [entry, Ledger.heap]
  simp

variable (ok : Handoff.Compatible (SSA.RAV.erase g) h a)
    (ns : Reserve (initial V g) ⟨a, h.table.next⟩ ps)
include ok ns

theorem raw_iff_coupled :
    Execution Step ((target b (ps.map Prod.snd), Views.init V), g)
      (binders (relay ⟨a, h.table.next⟩ b (last b ps) ps)) ((τ, z.views), z.mem) ↔
    ∃ q, Coupled (entry b (ps.map Prod.snd) g h) h (target b (ps.map Prod.snd)) (initial V g)
      (relay ⟨a, h.table.next⟩ b (last b ps) ps) q (Handoff.result h) τ z ∧
      q.site.pool.Done (value (last b ps)) ∧ τ.Done (value (last b ps)) := by
  constructor
  · intro raw
    obtain ⟨r, o, table, ret⟩ := Old.script ok ns b (last b ps)
    obtain ⟨run, done⟩ := recover ns.workers raw
    obtain ⟨n, path⟩ := couple (m := h.bytes) (by rw [mask]; exact ok.bytes) o run
    rw [mask] at path
    obtain ⟨_, _, out⟩ := (raw_iff ns.address ns.workers).1 ⟨τ, raw⟩
    have eq := path.forget.2.2.2
    rw [out] at eq
    have bytes : (r.ledger.heap n).bytes = h.bytes := by
      funext x
      have e := (eq x).symm.trans (ok.bytes x)
      cases u : (r.ledger.heap n).bytes x <;> cases v : h.bytes x <;> rw [u, v] at e
      · cases e
      · cases e
      · exact congrArg some (BitVec.eq_of_toNat_eq (Val.num.inj (Option.some.inj e)))
    have result : r.ledger.heap n = Handoff.result h := congrArg₂ Alloc.Heap.mk bytes table
    exact ⟨r, result ▸ path, ret, done⟩
  · rintro ⟨_, path, _⟩
    exact RAVLifetime.project path.forget.2.2.1

theorem complete (b : Byte) :
    ∃ q τ z, Coupled (entry b (ps.map Prod.snd) g h) h (target b (ps.map Prod.snd)) (initial V g)
      (relay ⟨a, h.table.next⟩ b (last b ps) ps) q (Handoff.result h) τ z ∧
      q.site.pool.Done (value (last b ps)) ∧ τ.Done (value (last b ps)) := by
  let t : Time := ⟨ps.length + 1, by omega⟩
  obtain ⟨τ, raw⟩ := (raw_iff (b := b) (z := initial (V.set a t) g) ns.address ns.workers).2
    ⟨t, Nat.lt_succ_self _, rfl⟩
  obtain ⟨q, path, ret⟩ := (raw_iff_coupled ok ns).1 raw
  exact ⟨q, τ, _, path, ret⟩

theorem prefix_iff_coupled (pre : es <+: relay ⟨a, h.table.next⟩ b (last b ps) ps) :
    Execution Step ((target b (ps.map Prod.snd), Views.init V), g) (binders es) ((τ, z.views), z.mem) ↔
    ∃ q k, Coupled (entry b (ps.map Prod.snd) g h) h (target b (ps.map Prod.snd))
      (initial V g) es q k τ z := by
  constructor
  · intro raw
    have run := recover_prefix ns.workers pre raw
    obtain ⟨ys, hy⟩ := pre
    obtain ⟨_, full, _⟩ := Old.script ok ns b (last b ps)
    rw [← hy] at full
    obtain ⟨_, offers, _⟩ := split_word full
    obtain ⟨_, path⟩ := couple (m := h.bytes) (by rw [mask]; exact ok.bytes) offers run
    rw [mask] at path
    exact ⟨_, _, path⟩
  · rintro ⟨_, _, path⟩
    exact RAVLifetime.project path.forget.2.2.1

theorem checked_prefix (pre : es <+: relay ⟨a, h.table.next⟩ b (last b ps) ps) :
    Checked b (ps.map Prod.snd) g h es k ↔
    ∃ q τ z, Coupled (entry b (ps.map Prod.snd) g h) h (target b (ps.map Prod.snd))
      (initial V g) es q k τ z := by
  constructor
  · rintro ⟨_, _, calls⟩
    obtain ⟨ys, hy⟩ := pre
    obtain ⟨_, _, _, full, _⟩ := complete ok ns b
    rw [← hy] at full
    obtain ⟨_, _, _, _, path, _⟩ := full.split
    exact ⟨_, _, _, same path.forget.2.1 calls ▸ path⟩
  · rintro ⟨_, _, _, path⟩
    exact ⟨_, path.forget.1, path.forget.2.1⟩

omit ok ns in
private theorem suffix_eq (ps : List Job) (v : Byte) :
    suffix c v ps = ps.flatMap (round c) ++ [.read 0 c v, .free 0 c, .sync 0 .finish] := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change round c p ++ suffix c v ps = _
    rw [ih, List.flatMap_cons, List.append_assoc]

theorem checked_iff (v : Byte) :
    Checked b (ps.map Prod.snd) g h (relay ⟨a, h.table.next⟩ b v ps) k ↔
      v = last b ps ∧ k = Handoff.result h := by
  obtain ⟨_, _, _, path, _⟩ := complete ok ns b
  obtain ⟨o, calls, _⟩ := path.forget
  constructor
  · rintro ⟨_, _, other⟩
    have eq : v = last b ps := by
      let c : Cell := ⟨a, h.table.next⟩
      unfold relay at calls other
      rw [suffix_eq] at calls other
      exact load (es := .alloc 0 c b :: ps.flatMap (round c)) (t := 0) (c := c) other calls
    subst v
    exact ⟨rfl, same other calls⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, o, calls⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Proofs
