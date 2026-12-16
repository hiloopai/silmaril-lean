module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.CSL.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.CSL.Proofs

open Silmaril.SSA.SeparationInstitution
open Silmaril.SSA.RangeCSL (Agrees)
open _root_.SSA.SepAlg (Join emp)

variable {T L : Type} {m : Bulk.Mask} {g : Guard T L} {t : T} {c : (bulkAPI m).Cmd}
    {s u : Alloc.Heap × L} {h f w : Shares}

private theorem domain (ht : u.1.table = s.1.table) (hl : u.2 = s.2)
    (a : allowed g t c s) : allowed g t c u := by
  rcases s with ⟨⟨_, _⟩, _⟩
  rcases u with ⟨⟨_, _⟩, _⟩
  cases ht
  cases hl
  exact a

theorem triple (a : allowed g t c s) (o : RangeCSL.OwnsCall h c.2.val) :
    (process g t c).Triple (bank s) {h} (fun _ => {post c h}) := by
  let : _root_.SSA.SepAlg resource.carrier := inferInstanceAs (_root_.SSA.SepAlg Shares)
  let A : Bool → Set Shares := fun done => if done then {post c h} else {h}
  refine ⟨A, fun _ x => x, ?_, ?_, ?_⟩
  · rintro _ _ rfl
    exact fun _ x => x
  · rintro _ u w F ⟨v, _, j, ⟨_, f, k, own, _⟩, rfl, ht, hl⟩ ⟨rfl, r, e, y, run, bad⟩
    have same := _root_.SSA.SepAlg.join_func j (_root_.SSA.SepAlg.join_emp v)
    subst w
    change _ = h at own
    subst_vars
    have ok := (Bulk.spec_ok (port g c.1) t c.2.val u
      (RangeCSL.endpoint (port g c.1) c.2.val u) c.2.val.dst).mpr ⟨domain ht hl a, rfl, rfl⟩
    have reply := (Prod.mk.inj (Option.some.inj (run.2.symm.trans ok))).1
    exact bad.elim (fun b => b reply) (fun b => b (RangeCSL.owns_join k o))
  · rintro _ u w _ y z F ⟨v, _, j, ⟨_, f, k, own, hf⟩, rfl, ht, hl⟩
      ⟨rfl, rfl, _, _, ⟨_, run⟩, rfl⟩
    have same := _root_.SSA.SepAlg.join_func j (_root_.SSA.SepAlg.join_emp v)
    subst w
    change _ = h at own
    subst_vars
    obtain ⟨table, locks⟩ := bulk_frame run
    exact ⟨_, emp, _root_.SSA.SepAlg.join_emp _,
      ⟨_, f, RangeCSL.after_frame some k o, rfl, hf⟩, rfl, table.trans ht, locks.trans hl⟩

theorem realized (a : allowed g t c s) (o : RangeCSL.OwnsCall h c.2.val)
    (j : Join h f w) (hv : Agrees w s.1.bytes) :
    let u := RangeCSL.endpoint (port g c.1) c.2.val s
    (process g t c).step false s w true u (post c w) ∧
    (port g c.1).loop t c.2.val s = some (.ok c.2.val.dst, u) ∧
    Join (post c h) f (post c w) ∧ Agrees (post c w) u.1.bytes := by
  obtain ⟨spec, loop, j', hv'⟩ := RangeCSL.port_rule (port g c.1) t s a o j hv
  exact ⟨⟨rfl, rfl, hv, RangeCSL.owns_join j o, ⟨_, rfl, spec⟩, rfl⟩, loop, j', hv'⟩

theorem ssa_iff {B : Interface.{0, 0}} {G : Type} (p : Alloc.Policy)
    (locks : Control.Handler B T G (Alloc.Heap × L))
    (hv : Agrees w s.1.bytes) (o : RangeCSL.OwnsCall w c.2.val) :
    Dialect.runs (realize.obj (withBulk p g locks m))
      (Dialect.compile (Γ := []) [letter t c]) PUnit.unit s u ↔
      (process g t c).step false s w true u (post c w) := by
  refine (Dialect.compile_iff ..).trans ?_
  constructor
  · rintro ⟨v, run, rfl⟩
    exact ⟨rfl, rfl, hv, o, ⟨_, run⟩, rfl⟩
  · rintro ⟨_, _, _, _, ⟨_, _, spec⟩, _⟩
    exact ⟨u, ⟨rfl, spec⟩, rfl⟩

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.CSL.Proofs
