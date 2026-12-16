module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Thms

/-! A growth request admits both refusal and success from the same store. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Proofs

open Core

variable {H : Type} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {v : Cell}

private theorem plan_push (sp : im (.hdr .sp) = 4095) :
    (pushCmd .growing).plan im [v] = .commit (some 4095)
      [(.slot .data 4095, v), (.hdr .sp, 4096)] := by
  simp only [pushCmd, pushCell, Cmd.plan, Step.sp, Term.eval, sp, snapshot, List.map_cons,
    List.map_nil, Dest.eval, next, Option.map_some]
  rfl

theorem push_boundary
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im) (hp : mi.pages = 1)
    (cap : Memory.CanGrow mi 1) (sp : im (.hdr .sp) = 4095)
    (ha : f.locals.take 1 = [some (.i32 v)]) :
    ∃ out : MemInst, out.pages = 2 ∧
      Memory.Rep out ((im.put (.slot .data 4095) v).put (.hdr .sp) 4096) ∧
      ∀ t g (r : Result),
        Steps (.spec false {}) host ⟨s, f, expression (pushBody .growing)⟩ ⟨t, g, r.toAdmin⟩ ↔
          g = f ∧ ((t = s ∧ r = .values [.i32 (-7)]) ∨
            (t = s.setMem ma out ∧ r = .values [.i32 0])) := by
  let ws : List (Loc × Cell) := [(.slot .data 4095, v), (.hdr .sp, 4096)]
  obtain ⟨mid, hg⟩ : ∃ mid, mi.grow? 1 = some mid := Option.ne_none_iff_exists'.mp
    (fun h => (hr.grow_none_iff 1).mp h cap)
  have short : mi.pages < Room.required 4095 := by rw [hp]; decide
  have delta : Room.required 4095 - mi.pages = 1 := by rw [hp]; decide
  have grant : Room.Grant (.spec false {}) ma mi 4095 (some mid) :=
    .grow short (by rw [delta]; exact hg) trivial
  have refused : Room.Grant (.spec false {}) ma mi 4095 none := .fail short (.inl trivial)
  have pages : mid.pages = 2 := by rw [grant.pages, hp]; decide
  have fit : ∀ w ∈ ws, w.1.fits mid.pages := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | h
    · exact grant.slot_fits .data
    · obtain rfl := List.mem_singleton.mp h
      exact Loc.hdr_fits .sp (hr.grow hg).1.positive
  obtain ⟨out, written⟩ := writeMem_exists (hr.grow hg).1 fit
  obtain ⟨rep, sz, _⟩ := writeMem_rep (hr.grow hg).1 written
  refine ⟨out, sz.trans pages, rep, ?_⟩
  intro t g r
  have hb : Bounds.growing.valid := by simp [Bounds.valid, Bounds.growing]
  have plan := plan_push (v := v) sp
  unfold pushBody
  rw [cmd_iff (args := [v]) hm hr ha (push_safe hb v) (by simp [plan]), plan]
  constructor
  · intro run
    cases run with
    | ordinary eff =>
      cases eff with
      | fail => exact ⟨rfl, .inl ⟨setMem_restore hm, rfl⟩⟩
      | @commit _ _ next _ gr wr =>
        have same : next = mid := by
          cases gr with
          | enough h => exact (Nat.not_le_of_lt short h).elim
          | grow _ h _ => rw [delta, hg] at h; exact Option.some.inj h.symm
        subst next
        have eq := Option.some.inj (wr.symm.trans written)
        exact ⟨rfl, .inr ⟨congrArg (s.setMem ma) eq, rfl⟩⟩
  · rintro ⟨hf, (⟨he, rfl⟩ | ⟨he, rfl⟩)⟩ <;> subst g <;> subst t
    · have h := Denotes.ordinary (host := host) (s := s) (f := f) (ext := []) (im := im)
        (Effect.fail (need := some 4095) (ws := ws) refused)
      rw [setMem_restore hm] at h
      exact h
    · exact .ordinary (.commit (need := some 4095) grant written)

theorem bad_pc {P : Numerics.Profile} {b : Bounds} {ext : Expr} {t : Store H} {g : Frame}
    {r : Result} (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (live : Live im mi.pages) (hb : b.valid) (past : (im (.hdr .len)).toNat ≤ (im (.hdr .pc)).toNat) :
    Steps P host ⟨s, f, expression (Basic.step.body b ext)⟩ ⟨t, g, r.toAdmin⟩ ↔
      t = s ∧ g = f ∧ r = .values [.i32 (-1)] := by
  have plan : Basic.step.action b im = .inl (.done .badPC) := by
    simp [Basic.action, stepPlan, Nat.not_lt.mpr past]
  rw [basic_iff hm hr live hb rfl (by simp [plan]), Basic.denotes, plan]
  constructor
  · intro h
    cases h with
    | ordinary eff =>
      cases eff
      exact ⟨setMem_restore hm, rfl, rfl⟩
  · rintro ⟨he, hf, rfl⟩
    subst t
    subst g
    simpa only [setMem_restore hm, Status.code] using
      Denotes.ordinary (P := P) (s := s) (f := f) (ma := ma) (mi := mi) (im := im)
        (host := host) (ext := ext) (.done .badPC)

end Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Proofs
