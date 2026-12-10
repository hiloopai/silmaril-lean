module

public import Silmaril.Machine.X86.Paging.Walk.Defs
import Silmaril.Proofs.Machine.X86.Paging.Walk.Basic

public section

namespace Silmaril.Proofs.Machine.X86.Paging.Walk

open Silmaril.Machine.X86.Paging

variable {p : Profile} {n : Nat}

private def enabled : Entry p n → Prop
  | .absent => True
  | .page l => (p.nxe = false → l.flags.rights.executable = true) ∧
      (l.size = .g1 → p.page1G = true)
  | .table f _ => p.nxe = false → f.rights.executable = true

private theorem enabled_fetch {read : Read p} {a : Physical p} {e : Entry p n}
    (h : fetch read n a = .ok e) : enabled e := by
  obtain ⟨w, _, hw⟩ := (fetch_iff e).mp h
  rcases hw with ⟨_, rfl⟩ | ⟨_, hx, _, l, f, hl, _, _, rfl⟩
  · trivial
  have hex : p.nxe = false → (Codec.flags w).rights.executable = true := by
    simp [Codec.flags]; grind
  cases l with
  | next => exact hex
  | leaf s hs =>
    refine ⟨hex, ?_⟩
    change s = .g1 → p.page1G = true
    rintro rfl
    subst n
    simp [Codec.layout, Size.level] at hl
    grind

theorem profile {read : Read p} {w : BitVec 64} {root : Table p} {t : Translation p}
    (h : walkFrom read w n root = .ok t) :
    (p.nxe = false → t.rights.executable = true) ∧ (t.size = .g1 → p.page1G = true) := by
  induction n using Nat.strongRecOn generalizing root t with
  | ind n ih =>
    rw [walkFrom.eq_def] at h
    simp only at h
    cases he : fetch read n (slot root (digit w n)) with
    | error _ => simp [he] at h
    | ok e =>
      cases e with
      | absent => simp [he] at h
      | page l =>
        simp only [he, Except.ok.injEq] at h
        subst t
        exact enabled_fetch he
      | @table k f next =>
        cases ht : walkFrom read w k next with
        | error _ => simp [he, ht, Except.map] at h
        | ok u =>
          simp only [he, ht, Except.map, Except.ok.injEq] at h
          subst t
          obtain ⟨hx, hg⟩ := ih k (by omega) ht
          refine ⟨fun noNX => ?_, hg⟩
          change (f.rights.executable && u.rights.executable) = true
          rw [enabled_fetch he noNX, hx noNX]
          rfl

end Silmaril.Proofs.Machine.X86.Paging.Walk
