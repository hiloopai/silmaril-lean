module

public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Dialect.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Models.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.Control.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Alloc.Dialect.Execution

/-! # Correspondence of typed region calls and Sail requests -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Alloc.Dialect

open CategoryTheory

theorem encode_decode : encode ≫ decode = 𝟙 calls := by
  refine Interface.Hom.ext_of_eq ?_ ?_
  · rintro ⟨f, x⟩; cases f <;> exact rfl
  · rintro ⟨f, x⟩ r; cases f <;> exact rfl

theorem decode_encode : decode ≫ encode = 𝟙 full := by
  refine Interface.Hom.ext_of_eq ?_ ?_
  · rintro ((a | op) | arr) <;> first | exact rfl | cases a <;> exact rfl | cases op <;> exact rfl
  · rintro ((a | op) | arr) r <;> first | exact rfl | cases a <;> exact rfl | cases op <;> exact rfl

/-- Both command and reply transport are invertible. -/
def callIso : calls ≅ full := ⟨encode, decode, encode_decode, decode_encode⟩

theorem execute_eq {Γ : SSA.Ctx sig} {B : sig.Ty} (p : Policy) (pick : Heap → full.Cmd → Choice)
    (b : Region Γ B) (e : Env Γ) (s : Heap) :
    execute p pick b e s =
      Supported.run (StepCat.restrict encode (machine p pick)) (lower b e) s :=
  (Supported.run_restrict encode (machine p pick) (lower b e) s).symm

theorem scheduled {T α S E : Type} (H : Control.Handler full T E S) (env : S → S → Prop) :
    ((cursor T α).interleave.map encode).run H env =
      (cursor T α).interleave.run (Control.restrict encode H) env :=
  Control.Program.run_map _ _ _ _

theorem handled_iff {T : Type} (p : Policy) (t : T) (c : full.Cmd) (r : full.Reply c)
    (s u : Heap) :
    (∃ e, (arrayModel p T).handle t c r e s u) ↔
      ∃ d, (machine p (fun _ _ => d)).step s c = (r, u) :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.Dialect.handled_iff p t c r s u

theorem deterministic_outcome {α : Type} (p : Policy) (pick : Heap → full.Cmd → Choice)
    (tree : Free.FreeI full α) (s : Heap) :
    let out := Supported.run (machine p pick) tree s
    outcomes p tree s out.1 out.2 :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.Dialect.deterministic_outcome p pick tree s

theorem machine_safe (p : Policy) (pick : Heap → full.Cmd → Choice) (s : Heap) (c : full.Cmd) :
    s.table.SafeAfter ((machine p pick).step s c).2.table :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.Dialect.machine_safe p pick s c

theorem outcomes_safe {α : Type} {p : Policy} {tree : Free.FreeI full α} {s u : Heap} {x : α}
    (h : outcomes p tree s x u) : s.table.SafeAfter u.table :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.Dialect.outcomes_safe h

theorem outcomes_iff {T α : Type} (p : Policy) (t : T) (tree : Free.FreeI full α)
    (s : Heap) (x : α) (u : Heap) : outcomes p tree s x u ↔ follows p t tree s x u :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.Dialect.outcomes_iff p t tree s x u

theorem ub_arbitrary {α : Type} {p : Policy} {tree : Free.FreeI full (Exit α)}
    {s h : Heap} {v : Violation} (bad : outcomes p tree s (.fault (.ub v)) h)
    (x : Except Fault α) (u : Heap) : admits p tree s x u :=
  Or.inl ⟨v, h, bad⟩

theorem unspecified_read {p : Policy} {s : Heap} {r : Ref} {b : Block}
    (hp : p.unwritten = .unspecified) (hc : s.check r .read 1 = .ok b)
    (hu : s.bytes r.address = none) (x : Except Fault (BitVec 8)) (u : Heap) :
    admits p (readOnce r) s x u ↔ (∃ v, x = .ok v) ∧ u = s :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.Dialect.unspecified_read hp hc hu x u

theorem undefined_read {p : Policy} {s : Heap} {r : Ref} {b : Block}
    (hp : p.unwritten = .ub) (hc : s.check r .read 1 = .ok b)
    (hu : s.bytes r.address = none) (x : Except Fault (BitVec 8)) (u : Heap) :
    admits p (readOnce r) s x u :=
  Proofs.Machine.MemInterface.V2.Sail.Alloc.Dialect.undefined_read hp hc hu x u

end Silmaril.Machine.MemInterface.V2.Sail.Alloc.Dialect
