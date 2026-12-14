module

public import Silmaril.Calculi.Forth.Variants.Device.Defs
public import Silmaril.Calculi.Forth.Variants.Indexed.Thms

/-! # Device laws and indexed execution -/

public section

namespace Silmaril.Calculi.Forth.Variants.Device

theorem error_store {op : Op} {s t : Store} {e : Fault} (h : handler op s = .error e t) : t = s := by
  unfold handler at h
  split at h <;> repeat' first | split at h | cases h <;> rfl

theorem store_fetch (w : World) (i : Nat) (a : Int) (s : List Int) (hi : i < w.heap.size) :
    let w' := { w with heap := w.heap.set i a hi }
    handler .store ⟨Int.ofNat i :: a :: s, w⟩ = .ok ⟨s, w'⟩ ∧
      handler .fetch ⟨Int.ofNat i :: s, w'⟩ = .ok ⟨a :: s, w'⟩ := by
  simp [handler, hi]

theorem parseWith_nil (src : String) : parseWith [] src = (Concrete.parse src).map lift := by
  simp only [parseWith, List.mapIdx_nil, List.length_nil, List.append_nil]
  change (Concrete.parse src >>= fun p => pure (lift p)) = _
  cases Concrete.parse src <;> rfl

theorem indexed_view (p : Program Int Op) (n : Nat) (st : Store) :
    Indexed.view (runIndexed p n st) = run p n st :=
  Indexed.compile_run p (rules p).test handler n st

theorem indexed_exec_iff (p : Program Int Op) (st : Store) (o : Effects.Reply Int World) :
    Effects.Exec (rules p) (Effects.graph handler) (.start p.main st.stack st.world) o ↔
      ∃ n, runIndexed p n st = .inl o :=
  Indexed.exec_iff p (rules p).test handler st o

end Silmaril.Calculi.Forth.Variants.Device
