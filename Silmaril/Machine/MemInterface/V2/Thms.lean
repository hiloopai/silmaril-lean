module

public import Silmaril.Machine.MemInterface.V2.Defs

/-!
# Structural lemmas for V2 commands and replies

These lemmas make it easy to reason about the shape of V2 commands and their
reply types without unfolding the `Reply` definition.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2

variable {cfg : Config}

@[simp]
theorem reply_read (n nt : ℕ) (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc) :
    Reply cfg (.read n nt req) = Except cfg.abort (ReadResult n nt) := rfl

@[simp]
theorem reply_write (n nt : ℕ) (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (data : Fin n → UInt8) (tags : Fin nt → Bool) :
    Reply cfg (.write n nt req data tags) = Except cfg.abort Unit := rfl

@[simp]
theorem reply_barrier (k : cfg.barrier) :
    Reply cfg (.barrier k) = Unit := rfl

/-- The command set decomposes into reads, writes, and barriers: every command
falls into exactly one of the three constructors.  Useful for case-exhaustive
proofs without pattern matching. -/
theorem cmd_cases (cmd : Cmd cfg)
    (h_read  : ∀ n nt req, cmd = .read n nt req → False)
    (h_write : ∀ n nt req d t, cmd = .write n nt req d t → False)
    (h_barrier : ∀ k, cmd = .barrier k → False) : False := by
  match cmd with
  | .read n nt req => exact h_read n nt req rfl
  | .write n nt req d t => exact h_write n nt req d t rfl
  | .barrier k => exact h_barrier k rfl

end Silmaril.Machine.MemInterface.V2
