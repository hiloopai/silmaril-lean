module

public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Defs
public import Silmaril.Wasm.Logic.Instr.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.Prefix

/-! # Composing and reflecting deterministic Core instruction prefixes -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register.Forced

open Core
open SingleThreaded.Det (Head famOf)
open Logic.Hoare (ProfileFree)

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H} {c d e : Config H}

theorem steps (h : Forced P host c d) : Steps P host c d := Proofs.steps h

theorem trans (h : Forced P host c d) (k : Forced P host d e) : Forced P host c e :=
  Relation.ReflTransGen.trans h k

/-- Skip the prefix when reasoning about any irreducible endpoint, including returns and branches. -/
theorem reaches (h : Forced P host c d) (quiet : ∀ z, ¬Step P host e z) :
    Steps P host c e ↔ Steps P host d e :=
  Proofs.reaches h quiet

theorem ends (h : Forced P host c d) (done : ∀ z, ¬Step P host d z)
    (quiet : ∀ z, ¬Step P host e z) : Steps P host c e ↔ e = d :=
  Proofs.ends h done quiet

/-- Replay and invert a profile-free instruction with arbitrary operands below it and code after it. -/
theorem head {s t : Store H} {f g : Frame} {vs args : List Val} {i : Instr} {is rest : List Admin}
    (fam : famOf (.plain i) ≠ .control) (pf : ProfileFree i)
    (h : Head P s f args (.plain i) ⟨t, g, is⟩) :
    Forced P host ⟨s, f, vals (vs ++ args) ++ .plain i :: rest⟩ ⟨t, g, vals vs ++ is ++ rest⟩ :=
  Proofs.head fam pf h

end Silmaril.Wasm.Execution.ForthEngine.Register.Forced
