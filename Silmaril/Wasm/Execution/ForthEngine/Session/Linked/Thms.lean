module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Session.Adequacy
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Session.Linked.Session

/-! # Reusing a linked packed interpreter, including after abrupt returns -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Linked

open Core SingleThreaded SingleThreaded.Det
open ForthLinked (Installed modInst linked Example)
variable {H : Type} {o : GrowOracle} {I : Store H → Prop} {s t : Store H}
  {a b : Nat} {qs : List Input} {rs : List Reply}

/-- Each finite list of packed runs realizes the corresponding named Core
session. The provider may be partial, stateful or nondeterministic. -/
theorem sound {P : Numerics.Profile} {host : HostSemantics H}
    (keep : ForthLinked.KeepsFunctions host) (hi : Installed s a b) (h : Run (eval P host a) s qs t rs) :
    Run (Call P host (modInst a b)) s (qs.map encode) t rs ∧ Installed t a b :=
  Proofs.sound keep hi h

/-- One source trace pins down the entire finite Core outcome at this oracle.
Nothing is required of provider calls outside the trace. -/
theorem witnessed_iff (hi : Installed s a b) (h : Run (eval (profile o) noHost a) s qs t rs)
    (u : Store H) (as : List Reply) :
    Run (Call (profile o) noHost (modInst a b)) s (qs.map encode) u as ↔ u = t ∧ as = rs :=
  Proofs.witnessed_iff hi h u as

/-- The only realization premise concerns the imported word. -/
theorem simulation (word : Reusable o a I) :
    Exact (eval (profile o) noHost a)
      (fun s q => Call (profile o) noHost (modInst a b) s (encode q)) (Rep a b I) :=
  Proofs.simulation word

/-- Equality of observations down to the entire final store. -/
theorem sessions_iff (word : Reusable o a I) (hi : Installed s a b) (hs : I s) :
    Run (eval (profile o) noHost a) s qs t rs ↔
      Run (Call (profile o) noHost (modInst a b)) s (qs.map encode) t rs :=
  Proofs.sessions_iff word hi hs

/-- Totality on the invariant, with an installed interpreter in the final store. -/
theorem completes (word : Reusable o a I) (hi : Installed s a b) (hs : I s) (qs : List Input) :
    ∃ t rs, Run (Call (profile o) noHost (modInst a b)) s (qs.map encode) t rs ∧
      Installed t a b ∧ I t :=
  Proofs.completes word hi hs qs

theorem example_reusable (e : Example) (o : GrowOracle) :
    Reusable o 0 (fun s => s = linked (e.store H) 0) :=
  Proofs.example_reusable e o

/-- Successful instantiation of the supplied word followed by the interpreter. -/
theorem example_loaded (e : Example) (o : GrowOracle) :
    Loaded (profile o) noHost ⟨{}, e.module, []⟩ ⟨e.store H, ForthLinked.exampleInst⟩ ∧
    Loaded (profile o) noHost ⟨e.store H, ForthLinked.module, [.func 0]⟩
      ⟨linked (e.store H) 0, modInst 0 1⟩ :=
  Proofs.example_loaded e o

/-- Both actual dictionaries, all packed programs, seed cells and session lengths. -/
theorem example_iff (e : Example) :
    let start := linked (e.store H) 0
    Run (Call (profile o) noHost (modInst 0 1)) start (qs.map encode) t rs ↔
      t = start ∧ rs = qs.map (expected e) :=
  Proofs.example_iff e

end Silmaril.Wasm.Execution.ForthEngine.Session.Linked
