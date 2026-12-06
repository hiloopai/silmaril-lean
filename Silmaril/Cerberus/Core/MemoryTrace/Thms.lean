module

public import Silmaril.Cerberus.Core.MemoryTrace.Defs
import Silmaril.Proofs.Cerberus.Core.MemoryTrace.Arena
import Silmaril.Proofs.Cerberus.Core.MemoryTrace.LTS

@[expose] public section
namespace Silmaril.Cerberus.Core.MemoryTrace

open Dynamics Interleave

variable {file : Program} {labels : Labels}

theorem Local.forget {wc : Bool} {s t : State} {es : List String} (h : Local file labels wc s es t) :
    LocalReaches file labels wc s t :=
  h.forgetProof

/-- At top level, the grade is the exact subsequence of memory labels of a
Raw multistep derivation, not an additional observation oracle. -/
theorem Local.sound {s t : State} {es : List String} (h : Local file labels false s es t) :
    Run file labels s es t :=
  h.soundProof

theorem Run.trans {s t u : State} {a b : List String}
    (h : Run file labels s a t) (h' : Run file labels t b u) : Run file labels s (a ++ b) u :=
  h.transProof h'

theorem Run.reaches {s t : State} {a : List String}
    (h : Run file labels s a t) : Interleave.CoreReaches file labels s t :=
  h.reachesProof

/-- Isolate the actual transition of a singleton memory trace. Neither side
of the isolated transition has another memory label. -/
theorem Run.isolate {s t : State} {name : String} (h : Run file labels s [name] t) :
    ∃ before after, Run file labels s [] before ∧
      (lts file labels).Tr before (.memory name) after ∧ Run file labels after [] t :=
  h.isolateProof

variable (file : Program) (labels : Labels)

theorem driveLast {ts : List (Nat × (Control × List Frame))} {i : Nat} (hp : Pending ts i)
    {done : List (Nat × (Val × List Access))} {k : List Frame} {wc : Bool} {c : Control}
    {fr : List Frame} {m m' : Mem.Concrete.State} {v : Val} {xs : List Access} {es : List String}
    (h : Task file labels (taskFlag wc k ts) ⟨c,fr,m⟩ es v xs m') :
    Local file labels wc ⟨.interleave done (ts ++ [(i,c,fr)]),k,m⟩ es
      ⟨.interleave ((i,v,xs) :: done) ts,k,m'⟩ :=
  driveTaskProof file labels hp h

theorem unseq {wc : Bool} {k : List Frame} {ann : List Annot} {es : List EE} {env : Env}
    {m m' : Mem.Concrete.State} {result : List (Nat × (Val × List Access))} {evs : List String}
    (h : Tasks file labels wc k (unseqTasks es env) m evs result m')
    (reads : ∀ x ∈ result, ∀ a ∈ x.2.2, a.write = false) :
    Local file labels wc ⟨.effectExpr (.mk ann (.unseq es)) env,k,m⟩ evs
      ⟨.value (.tuple (result.map (·.2.1))),.annotations (result.flatMap (·.2.2)) :: k,m'⟩ :=
  unseqProof file labels h reads

end Silmaril.Cerberus.Core.MemoryTrace
