module
public import Silmaril.Wasm.V1.SOS.CallDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallDivergenceRank
import Silmaril.Proofs.Wasm.V1.SOS.CallDivergence
import Silmaril.Proofs.Wasm.V1.SOS.CallDivergenceInstances

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallDivergence
open Silmaril.Wasm.Execution.Core CallSequence
variable {host : HostSemantics Unit} {R : Replies} {D : Store Unit → Prop} {n : Nat}

theorem descent (ha : Adequate host R n) (hl : Lookup R n) (hd : DivergenceAdequate host R D n)
    {a : Control} {d : Config Unit} (hp : Admitted R n a) (hs : Step .spec host (config a) d) :
    ∃ b, d = config b ∧ Admitted R n b ∧
      ((stage b < stage a ∨ (stage b = stage a ∧ residue b < residue a)) ∨ ReachedD R D n) := Proofs.descent ha hl hd hp hs

theorem no_divergence (ha : Adequate host R n) (hl : Lookup R n) (hd : DivergenceAdequate host R D n)
    (hn : ¬ ReachedD R D n) {a : Control} (hp : Admitted R n a) : ¬ Diverges .spec host (config a) := Proofs.no_divergence ha hl hd hn hp

theorem reached_site (ha : Adequate host R n) (hl : Lookup R n) {k : Nat} {p : Values} {s : Store Unit}
    (hp : History R n (k + 1) p s) : Steps .spec host (entry n) (parked k p s) := Proofs.reached_site ha hl hp

theorem site_divergence (hl : Lookup R n) (hd : DivergenceAdequate host R D n)
    {k : Nat} {p : Values} {s : Store Unit} (hp : History R n (k + 1) p s) (hD : D s) :
    Diverges .spec host (parked k p s) := Proofs.site_divergence hl hd hp hD

theorem entry_body_divergence_iff : Diverges .spec host (entry n) ↔ Diverges .spec host (body n [] (store n)) := Proofs.entry_body_divergence_iff

theorem divergence_iff (ha : Adequate host R n) (hl : Lookup R n) (hd : DivergenceAdequate host R D n) :
    Diverges .spec host (entry n) ↔ ReachedD R D n := Proofs.divergence_iff ha hl hd

theorem instantiated_divergence_iff (ha : Adequate host R n) (hl : Lookup R n) (hd : DivergenceAdequate host R D n)
    {c : Config Unit} (hc : Instantiate .spec host HostTransport.coreStore (source n) [.func 0] c) :
    Diverges .spec host c ↔ ReachedD R D n := Proofs.instantiated_divergence_iff ha hl hd hc

theorem behaviour_iff (ha : Adequate host R n) (hl : Lookup R n) (hd : DivergenceAdequate host R D n) (b : Behaviour Val) :
    b ∈ behavioursOf .spec host (entry n) ↔
      (∃ t r, Outcome R n t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨
      (b = .diverges ∧ ReachedD R D n) := Proofs.behaviour_iff ha hl hd b

theorem behaviour_cases (ha : Adequate host R n) (hl : Lookup R n) (hd : DivergenceAdequate host R D n) (b : Behaviour Val) :
    b ∈ behavioursOf .spec host (entry n) ↔
      ((∃ t, Outcome R n t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R n t (.values [])) ∧ b = .returns []) ∨
      (ReachedD R D n ∧ b = .diverges) := Proofs.behaviour_cases ha hl hd b

theorem instantiated_behaviours (ha : Adequate host R n) (hl : Lookup R n) (hd : DivergenceAdequate host R D n)
    {c : Config Unit} (hc : Instantiate .spec host HostTransport.coreStore (source n) [.func 0] c) (b : Behaviour Val) :
    b ∈ behavioursOf .spec host c ↔
      ((∃ t, Outcome R n t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R n t (.values [])) ∧ b = .returns []) ∨
      (ReachedD R D n ∧ b = .diverges) := Proofs.instantiated_behaviours ha hl hd hc b

theorem observations (ha : Adequate host R n) (hl : Lookup R n) (hd : DivergenceAdequate host R D n) :
    behavioursOf .spec host (entry n) = {b |
      ((∃ t, Outcome R n t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R n t (.values [])) ∧ b = .returns []) ∨
      (ReachedD R D n ∧ b = .diverges)} := Proofs.observations ha hl hd

theorem updatingD_adequate (reply : Store Unit → NativeResult) (D : Store Unit → Prop) (n : Nat) :
    Adequate (updatingDHost reply D) (updatingReplies reply) n := Proofs.updatingD_adequate reply D n

theorem updatingD_divergence (reply : Store Unit → NativeResult) (D : Store Unit → Prop) (n : Nat) :
    DivergenceAdequate (updatingDHost reply D) (updatingReplies reply) D n := Proofs.updatingD_divergence reply D n

theorem updating_history_count (reply : Store Unit → NativeResult) {n k : Nat} {p : Values} {s : Store Unit}
    (h : History (updatingReplies reply) n k p s) : s.globals.length + k = n := Proofs.updating_history_count reply h

theorem third_trap_history_bound {n k : Nat} {p : Values} {s : Store Unit}
    (h : History (updatingReplies thirdTrapReply) n k p s) : s.globals.length ≤ 2 := Proofs.third_trap_history_bound h

theorem reached_zero (R : Replies) (D : Store Unit → Prop) : ¬ ReachedD R D 0 := Proofs.reached_zero R D

theorem outcome_zero {R : Replies} {t : Store Unit} {r : NativeResult} :
    Outcome R 0 t r ↔ t = store 0 ∧ r = .values [] := Proofs.outcome_zero

theorem zero_behaviours (host : HostSemantics Unit) (b : Behaviour Val) :
    b ∈ behavioursOf .spec host (entry 0) ↔ b = .returns [] := Proofs.zero_behaviours host b

theorem empty_behaviours (D : Store Unit → Prop) (n : Nat) (b : Behaviour Val) :
    b ∈ behavioursOf .spec (updatingDHost emptyReply D) (entry n) ↔
      b = .returns [] ∨ (b = .diverges ∧ ReachedD (updatingReplies emptyReply) D n) := Proofs.empty_behaviours D n b

theorem word_behaviours (D : Store Unit → Prop) (n : Nat) (hn : 0 < n) (b : Behaviour Val) :
    b ∈ behavioursOf .spec (updatingDHost wordReply D) (entry n) ↔
      b = .diverges ∧ ReachedD (updatingReplies wordReply) D n := Proofs.word_behaviours D n hn b

theorem final_only_unreached (reply : Store Unit → NativeResult) (n : Nat) :
    ¬ ReachedD (updatingReplies reply) (fun s => s.globals.length = n) n := Proofs.final_only_unreached reply n

theorem fourth_after_trap_unreached (n : Nat) :
    ¬ ReachedD (updatingReplies thirdTrapReply) (fun s => s.globals.length = 3) n := Proofs.fourth_after_trap_unreached n

theorem third_site_divergence :
    Diverges .spec (updatingDHost wordReply (fun s => s.globals.length = 2)) (entry 3) := Proofs.third_site_divergence

theorem fourth_trap_observations (b : Behaviour Val) :
    b ∈ behavioursOf .spec (updatingDHost thirdTrapReply (fun s => s.globals.length = 3)) (entry 4) ↔ b = .traps := Proofs.fourth_trap_observations b

theorem updatingD_false (reply : Store Unit → NativeResult) :
    updatingDHost reply (fun _ => False) = updatingHost reply := Proofs.updatingD_false reply

theorem empty_observations (n : Nat) :
    behavioursOf .spec (updatingHost emptyReply) (entry n) = {.returns []} := Proofs.empty_observations n

theorem word_observations (n : Nat) (hn : 0 < n) :
    behavioursOf .spec (updatingHost wordReply) (entry n) = ∅ := Proofs.word_observations n hn

end Silmaril.Wasm.V1.SOS.CallDivergence
