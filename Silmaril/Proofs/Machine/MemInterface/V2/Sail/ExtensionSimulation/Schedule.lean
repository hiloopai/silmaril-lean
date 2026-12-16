module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Simulation.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RA.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.Extension.Defs
public import Silmaril.Machine.MemInterface.V2.X86.Bridge.Thms

/-!
Interleave ordinary numbered steps with typed synchronization events.
The auxiliary relation can constrain parking, ownership and publication.
Only propagation ticks may disappear.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Proofs

open RA.Simulation Silmaril.X86.MemoryModel.Tso

variable {T Q E S U : Type}

structure Pairing (T S U : Type) where
  src : S → XState T
  dst : U → RA.State T
  side : S → U → RA.View → Prop

variable (C : Pairing T S U)

def Pairing.Transfer (s v : S) (R : U → U → Prop) : Prop :=
  (FiniteBuffers (C.src s) → FiniteBuffers (C.src v)) ∧
  Back (C.src s) (C.src v) fun k b l c =>
    ∀ u g, Match k (C.src s).memory b (C.dst u) g → C.side s u g →
      ∃ w f, Match l (C.src v).memory c (C.dst w) f ∧ C.side v w f ∧ R u w

theorem Pairing.keep {s : S} {R : U → U → Prop} (ok : ∀ u g, C.side s u g → R u u) :
    C.Transfer s s R :=
  ⟨id, fun k => ⟨k, fun b hb => ⟨b, hb, fun u g hm ha => ⟨u, g, hm, ha, ok u g ha⟩⟩⟩⟩

theorem Pairing.lift {s v : S} {p : RA.State T → RA.State T → Prop} {R : U → U → Prop}
    (finite : FiniteBuffers (C.src s) → FiniteBuffers (C.src v))
    (step : Move (C.src s) (C.src v) p)
    (aux : ∀ u g r f, C.side s u g → p (C.dst u) r → g ≤ f →
      ∃ w, C.dst w = r ∧ C.side v w f ∧ R u w) : C.Transfer s v R := by
  refine ⟨finite, fun k => ?_⟩
  obtain ⟨l, hl⟩ := step k
  refine ⟨l, fun c hc => ?_⟩
  obtain ⟨b, hb, replay⟩ := hl c hc
  refine ⟨b, hb, fun u g hm ha => ?_⟩
  obtain ⟨r, f, hf, up, hr⟩ := replay _ _ hm
  obtain ⟨w, eq, hw, next⟩ := aux u g r f ha hr up
  exact ⟨w, f, eq ▸ hf, hw, next⟩

variable {L : Cslib.LTS (Q × S) (Control.Tick T E)}
    {N : Cslib.LTS (Q × U) (Control.Tick T E)}

def After (N : Cslib.LTS (Q × U) (Control.Tick T E)) (q q' : Q) (z : Control.Tick T E)
    (u w : U) : Prop :=
  match z with
  | .env => q = q' ∧ u = w
  | _ => N.Tr (q, u) z (q', w)

def Pairing.Steps (L : Cslib.LTS (Q × S) (Control.Tick T E))
    (N : Cslib.LTS (Q × U) (Control.Tick T E)) (allowed : E → Prop) : Prop :=
  ∀ q q' z s v, L.Tr (q, s) z (q', v) → (∀ e ∈ Visible.events [z], allowed e) →
    C.Transfer s v (After N q q' z)

private theorem path {allowed : E → Prop} (steps : C.Steps L N allowed)
    {x y : Q × S} {zs : List (Control.Tick T E)} (run : L.MTr x zs y)
    (ok : ∀ e ∈ Visible.events zs, allowed e) :
    C.Transfer x.2 y.2 (fun u w => Visible.Runs N (x.1, u) (Visible.events zs) (y.1, w)) := by
  induction run with
  | refl => exact C.keep fun _ _ _ => ⟨[], .refl, rfl⟩
  | @stepL x z a zs y hz _ ih =>
    have split : (∀ e ∈ Visible.events [z], allowed e) ∧
        (∀ e ∈ Visible.events zs, allowed e) := by
      cases z <;> simpa [Visible.events] using ok
    obtain ⟨fin, back⟩ := steps _ _ _ _ _ hz split.1
    obtain ⟨fin', tail⟩ := ih split.2
    refine ⟨fun h => fin' (fin h), fun k => ?_⟩
    obtain ⟨l, hl⟩ := back k
    obtain ⟨n, hn⟩ := tail l
    refine ⟨n, fun c hc => ?_⟩
    obtain ⟨d, hd, rest⟩ := hn c hc
    obtain ⟨b, hb, first⟩ := hl d hd
    refine ⟨b, hb, fun u g hm ha => ?_⟩
    obtain ⟨v, f, hv, hs, tick⟩ := first _ _ hm ha
    obtain ⟨w, g', hw, side, ws, run, eq⟩ := rest _ _ hv hs
    refine ⟨w, g', hw, side, ?_⟩
    cases z with
    | env => rw [tick.1, tick.2]; exact ⟨ws, run, eq⟩
    | silent t => exact ⟨.silent t :: ws, .stepL tick run, eq⟩
    | effect t e => exact ⟨.effect t e :: ws, .stepL tick run, congrArg (List.cons e) eq⟩

theorem map_visible (f : Q × S → Q × U) (step : ∀ x z y, L.Tr x z y → N.Tr (f x) z (f y))
    {x y : Q × S} {es : List E} (h : Visible.Runs L x es y) : Visible.Runs N (f x) es (f y) := by
  obtain ⟨zs, run, rfl⟩ := h
  refine ⟨zs, ?_, rfl⟩
  induction run with
  | refl => exact .refl
  | stepL st _ ih => exact .stepL (step _ _ _ st) ih

variable [DecidableEq T]

theorem Pairing.replay {allowed : E → Prop} (steps : C.Steps L N allowed)
    {s v : S} {u : U} {q q' : Q} {m : Mem} {es : List E}
    (src : C.src s = xembed m) (dst : C.dst u = RA.initial m)
    (init : C.side s u (fun _ => 0))
    (run : Visible.Runs L (q, s) es (q', v)) (ok : ∀ e ∈ es, allowed e) :
    ∃ w g, Visible.Runs N (q, u) es (q', w) ∧ C.side v w g ∧
      ((∀ t, (C.src v).buffer t = []) → RA.finalMem (C.dst w) = (C.src v).memory) := by
  obtain ⟨zs, hz, rfl⟩ := run
  obtain ⟨finite, back⟩ := path C steps hz ok
  obtain ⟨l, hl⟩ := back 0
  obtain ⟨c, hc⟩ := fit_exists (finite (by rw [src]; exact ⟨[], fun _ _ => rfl⟩)) l
  obtain ⟨b, hb, start⟩ := hl c hc
  obtain ⟨w, g, hw, side, trace⟩ := start u _ (by rw [dst, src]; exact initial_match (src ▸ hb)) init
  exact ⟨w, g, trace, side, drained_match hc hw⟩

theorem weak {t : T} {c : V2.X86.x86Interface.Cmd} {r : V2.X86.x86Interface.Reply c}
    {e : XEvent T} {s v : XState T} (h : Control.tso t c r e s v) : XWeakStep s e v := by
  open V2.X86.Bridge in
    cases h.1 with
    | load n req ok res => exact (xTsoHandler_read_ok t n req ok s v res).mp h.2
    | store n req ok data tags => exact (xTsoHandler_write t n req data tags ok s v).mp h.2
    | fence => exact (xTsoHandler_mfence t s v).mp h.2

theorem ordinaryMove {t : T} {c : V2.X86.x86Interface.Cmd} {r : V2.X86.x86Interface.Reply c}
    {e : XEvent T} {s v : XState T} (h : Control.tso t c r e s v) :
    Move s v (fun r r' => RA.Step r e r') := by
  refine ordinary (weak h) ?_
  cases h.1 <;> simp

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Proofs
