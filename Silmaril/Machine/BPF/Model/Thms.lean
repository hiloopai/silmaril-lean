module

public import Silmaril.Machine.BPF.Model.Defs
import Silmaril.Proofs.Machine.BPF.Model.Order
import Silmaril.Proofs.Machine.BPF.Model.Execution
import Silmaril.Proofs.Machine.BPF.Model.Progress

/-! # Refinement, progress and interleaving -/

public section

namespace Silmaril.Machine.BPF.Model

variable {P I B S E R F W Q A T S' E' R' F' : Type}

namespace Profile

variable {a b c : Profile P I B}

theorem Refines.refl (m : Profile P I B) : m.Refines m :=
  fun _ hp => ⟨hp, fun _ _ hb => hb⟩

theorem Refines.trans (h : a.Refines b) (k : b.Refines c) : a.Refines c := by
  intro p hp
  obtain ⟨hs, hb⟩ := h p (k p hp).1
  exact ⟨hs, fun i r hr => (k p hp).2 i r (hb i r hr)⟩

theorem Refines.antisymm (h : a.Refines b) (k : b.Refines a) : a = b :=
  Proofs.Machine.BPF.Model.antisymm h k

theorem Refines.observe {O : Type} (h : a.Refines b) (obs : B → O) :
    (a.observe obs).Refines (b.observe obs) := by
  intro p hp; refine ⟨(h p hp).1, ?_⟩
  rintro i o ⟨r, hr, he⟩
  exact ⟨r, (h p hp).2 i r hr, he⟩

/-- Universal properties for arbitrary families, including the empty family. -/
theorem sup_refines (family : Profile P I B → Prop) (b : Profile P I B) :
    (sup family).Refines b ↔ ∀ a, family a → a.Refines b :=
  Proofs.Machine.BPF.Model.sup_refines family b

theorem refines_inf (family : Profile P I B → Prop) (a : Profile P I B) :
    a.Refines (inf family) ↔ ∀ b, family b → a.Refines b :=
  Proofs.Machine.BPF.Model.refines_inf family a

theorem refines_sup {family : Profile P I B → Prop} (h : family a) : a.Refines (sup family) :=
  (sup_refines family _).1 (Refines.refl _) a h

theorem inf_refines {family : Profile P I B → Prop} (h : family a) : (inf family).Refines a :=
  (refines_inf family _).1 (Refines.refl _) a h

/-- Incompatible requirements on a common input exclude any nonempty implementation. -/
theorem no_nonempty_lower_bound (h : a.Refines b) (k : a.Refines c) {p}
    (hb : b.supported p) (hc : c.supported p) (i : I)
    (disjoint : ∀ r, b.allows p i r → ¬ c.allows p i r) : ¬ a.NonemptyOn p := by
  intro hn
  obtain ⟨r, hr⟩ := hn i
  exact disjoint r ((h p hb).2 i r hr) ((k p hc).2 i r hr)

/-- Any universal property of runs passes from the larger behavior set to the smaller. -/
theorem Refines.preserves (h : a.Refines b) {p} (hp : b.supported p)
    {property : I → B → Prop} (hs : ∀ i r, b.allows p i r → property i r) :
    ∀ i r, a.allows p i r → property i r :=
  fun i r hr => hs i r ((h p hp).2 i r hr)

variable {impl spec : Profile P I (Run E R F)}

theorem Safe.of_refines (h : impl.Refines spec) {p} (hp : spec.supported p)
    (hs : spec.Safe p) : impl.Safe p :=
  h.preserves hp hs

theorem Sound.of_refines (h : impl.Refines spec) {accept} (hs : Sound accept spec) :
    Sound accept impl := by
  intro p ha
  obtain ⟨hp, safe⟩ := hs p ha
  exact ⟨(h p hp).1, Safe.of_refines h hp safe⟩

end Profile

variable {a b : Run E R F → Prop}

theorem erased_mono (h : ∀ r, a r → b r) {r} (hr : Erased a r) : Erased b r := by
  rcases hr with ⟨hs, ha | ⟨xs, hu, hp⟩⟩
  · exact ⟨hs, .inl (h r ha)⟩
  · exact ⟨hs, .inr ⟨xs, h _ hu, hp⟩⟩

theorem erased_iff_of_safe (h : ∀ r, a r → ¬ r.IsUB) (r : Run E R F) :
    Erased a r ↔ a r := by
  refine ⟨?_, fun hr => ⟨h r hr, .inl hr⟩⟩
  rintro ⟨_, hr | ⟨xs, hu, _⟩⟩
  · exact hr
  · exact (h _ hu trivial).elim

theorem erased_of_initial_ub (h : a (.finite [] .ub)) {r} (hs : ¬ r.IsUB) : Erased a r := by
  refine ⟨hs, .inr ⟨[], h, ?_⟩⟩
  cases r <;> simp [Run.StartsWith]

theorem Run.map_id (r : Run E R F) : r.map id id id = r := by
  cases r with
  | finite _ o => cases o <;> simp [Run.map, Result.map]
  | diverges => rfl

variable {src : System S E R F} {dst : System S' E' R' F'}
variable {state : S → S'} {label : E → E'} {ret : R → R'} {fault : F → F'}

theorem Path.invariant {inv : S → Prop} (pres : ∀ s e t, inv s → src.step s e t → inv t)
    {s es t} (hp : Path src s es t) (hs : inv s) : inv t := by
  induction hp with
  | nil => exact hs
  | cons he _ ih => exact ih (pres _ _ _ hs he)

theorem Simulation.path (h : Simulation src dst state label ret fault)
    {s t es} (hp : Path src s es t) : Path dst (state s) (es.map label) (state t) :=
  Proofs.Machine.BPF.Model.path h hp

/-- Includes infinite paths, even those with only internal transitions. -/
theorem Simulation.runs (h : Simulation src dst state label ret fault)
    {s r} (hr : src.Runs s r) : dst.Runs (state s) (r.map label ret fault) :=
  Proofs.Machine.BPF.Model.runs h hr

theorem System.Progress.exists_run (h : src.Progress) (s : S) : ∃ r, src.Runs s r :=
  Proofs.Machine.BPF.Model.exists_run h s

variable {supported : P → Prop} {init : P → I → S → Prop} {system : P → System S E R F}

theorem denote_nonempty {p} (hp : supported p) (hi : ∀ i, ∃ s, init p i s)
    (h : (system p).Progress) : (denote supported init system).NonemptyOn p := by
  intro i; obtain ⟨s, hs⟩ := hi i
  obtain ⟨r, hr⟩ := h.exists_run s
  exact ⟨r, hp, s, hs, hr⟩

/-- An inductive state invariant suffices to rule out every UB prefix. -/
theorem denote_safe {p} (inv : S → Prop)
    (start : ∀ i s, init p i s → inv s)
    (pres : ∀ s e t, inv s → (system p).step s e t → inv t)
    (stop : ∀ s, inv s → ¬ (system p).final s .ub) :
    (denote supported init system).Safe p := by
  rintro i (⟨_, (_ | _ | _)⟩ | _) ⟨_, s, hs, hr⟩ hu <;> try exact hu
  obtain ⟨t, hp, hf⟩ := hr
  exact stop t (hp.invariant pres (start i s hs)) hf

/-- The state representations can differ. Both adapters must use the same observations. -/
theorem denote_refines {supported' : P → Prop} {init' : P → I → S' → Prop}
    {system' : P → System S' E R F} (f : P → S → S')
    (hs : ∀ p, supported' p → supported p)
    (hi : ∀ p, supported' p → ∀ i s, init p i s → init' p i (f p s))
    (hm : ∀ p, supported' p → Simulation (system p) (system' p) (f p) id id id) :
    (denote supported init system).Refines (denote supported' init' system') := by
  intro p hp; refine ⟨hs p hp, ?_⟩
  rintro i r ⟨_, s, hx, hr⟩
  exact ⟨hp, f p s, hi p hp i s hx, by simpa only [Run.map_id] using (hm p hp).runs hr⟩

namespace VM

variable (vm : VM P S Q A R F) {env happy full : Env W Q A}

theorem single_progress (h : env.Total) (p : P) : (vm.single env p).Progress :=
  Proofs.Machine.BPF.Model.single_progress vm h p

theorem concurrent_progress (h : env.Total) (ps : T → P) : (vm.concurrent env ps).Progress :=
  Proofs.Machine.BPF.Model.concurrent_progress vm h ps

theorem single_mono (h : ∀ w q a w', happy w q a w' → full w q a w') (p : P) :
    Simulation (vm.single happy p) (vm.single full p) id id id id := by
  refine ⟨fun he => Proofs.Machine.BPF.Model.single_step_mono vm p h he, ?_⟩
  intro x r hr
  cases r <;> exact hr

theorem concurrent_mono (h : ∀ w q a w', happy w q a w' → full w q a w') (ps : T → P) :
    Simulation (vm.concurrent happy ps) (vm.concurrent full ps) id id id id := by
  refine ⟨fun he => ⟨(vm.single_mono h _).step he.1, he.2⟩, ?_⟩
  intro x r hr
  cases r <;> exact hr

/-- Restricting environment outcomes removes behaviors. Safety transfers from full to happy. -/
theorem happy_refines (h : ∀ w q a w', happy w q a w' → full w q a w')
    (init : P → I → S × W → Prop) : (vm.profile happy init).Refines (vm.profile full init) :=
  denote_refines (fun _ => id) (fun _ hp => hp) (fun _ _ _ _ hi => hi)
    (fun p _ => vm.single_mono h p)

theorem concurrent_happy_refines (h : ∀ w q a w', happy w q a w' → full w q a w')
    (init : (T → P) → I → (T → S) × W → Prop) :
    (vm.concurrentProfile happy init).Refines (vm.concurrentProfile full init) :=
  denote_refines (fun _ => id) (fun _ hp => hp) (fun _ _ _ _ hi => hi)
    (fun ps _ => vm.concurrent_mono h ps)

variable (env : Env W Q A) (p : P)

theorem embed : Simulation (vm.single env p) (vm.concurrent env (fun _ : Unit => p))
    singleton tag singleton tag :=
  Proofs.Machine.BPF.Model.embed vm env p

theorem unembed : Simulation (vm.concurrent env (fun _ : Unit => p)) (vm.single env p)
    project Prod.snd project Prod.snd :=
  Proofs.Machine.BPF.Model.unembed vm env p

theorem singleton_iff (s : S × W) (r : Run (Event Q A) (R × W) F) :
    (vm.concurrent env (fun _ : Unit => p)).Runs (singleton s) (r.map tag singleton tag) ↔
      (vm.single env p).Runs s r :=
  Proofs.Machine.BPF.Model.singleton_iff vm env p s r

end VM

end Silmaril.Machine.BPF.Model
