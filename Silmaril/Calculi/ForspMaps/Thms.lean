module

public import Silmaril.Calculi.ForspMaps.Defs
public import Silmaril.Calculi.Forsp.Reference
public import Silmaril.Calculi.Forsp.Interaction
public import Silmaril.Calculi.Forsp.Storage
import Silmaril.Calculi.Forsp.Thms
import Silmaril.Proofs.Calculi.ForspMaps.Execution

/-!
# Transporting Forsp executions

`Respects` handles the machine's own operations. Add `Preserves` for
forward simulation or `Lifts` for backward simulation. For total handlers
use `Commutes` and `Respects.run`. All bounds and exact costs are unchanged.
-/

public section
namespace Silmaril.Calculi.Forsp.Map

variable {S D P W S' D' P' W' S'' D'' P'' W'' : Type}
variable (f : Map S D P W S' D' P' W') (g : Map S' D' P' W' S'' D'' P'' W'')

/-! ## Structure -/

@[simp] theorem id_comp : Map.id.comp f = f := rfl
@[simp] theorem comp_id : f.comp Map.id = f := rfl

theorem comp_assoc {T A Q X : Type} (k : Map S'' D'' P'' W'' T A Q X) :
    (k.comp g).comp f = k.comp (g.comp f) := rfl

@[simp] theorem id_obj (v : Obj S D P) : (Map.id (W := W)).obj v = v := Proofs.idObj v

@[simp] theorem id_env (e : Env S D P) : (Map.id (W := W)).env e = e := Proofs.idEnv e

@[simp] theorem id_store (st : ListStore S D P W) : Map.id.store st = st := by
  simp [store, show (Map.id (W := W)).obj = _root_.id from funext id_obj]
  rfl

@[simp] theorem id_fault (e : Fault S) : (Map.id (D := D) (P := P) (W := W)).fault e = e := by
  cases e <;> rfl

@[simp] theorem id_action (a : Action S D P) : (Map.id (W := W)).action a = a := by
  cases a <;> simp [action]

@[simp] theorem id_reply (u : Action S D P × ListStore S D P W) : Map.id.reply u = u := by
  simp [reply]

@[simp] theorem id_control (x : Control S D P) : (Map.id (W := W)).control x = x := by
  cases x <;> simp [control]

@[simp] theorem id_frames (k : List (Obj S D P × Env S D P)) :
    (Map.id (W := W)).frames k = k := by
  simp [frames, show (Map.id (W := W)).obj = _root_.id from funext id_obj,
    show (Map.id (W := W)).env = _root_.id from funext id_env]

@[simp] theorem id_config (c : ListConfig S D P W) : Map.id.config c = c := by simp [config]

@[simp] theorem id_result (u : ListResult S D P W) : Map.id.result u = u := by
  cases u <;> simp [result]

@[simp] theorem comp_obj (v : Obj S D P) : g.obj (f.obj v) = (g.comp f).obj v :=
  Proofs.compObj f g v

@[simp] theorem comp_env (e : Env S D P) : g.env (f.env e) = (g.comp f).env e :=
  Proofs.compEnv f g e

@[simp] theorem comp_store (st : ListStore S D P W) :
    g.store (f.store st) = (g.comp f).store st := by
  simp [store, Function.comp_def]
  rfl

@[simp] theorem comp_fault (e : Fault S) : g.fault (f.fault e) = (g.comp f).fault e := by
  cases e <;> rfl

@[simp] theorem comp_action (a : Action S D P) :
    g.action (f.action a) = (g.comp f).action a := by cases a <;> simp [action]

@[simp] theorem comp_reply (u : Action S D P × ListStore S D P W) :
    g.reply (f.reply u) = (g.comp f).reply u := by simp [reply]

@[simp] theorem comp_control (x : Control S D P) :
    g.control (f.control x) = (g.comp f).control x := by cases x <;> simp [control]

@[simp] theorem comp_frames (k : List (Obj S D P × Env S D P)) :
    g.frames (f.frames k) = (g.comp f).frames k := by
  simp [frames, Function.comp_def, Prod.map]

@[simp] theorem comp_config (c : ListConfig S D P W) :
    g.config (f.config c) = (g.comp f).config c := by simp [config]

@[simp] theorem comp_result (u : ListResult S D P W) :
    g.result (f.result u) = (g.comp f).result u := by cases u <;> simp [result]

theorem obj_list (xs : List (Obj S D P)) : f.obj (.list xs) = .list (xs.map f.obj) := by
  induction xs with
  | nil => rfl
  | cons v vs ih => exact congrArg (fun tail => Obj.pair (f.obj v) tail) ih

theorem config_start (v : Obj S D P) (e : Env S D P) (xs : Stack S D P) (w : W) :
    f.config (.start v e xs w) = .start (f.obj v) (f.env e) (xs.map f.obj) (f.world w) := rfl

theorem config_save (c : ListConfig S D P W) (k : List (Obj S D P × Env S D P)) :
    f.config (c.save k) = (f.config c).save (f.frames k) := by simp [Config.save, config, frames]

theorem result_save (u : ListResult S D P W) (k : List (Obj S D P × Env S D P)) :
    f.result (u.save k) = (f.result u).save (f.frames k) := by
  cases u <;> cases k <;> first | rfl | exact congrArg Result.more (f.config_save _ _)

@[simp] theorem terminal (u : ListResult S D P W) :
    (f.result u).terminal ↔ u.terminal := by cases u <;> rfl

theorem obj_injective (hs : Function.Injective f.sym) (hd : Function.Injective f.data)
    (hp : Function.Injective f.prim) : Function.Injective f.obj :=
  fun _ _ => (Proofs.objEq f hs hd hp _ _).mp

theorem result_injective (hs : Function.Injective f.sym) (hd : Function.Injective f.data)
    (hp : Function.Injective f.prim) (hw : Function.Injective f.world) :
    Function.Injective f.result :=
  Proofs.resultInjective f hs hd hp hw

/-- Lookup commutes even with repeated keys. No condition on the mapped values. -/
theorem lookup_env [DecidableEq S] [DecidableEq S'] (hs : Function.Injective f.sym)
    (x : S) (e : Env S D P) :
    lookup (f.sym x) (f.env e) = (lookup x e).map f.obj :=
  Proofs.lookupEnv f hs x e

theorem pushName_map [DecidableEq S] [DecidableEq S'] (hs : Function.Injective f.sym)
    (st : ListStore S D P W) : pushName (f.store st) = f.reply (pushName st) :=
  Proofs.pushNameMap f hs st

theorem popName_map (st : ListStore S D P W) : popName (f.store st) = f.reply (popName st) :=
  Proofs.popNameMap f st

theorem resume_map (rest : Obj S D P) (k : List (Obj S D P × Env S D P))
    (u : Action S D P × ListStore S D P W) :
    resume (f.obj rest) (f.frames k) (f.reply u) = f.result (resume rest k u) :=
  Proofs.resumeMap f rest k u

/-! ## Composing the local proof obligations -/

variable {f g} {r : Rules S W} {t : Rules S' W'} {s : Rules S'' W''}
variable {a : PrimSpec S D P W} {b : PrimSpec S' D' P' W'} {d : PrimSpec S'' D'' P'' W''}
variable {h : ListHandler S D P W} {j : ListHandler S' D' P' W'}

theorem respects_id (r : Rules S W) : (Map.id (D := D) (P := P)).Respects r r :=
  ⟨fun _ _ he => he, rfl, fun _ => rfl⟩

theorem Respects.comp (hg : g.Respects t s) (hf : f.Respects r t) : (g.comp f).Respects r s :=
  ⟨hg.injective.comp hf.injective, (congrArg g.sym hf.quote).trans hg.quote,
    fun w => by simp [Map.comp, hg.alloc, hf.alloc]⟩

theorem preserves_id (a : PrimSpec S D P W) : Map.id.Preserves a a := by
  intro p st u hu
  simpa using! hu

theorem lifts_id (a : PrimSpec S D P W) : Map.id.Lifts a a := by
  intro p st u hu
  exact ⟨u, by simpa using! hu, id_reply u⟩

theorem Preserves.comp (hg : g.Preserves b d) (hf : f.Preserves a b) : (g.comp f).Preserves a d :=
  fun p st u hu => by simpa using! hg _ _ _ (hf p st u hu)

theorem Lifts.comp (hg : g.Lifts b d) (hf : f.Lifts a b) : (g.comp f).Lifts a d := by
  intro p st v hv
  obtain ⟨y, hy, rfl⟩ := hg (f.prim p) (f.store st) v (by simpa using! hv)
  obtain ⟨x, hx, rfl⟩ := hf p st y hy
  exact ⟨x, hx, (comp_reply f g x).symm⟩

theorem commutes_id (h : ListHandler S D P W) : Map.id.Commutes h h :=
  fun p st => by simp; rfl

theorem Commutes.comp {k : ListHandler S'' D'' P'' W''}
    (hg : g.Commutes j k) (hf : f.Commutes h j) : (g.comp f).Commutes h k := by
  intro p st
  change k (g.prim (f.prim p)) _ = _
  rw [← comp_store, hg, hf, comp_reply]

theorem Commutes.preserves (hh : f.Commutes h j) : f.Preserves (graph h) (graph j) :=
  fun p st _ he => (hh p st).trans (congrArg f.reply he)

theorem Commutes.lifts (hh : f.Commutes h j) : f.Lifts (graph h) (graph j) :=
  fun p st _ he => ⟨h p st, rfl, (hh p st).symm.trans he⟩

theorem commutes_transport {inv : Map S' D' P' W' S D P W} (hi : inv.comp f = Map.id)
    (h : ListHandler S D P W) : f.Commutes h (f.transport inv h) := by
  intro p st
  change f.reply (h ((inv.comp f).prim p) (inv.store (f.store st))) = _
  rw [comp_store, hi, id_store]; rfl

section
variable {m : Type → Type} [Functor m] [LawfulFunctor m]
variable {hm : HandlerM m S D P (Env S D P) (Stack S D P) W}
variable {jm : HandlerM m S' D' P' (Env S' D' P') (Stack S' D' P') W'}
variable {km : HandlerM m S'' D'' P'' (Env S'' D'' P'') (Stack S'' D'' P'') W''}

theorem commutesM_id : Map.id.CommutesM hm hm := by
  intro p st
  rw [id_store, show Map.id.reply = _root_.id from funext id_reply, id_map]; rfl

theorem CommutesM.comp (hg : g.CommutesM jm km) (hf : f.CommutesM hm jm) :
    (g.comp f).CommutesM hm km := by
  intro p st
  change km (g.prim (f.prim p)) _ = _
  rw [← comp_store, hg, hf, Functor.map_map]; simp only [comp_reply]

end

/-! ## Separating the reserved symbol -/

theorem untagQuote_comp [DecidableEq S] (q : S) :
    (untagQuote q).comp (tagQuote q) = (Map.id : Map S D P W S D P W) := by
  simp only [comp, untagQuote, tagQuote, Map.id, Function.comp_def]
  congr 1; funext x
  by_cases hx : x = q <;> simp [hx]

theorem tagQuote_injective [DecidableEq S] (q : S) :
    Function.Injective (tagQuote (D := D) (P := P) (W := W) q).sym :=
  Function.LeftInverse.injective (g := (untagQuote (D := D) (P := P) (W := W) q).sym) (fun x =>
    congrArg (fun k : Map S D P W S D P W => k.sym x) (untagQuote_comp q))

theorem tagQuote_respects [DecidableEq S] (r : Rules S W) :
    (tagQuote (D := D) (P := P) r.quote).Respects r ⟨none, r.alloc⟩ :=
  ⟨tagQuote_injective _, by simp [tagQuote], fun _ => rfl⟩

/-- The ordinary name with the old reserved spelling has no preimage. -/
theorem tagQuote_ne_some [DecidableEq S] (q x : S) :
    (tagQuote (D := D) (P := P) (W := W) q).sym x ≠ some q := by
  by_cases hx : x = q <;> simp [tagQuote, hx]

/-! ## Partial and nondeterministic specifications -/

variable [DecidableEq S] [DecidableEq S']
variable {c : ListConfig S D P W} {u : ListResult S D P W} {v : ListResult S' D' P' W'} {n : Nat}

theorem Respects.map_step (hr : f.Respects r t) (hp : f.Preserves a b) (hu : Step r a c u) :
    Step t b (f.config c) (f.result u) :=
  Proofs.stepMap hr hp hu

theorem Respects.lift_step (hr : f.Respects r t) (hl : f.Lifts a b) (hv : Step t b (f.config c) v) :
    ∃ u, Step r a c u ∧ f.result u = v :=
  Proofs.stepLift hr hl hv

theorem Respects.step_image (hr : f.Respects r t) (hp : f.Preserves a b) (hl : f.Lifts a b) :
    Step t b (f.config c) v ↔ ∃ u, Step r a c u ∧ f.result u = v :=
  ⟨hr.lift_step hl, fun ⟨_, hu, he⟩ => he ▸ hr.map_step hp hu⟩

theorem Respects.map_runs (hr : f.Respects r t) (hp : f.Preserves a b) (hu : Runs r a n c u) :
    Runs t b n (f.config c) (f.result u) :=
  Proofs.runsMap hr hp hu

theorem Respects.lift_runs (hr : f.Respects r t) (hl : f.Lifts a b)
    (hv : Runs t b n (f.config c) v) : ∃ u, Runs r a n c u ∧ f.result u = v :=
  Proofs.runsLift hr hl hv

/-- Equality of sets of outcomes at the same exact transition count.
Different source outcomes can still have the same image. -/
theorem Respects.runs_image (hr : f.Respects r t) (hp : f.Preserves a b) (hl : f.Lifts a b) :
    Runs t b n (f.config c) v ↔ ∃ u, Runs r a n c u ∧ f.result u = v :=
  ⟨hr.lift_runs hl, fun ⟨_, hu, he⟩ => he ▸ hr.map_runs hp hu⟩

theorem Respects.map_within (hr : f.Respects r t) (hp : f.Preserves a b) (hu : Within r a n c u) :
    Within t b n (f.config c) (f.result u) := by
  obtain ⟨i, hi, hu, hend⟩ := hu
  exact ⟨i, hi, hr.map_runs hp hu, by simpa using hend⟩

theorem Respects.lift_within (hr : f.Respects r t) (hl : f.Lifts a b)
    (hv : Within t b n (f.config c) v) : ∃ u, Within r a n c u ∧ f.result u = v := by
  obtain ⟨i, hi, hv, hend⟩ := hv
  obtain ⟨u, hu, rfl⟩ := hr.lift_runs hl hv
  exact ⟨u, ⟨i, hi, hu, by simpa using hend⟩, rfl⟩

theorem Respects.within_image (hr : f.Respects r t) (hp : f.Preserves a b) (hl : f.Lifts a b) :
    Within t b n (f.config c) v ↔ ∃ u, Within r a n c u ∧ f.result u = v :=
  ⟨hr.lift_within hl, fun ⟨_, hu, he⟩ => he ▸ hr.map_within hp hu⟩

theorem Respects.step_iff (hr : f.Respects r t) (hp : f.Preserves a b) (hl : f.Lifts a b)
    (hi : Function.Injective f.result) : Step t b (f.config c) (f.result u) ↔ Step r a c u := by
  simp [hr.step_image hp hl, hi.eq_iff]

theorem Respects.runs_iff (hr : f.Respects r t) (hp : f.Preserves a b) (hl : f.Lifts a b)
    (hi : Function.Injective f.result) : Runs t b n (f.config c) (f.result u) ↔ Runs r a n c u := by
  simp [hr.runs_image hp hl, hi.eq_iff]

theorem Respects.within_iff (hr : f.Respects r t) (hp : f.Preserves a b) (hl : f.Lifts a b)
    (hi : Function.Injective f.result) :
    Within t b n (f.config c) (f.result u) ↔ Within r a n c u := by
  simp [hr.within_image hp hl, hi.eq_iff]

theorem Respects.stuck_iff (hr : f.Respects r t) (hp : f.Preserves a b) (hl : f.Lifts a b) :
    Stuck t b (f.config c) ↔ Stuck r a c := by
  simp [Stuck, hr.step_image hp hl]

theorem Respects.map_diverges (hr : f.Respects r t) (hp : f.Preserves a b) (hu : Diverges r a c) :
    Diverges t b (f.config c) := by
  obtain ⟨path, h₀, hs⟩ := hu
  exact ⟨f.config ∘ path, congrArg f.config h₀, fun i => hr.map_step hp (hs i)⟩

theorem Respects.lift_diverges (hr : f.Respects r t) (hl : f.Lifts a b)
    (hv : Diverges t b (f.config c)) : Diverges r a c :=
  Proofs.divergesLift hr hl hv

/-- Existence of an infinite path in either machine. No determinism,
totality or injectivity of results is needed. -/
theorem Respects.diverges_iff (hr : f.Respects r t) (hp : f.Preserves a b) (hl : f.Lifts a b) :
    Diverges t b (f.config c) ↔ Diverges r a c :=
  ⟨hr.lift_diverges hl, hr.map_diverges hp⟩

/-! ## Executable interpreters -/

theorem Respects.dispatch (hr : f.Respects r t) (c : ListConfig S D P W) :
    dispatch t (f.config c) = (dispatch r c).map f.result (Prod.map f.prim f.obj) :=
  Proofs.dispatchMap hr c

theorem Respects.step (hr : f.Respects r t) (hh : f.Commutes h j) (c : ListConfig S D P W) :
    step t j (f.config c) = f.result (step r h c) :=
  Forsp.step_iff.mp (hr.map_step hh.preserves (Forsp.step_iff.mpr rfl))

/-- Equality of the whole observation at every fuel bound, including
the continuation on suspension and the post-primitive store on failure. -/
theorem Respects.run (hr : f.Respects r t) (hh : f.Commutes h j) (n : Nat) (c : ListConfig S D P W) :
    run t j n (f.config c) = f.result (run r h n c) :=
  Forsp.run_iff.mp (hr.map_within hh.preserves (Forsp.run_iff.mpr rfl))

/-- Source and target may use different lawful storage implementations.
Only their list views need to agree under the map. -/
theorem Respects.run_view {E K E' K' : Type}
    [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]
    [LawfulEnv S (Obj S D P) E] [LawfulStack (Obj S D P) K]
    [EnvOps S' (Obj S' D' P') E'] [StackOps (Obj S' D' P') K']
    [LawfulEnv S' (Obj S' D' P') E'] [LawfulStack (Obj S' D' P') K']
    {hs : Handler S D P E K W} {jt : Handler S' D' P' E' K' W'}
    (hr : f.Respects r t) (hh : f.Commutes h j) (ih : Implements hs h) (ij : Implements jt j)
    (n : Nat) {x : Config S D P E K W} {y : Config S' D' P' E' K' W'}
    (hc : y.view _root_.id = f.config (x.view _root_.id)) :
    (Forsp.run t jt n y).view _root_.id = f.result ((Forsp.run r hs n x).view _root_.id) := by
  rw [Forsp.run_view ih, Forsp.run_view ij, hc, hr.run hh]

theorem Respects.runArray (hr : f.Respects r t) (hh : f.Commutes h j)
    (n : Nat) (c : ListConfig S D P W) :
    runArray t j n (f.config c) = f.result (runArray r h n c) := by
  rw [runArray_eq_run, runArray_eq_run, hr.run hh]

variable {m : Type → Type} [Monad m] [LawfulMonad m]
variable {hm : HandlerM m S D P (Env S D P) (Stack S D P) W}
variable {jm : HandlerM m S' D' P' (Env S' D' P') (Stack S' D' P') W'}

theorem Respects.stepM (hr : f.Respects r t) (hh : f.CommutesM hm jm) (c : ListConfig S D P W) :
    stepM t jm (f.config c) = f.result <$> stepM r hm c :=
  Proofs.stepMMap hr hh c

theorem Respects.runM (hr : f.Respects r t) (hh : f.CommutesM hm jm)
    (n : Nat) (c : ListConfig S D P W) :
    runM t jm n (f.config c) = f.result <$> runM r hm n c :=
  Proofs.runMMap hr hh n c

theorem Respects.runInteraction (hr : f.Respects r t) (hh : f.CommutesM hm jm)
    (n : Nat) (c : ListConfig S D P W) :
    runInteraction t jm n (f.config c) = f.result <$> runInteraction r hm n c := by
  rw [runInteraction_eq_runM, runInteraction_eq_runM, hr.runM hh]

end Silmaril.Calculi.Forsp.Map
