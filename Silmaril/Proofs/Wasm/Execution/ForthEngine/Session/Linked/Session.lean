module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Session.Adequacy
import Silmaril.Wasm.Execution.ForthLinked.Thms
import Silmaril.Wasm.Execution.Core.Entry.Thms

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Proofs

open Core SingleThreaded SingleThreaded.Det
open ForthLinked (Installed modInst linked Example)
variable {H : Type} {o : GrowOracle} {I : Store H → Prop} {s t : Store H}
  {a b : Nat} {qs : List Input} {rs : List Reply}

private theorem keeps : ForthLinked.KeepsFunctions (noHost (H := H)) :=
  fun _ _ _ _ _ h => h.elim

theorem sound {P : Numerics.Profile} {host : HostSemantics H}
    (keep : ForthLinked.KeepsFunctions host) (hi : Installed s a b) (h : Run (eval P host a) s qs t rs) :
    Run (Call P host (modInst a b)) s (qs.map encode) t rs ∧ Installed t a b := by
  induction h with
  | nil => exact ⟨.nil _, hi⟩
  | @cons s q t r qs u rs head _ ih =>
    obtain ⟨res, call, rfl⟩ := head
    have steps := ForthLinked.invoke_steps keep hi call
    have ok : Admitted (modInst a b) s (encode q) b :=
      ⟨ForthLinked.export_eq a b, ForthLinked.invoke_ok hi _ _⟩
    obtain ⟨rest, installed⟩ := ih (ForthLinked.installed_after keep hi steps)
    exact ⟨.cons (Call.of_steps ok steps) rest, installed⟩

theorem witnessed_iff (hi : Installed s a b) (h : Run (eval (profile o) noHost a) s qs t rs)
    (u : Store H) (as : List Reply) :
    Run (Call (profile o) noHost (modInst a b)) s (qs.map encode) u as ↔ u = t ∧ as = rs := by
  have core := (sound keeps hi h).1
  exact ⟨fun run => Run.unique (f := Call (profile o) noHost (modInst a b)) Call.unique run core,
    fun ⟨ht, hr⟩ => ht.symm ▸ hr.symm ▸ core⟩

private theorem finishes (word : Reusable o a I) :
    ForthLinked.WordFinishesOn (profile o) noHost a I := by
  intro s x hs
  obtain ⟨t, r, step, inv, ok⟩ := word s x hs
  rcases ok with ⟨y, eq⟩ | abrupt
  · exact ⟨t, r, step, .inl ⟨y, eq, inv⟩⟩
  · exact ⟨t, r, step, .inr abrupt⟩

private theorem restores (word : Reusable o a I) {x : ForthVM.Cell} {r : Result} (hs : I s)
    (call : Steps (profile o) noHost (invoke s a [.i32 x]) ⟨t, {}, r.toAdmin⟩) : I t := by
  obtain ⟨u, r', step, inv, _⟩ := word s x hs
  have eq := Entry.finishes_unique (one := r) (two := r') ⟨call, rfl⟩ ⟨step, rfl⟩
  have : t = u := congrArg Config.store eq.1
  exact this.symm ▸ inv

private theorem run_restores (word : Reusable o a I) {c st r} (hs : I s)
    (h : ForthLinked.Runs (profile o) noHost a s c st t r) : I t := by
  induction h with
  | answer _ | empty _ => exact hs
  | next _ _ ih => exact ih hs
  | word _ call _ ih => exact ih (restores (r := .values _) word hs call)
  | abrupt _ call _ => exact restores word hs call

theorem simulation (word : Reusable o a I) :
    Exact (eval (profile o) noHost a)
      (fun s q => Call (profile o) noHost (modInst a b) s (encode q)) (Rep a b I) := by
  refine Exact.of_forward ?_ ?_ (fun l r => Call.unique l r)
  · rintro _ _ ⟨rfl, _, hs⟩ q
    obtain ⟨t, r, h⟩ := ForthLinked.exists_run (finishes word) hs q.1 q.2
    exact ⟨t, .done r, r, h, rfl⟩
  · rintro _ _ q t _ ⟨rfl, hi, hs⟩ ⟨r, h, rfl⟩
    have steps := ForthLinked.invoke_steps keeps hi h
    have ok : Admitted (modInst a b) _ (encode q) b :=
      ⟨ForthLinked.export_eq a b, ForthLinked.invoke_ok hi _ _⟩
    exact ⟨t, Call.of_steps ok steps, rfl, ForthLinked.installed_after keeps hi steps,
      run_restores word hs h⟩

theorem sessions_iff (word : Reusable o a I) (hi : Installed s a b) (hs : I s) :
    Run (eval (profile o) noHost a) s qs t rs ↔
      Run (Call (profile o) noHost (modInst a b)) s (qs.map encode) t rs := by
  rw [← Run.map_iff]
  have hr : Rep a b I s s := ⟨rfl, hi, hs⟩
  constructor
  · intro h
    obtain ⟨_, r, rfl, _⟩ := (simulation word).runs.forward hr h
    exact r
  · intro h
    obtain ⟨_, r, rfl, _⟩ := (simulation word).runs.backward hr h
    exact r

theorem completes (word : Reusable o a I) (hi : Installed s a b) (hs : I s) (qs : List Input) :
    ∃ t rs, Run (Call (profile o) noHost (modInst a b)) s (qs.map encode) t rs ∧
      Installed t a b ∧ I t := by
  induction qs generalizing s with
  | nil => exact ⟨s, [], .nil _, hi, hs⟩
  | cons q qs ih =>
    obtain ⟨u, r, h⟩ := ForthLinked.exists_run (finishes word) hs q.1 q.2
    have step : eval (profile o) noHost a s q u (.done r) := ⟨_, h, rfl⟩
    obtain ⟨_, call, _, hi', hiu⟩ := (simulation word).forward ⟨rfl, hi, hs⟩ step
    obtain ⟨t, rs, rest, end_⟩ := ih hi' hiu
    exact ⟨t, _, .cons call rest, end_⟩

theorem example_reusable (e : Example) (o : GrowOracle) :
    Reusable o 0 (fun s => s = linked (e.store H) 0) := by
  rintro _ x rfl
  exact ⟨_, .values [.i32 (e.apply x)], ForthLinked.example_word_steps
    (ForthLinked.preserved 0 (s := e.store H) (i := 0) rfl) x, rfl, .inl ⟨_, rfl⟩⟩

theorem example_loaded (e : Example) (o : GrowOracle) :
    Loaded (profile o) noHost ⟨{}, e.module, []⟩ ⟨e.store H, ForthLinked.exampleInst⟩ ∧
    Loaded (profile o) noHost ⟨e.store H, ForthLinked.module, [.func 0]⟩
      ⟨linked (e.store H) 0, modInst 0 1⟩ := by
  have hs := ForthLinked.example_store_ok e H
  have ha := ForthLinked.example_import_ok e H
  exact ⟨⟨by constructor <;> simp, ⟨_, ForthLinked.example_valid e, .nil⟩,
    ⟨_, _, ForthLinked.example_instantiate _ _ e, ⟨.refl, rfl⟩, rfl⟩, hs⟩,
    ⟨hs, ⟨_, ForthLinked.valid, .cons ha .nil⟩,
      ⟨_, _, ForthLinked.instantiate _ _ ha, ⟨.refl, rfl⟩, rfl⟩, ForthLinked.linked_ok hs ha⟩⟩

theorem example_iff (e : Example) :
    let start := linked (e.store H) 0
    Run (Call (profile o) noHost (modInst 0 1)) start (qs.map encode) t rs ↔
      t = start ∧ rs = qs.map (expected e) := by
  let start := linked (e.store H) 0
  have runs : Run (eval (profile o) noHost 0) start qs start (qs.map (expected e)) := by
    induction qs with
    | nil => exact .nil _
    | cons q _ ih =>
      exact .cons ⟨_, ForthLinked.example_runs _ _ e q.1 q.2, rfl⟩ ih
  have hi : Installed start 0 1 := ForthLinked.installed (s := e.store H) (a := 0) rfl
  exact witnessed_iff hi runs t rs

end Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Proofs
