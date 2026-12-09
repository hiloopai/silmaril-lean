module

public import Silmaril.Machine.BPF.Isolation.Defs
public import Silmaril.Machine.BPF.Safety.Thms
public import Silmaril.Machine.BPF.Model.Thms
import Silmaril.Proofs.Machine.BPF.Isolation.Steps

public section

namespace Silmaril.Proofs.Machine.BPF.Isolation
open Silmaril.Machine.BPF
open Extended Isolation
open Safety (Facts Covers)

variable {H K σ T : Type} {cfg : Config} {env : Environment H K σ}
variable {p : Program H K} {ps : T → Program H K} {support : Verifier.Pred (Program H K)}

private theorem reserved {i} (lo : frameBase 0 ≤ i) (hi : i < frameBase 0 + frameSize) :
    stack i := by
  unfold stack maxFrames
  omega

/-- An arbitrary certificate can contain unreachable facts. Track confinement
only for the facts actually used along a concrete path. -/
private def Confined (a : Facts) : Prop := ∀ i ∈ a.written, stack i

private theorem store_confined {a : Facts} {size base off}
    (hc : Confined a) (span : Safety.inFrame size base off) : Confined (a.store size off) := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hi).1
    have lt := List.mem_range.mp hk
    obtain ⟨_, low, high, _⟩ := of_decide_eq_true span
    apply reserved <;> omega
  · exact hc i hi

private theorem analyze_confined {a b : Facts} {ins bs}
    (hc : Confined a) (h : Safety.analyze a ins = some bs) (hb : b ∈ bs) : Confined b := by
  unfold Safety.analyze at h
  split at h <;> (try split at h) <;> cases h
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  all_goals first
    | subst b; exact hc
    | rcases hb with rfl | rfl <;> exact hc
    | subst b; exact store_confined hc (And.left (by assumption))

private theorem transfer_confined {a b : Facts} {bs}
    (hc : Confined a) (h : Safety.transfer p a = some bs) (hb : b ∈ bs) : Confined b := by
  unfold Safety.transfer at h
  split at h
  · exact analyze_confined hc h hb
  · cases h

private theorem covers_view {a : Facts} {s : State σ} (w : World σ)
    (hc : Confined a) (h : Covers a s) : Covers a (view s w) := by
  refine ⟨h.pc, h.top, h.fp, h.ready, ?_, ?_⟩
  · intro i lo hi
    simpa [view, Semantics.refresh, overlay, reserved lo hi] using h.writable i lo hi
  · intro i hi
    simpa [view, Semantics.refresh, overlay, hc i hi] using h.written i hi

private theorem closed {cert : List Facts} {a}
    (ok : Verifier.checkCert Safety.entry (Safety.transfer p) cert = true) (ha : a ∈ cert) :
    ∃ bs, Safety.transfer p a = some bs ∧ ∀ b ∈ bs, b ∈ cert := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 a ha
  unfold Verifier.closedAt at h
  cases he : Safety.transfer p a with
  | none => rw [he] at h; cases h
  | some bs =>
    rw [he] at h
    exact ⟨bs, rfl, fun b hb => of_decide_eq_true (List.all_eq_true.mp h b hb)⟩

private def Valid (p : Program H K) : StepResult σ → Prop
  | .next s => ∃ cert a, Verifier.checkCert Safety.entry (Safety.transfer p) cert = true ∧
      a ∈ cert ∧ Confined a ∧ Covers a s
  | .stop (.exit _) _ => True
  | .stop (.fault _) _ => False

private theorem valid_start {fuel w ctx} (ok : Safety.check fuel p = true) :
    Valid p (.next (initial (σ := σ) w ctx)) := by
  let cert := Verifier.explore (Safety.transfer p) fuel [Safety.entry] []
  have checked : Verifier.checkCert Safety.entry (Safety.transfer p) cert = true := ok
  have covers := (Safety.models {} p (fun (_ : Request H K σ) _ => True)).start
    (initial w ctx) ⟨w, ctx, rfl⟩
  exact ⟨cert, Safety.entry, checked, of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1,
    fun _ hi => (List.not_mem_nil hi).elim, covers⟩

private theorem valid_step {s w r} (hv : Valid p (.next s))
    (edge : Step cfg p env (view s w) r) : Valid p r := by
  obtain ⟨cert, a, checked, ha, hc, covers⟩ := hv
  obtain ⟨bs, he, hb⟩ := closed checked ha
  obtain ⟨good, next⟩ := (Safety.models cfg p env).localStep a _ bs (covers_view w hc covers) he
  cases r with
  | next t =>
    obtain ⟨b, mem, covers'⟩ := next t edge
    exact ⟨cert, b, checked, hb b mem, transfer_confined hc he mem, covers'⟩
  | stop why t =>
    cases why with
    | exit => trivial
    | fault f => exact good f t edge

private theorem preserve (j : T) {x e z} (hv : Valid (ps j) (x.1 j))
    (he : (system support cfg env ps).step x e z) : Valid (ps j) (z.1 j) := by
  by_cases hj : j = e.1
  · obtain ⟨s, hs, edge, _⟩ := step_parts he
    subst j; rw [hs] at hv
    exact valid_step hv edge
  · rw [he.2 j hj]
    exact hv

/-- Each checked thread retains its invariant even when the other threads
are unchecked and make external calls. -/
private theorem valid_path {fuel w ctx es y} (j : T) (ok : Safety.check fuel (ps j) = true)
    (path : Model.Path (system support cfg env ps) (start w ctx) es y) :
    Valid (ps j) (y.1 j) := by
  exact path.invariant (inv := fun x => Valid (ps j) (x.1 j))
    (fun _ _ _ => preserve j) (valid_start ok)

theorem checked_thread {fuel w ctx es y} (j : T) (ok : Safety.check fuel (ps j) = true)
    (path : Model.Path (system support cfg env ps) (start w ctx) es y) (reason t) :
    y.1 j ≠ .stop (.fault reason) t := by
  intro bad
  have inv := valid_path j ok path
  rw [bad] at inv
  exact inv

private theorem valid_core {s : State σ} (inv : Valid p (.next s)) :
    ∃ i, fetch p s.pc = some (.core i) := by
  obtain ⟨_, a, checked, ha, _, hv⟩ := inv
  obtain ⟨_, h, _⟩ := closed checked ha
  unfold Safety.transfer at h
  rw [hv.pc] at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

theorem checked_core {fuel w ctx es y} (j : T) (ok : Safety.check fuel (ps j) = true)
    (path : Model.Path (system support cfg env ps) (start w ctx) es y) {s}
    (active : y.1 j = .next s) : ∃ i, fetch (ps j) s.pc = some (.core i) := by
  exact valid_core (active ▸ valid_path j ok path)

theorem checked_returns {fuel i es r} (ok : accepted fuel ps)
    (h : (profile support cfg env).allows ps i (.finite es r)) : ∃ v, r = .returned v := by
  obtain ⟨_, _, rfl, y, path, hf⟩ := h
  have good (j : T) : ∀ o, (Semantics.extendedVM support).next (ps j) (y.1 j) = .stop o →
      ∃ v, o = .returned v := by
    intro o ho
    cases he : y.1 j with
    | next => rw [he] at ho; cases ho
    | stop why t =>
      cases why with
      | exit v => rw [he] at ho; cases ho; exact ⟨v, rfl⟩
      | fault reason => exact (checked_thread j (ok j) path reason t he).elim
  cases r with
  | returned v => exact ⟨v, rfl⟩
  | faulted f => obtain ⟨_, bad⟩ := good f.1 _ hf; cases bad
  | ub => obtain ⟨j, hj⟩ := hf; obtain ⟨_, bad⟩ := good j _ hj; cases bad

variable {other : Environment H K σ}

private theorem change_step {x e y} (inv : ∀ j, Valid (ps j) (x.1 j))
    (edge : (system support cfg env ps).step x e y) :
    (system support cfg other ps).step x e y := by
  obtain ⟨s, hs, _, _⟩ := step_parts edge
  obtain ⟨i, hi⟩ := valid_core (hs ▸ inv e.1)
  refine ⟨?_, edge.2⟩
  have he := edge.1
  simp only [Model.VM.single, Semantics.extendedVM, hs] at he ⊢
  obtain ⟨a, ⟨d, _, ha, hw⟩, hl, hy⟩ := he
  refine ⟨a, ⟨d, ?_, ha, hw⟩, hl, hy⟩
  simp only [Admits, dispatch, view, Semantics.refresh, hi]

private theorem change_path {x es y} (inv : ∀ j, Valid (ps j) (x.1 j))
    (path : Model.Path (system support cfg env ps) x es y) :
    Model.Path (system support cfg other ps) x es y := by
  induction path with
  | nil => exact .nil _
  | cons edge _ ih => exact .cons (change_step inv edge) (ih (fun j => preserve j (inv j) edge))

theorem change_env {fuel i r} (ok : accepted fuel ps)
    (h : (profile support cfg env).allows ps i r) : (profile support cfg other).allows ps i r := by
  obtain ⟨hs, _, rfl, hr⟩ := h
  refine ⟨hs, _, rfl, ?_⟩
  cases r with
  | finite =>
    obtain ⟨y, hp, hf⟩ := hr
    exact ⟨y, change_path (fun j => valid_start (ok j)) hp, hf⟩
  | diverges =>
    obtain ⟨xs, hx, he⟩ := hr
    have inv (n) (j) : Valid (ps j) ((xs n).1 j) := by
      induction n with
      | zero => rw [hx]; exact valid_start (ok j)
      | succ n ih => exact preserve j ih (he n)
    exact ⟨xs, hx, fun n => change_step (inv n) (he n)⟩

theorem checked_nonempty {fuel} (ok : accepted fuel ps) (hs : ∀ j, support (ps j)) :
    (profile support cfg env).NonemptyOn ps := by
  let full : Environment H K σ := fun _ _ => True
  have total : (environment cfg full).Total := by
    intro w q
    let d : Oracle H K σ := noCalls 0
    refine ⟨_, _, d, ?_, rfl, rfl⟩
    unfold Admits
    cases dispatch cfg q.1 (view q.2 w) <;> trivial
  have nonempty : (profile support cfg full).NonemptyOn ps :=
    Model.denote_nonempty hs (fun _ => ⟨_, rfl⟩)
      ((Semantics.extendedVM support).concurrent_progress total ps)
  intro i
  obtain ⟨r, hr⟩ := nonempty i
  exact ⟨r, change_env ok hr⟩

end Silmaril.Proofs.Machine.BPF.Isolation
