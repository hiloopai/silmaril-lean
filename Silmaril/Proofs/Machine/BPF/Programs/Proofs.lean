module

public import Silmaril.Machine.BPF.Programs.Defs

public section
namespace Silmaril.Machine.BPF.Programs.Proofs

variable {α β : Type}

theorem decode_id (xs : List α) (id : α → Nat) (order : xs.map id = List.range xs.length)
    (n : Nat) (x : α) (h : xs[n]? = some x) : id x = n := by
  obtain ⟨hn, _⟩ := List.getElem?_eq_some_iff.mp h
  have eq := congrArg (fun ys : List Nat => ys[n]?) order
  rw [List.getElem?_map, h, List.getElem?_range hn] at eq
  exact Option.some.inj eq

theorem hook_runnable (h : Hook) : h.contract.progType ≠ .unspec := by
  cases h with
  | attach a => cases a <;> decide
  | _ => decide

theorem has_hook (p : ProgType) : (∃ h : Hook, h.contract.progType = p) ↔ p ≠ .unspec := by
  constructor
  · rintro ⟨h, rfl⟩
    exact hook_runnable h
  · intro hp
    have he : p.exampleHook?.map (fun h => h.contract.progType) = some p := by
      cases p <;> first | contradiction | rfl
    cases hx : p.exampleHook? with
    | none => simp [hx] at he
    | some h => exact ⟨h, by simpa [hx] using he⟩

theorem socket_bounds (len cap n : Nat) (word : UInt64)
    (h : socketLength? len cap word = some n) : min len cap ≤ n ∧ n ≤ len := by
  unfold socketLength? at h
  dsimp at h
  split at h
  · contradiction
  · cases h
    omega

theorem field_valid (fs : List Field) (o w : Nat) (f : Field) (h : field? fs o w = some f) :
    f ∈ fs ∧ f.offset = o ∧ w = f.kind.width ∧ o % w = 0 := by
  simp [field?, Option.bind_eq_some_iff] at h
  obtain ⟨ha, hw⟩ := h
  have hf := List.find?_some ha
  exact ⟨List.mem_of_find?_eq_some ha, by simpa using hf, hw⟩

theorem replay_iff (p : Profile) (handle : Handler α) (s t : State α) (es : List Event) :
    replay? p handle s es = some t ↔ Run p (concrete handle) s es t := by
  constructor
  · induction es generalizing s with
    | nil => intro h; cases Option.some.inj h; exact .nil _
    | cons e es ih =>
      simp only [replay?]
      split
      · intro h
        obtain ⟨v, hv, ht⟩ := Option.bind_eq_some_iff.mp h
        exact .cons (by assumption) hv (ih v ht)
      · simp
  · intro h
    induction h with
    | nil => rfl
    | cons hp he _ ih =>
      unfold concrete at he
      simp [replay?, hp, he, ih]

theorem invoke_iff (p : Profile) (handle : Handler α) (s t : State α)
    (es : List Event) (word : UInt64) (v : Verdict) :
    invoke? p handle s es word = some (t, v) ↔
      Invocation p (concrete handle) s es word t v := by
  simp [invoke?, Invocation, Option.bind_eq_some_iff, replay_iff]

theorem simulate (p : Profile) (a : Model α) (b : Model β) (rel : α → β → Prop)
    (sim : Simulates a b rel) {s t : α} {es : List Event} (h : Run p a s es t)
    (u : β) (start : rel s u) : ∃ v, Run p b u es v ∧ rel t v := by
  induction h generalizing u with
  | nil => exact ⟨u, .nil _, start⟩
  | cons hp he _ ih =>
    obtain ⟨v, hv, hr⟩ := sim _ _ _ _ start he
    obtain ⟨z, hz, hend⟩ := ih v hr
    exact ⟨z, .cons hp hv hz, hend⟩

theorem context_sim (handle : Handler α) :
    Simulates (concrete handle) contextOnly (fun s m => s.ctx = m) := by
  intro s m e t hs he
  subst m
  refine ⟨t.ctx, ?_, rfl⟩
  cases e with
  | call => trivial
  | read o w v =>
    simp [concrete, effect?] at he
    exact ⟨he.1, congrArg State.ctx he.2.symm⟩
  | write o w v =>
    exact congrArg State.ctx (Option.some.inj he).symm

theorem invoke_context (p : Profile) (handle : Handler α) {s t : State α}
    {es : List Event} {word : UInt64} {v : Verdict}
    (h : invoke? p handle s es word = some (t, v)) :
    Invocation p contextOnly s.ctx es word t.ctx v := by
  obtain ⟨run, ret⟩ := (invoke_iff ..).mp h
  obtain ⟨m, projected, rfl⟩ := simulate p _ _ _ (context_sim handle) run s.ctx rfl
  exact ⟨projected, ret⟩

theorem run_permitted (p : Profile) (a : Model α) {s t : α} {es : List Event}
    (h : Run p a s es t) : es.all p.permits = true := by
  induction h with
  | nil => rfl
  | cons hp _ _ ih => simp [hp, ih]

theorem permissions_iff (p : Profile) (es : List Event) :
    Run p permissionsOnly () es () ↔ es.all p.permits = true := by
  refine ⟨run_permitted p _, ?_⟩
  induction es with
  | nil => intro _; exact .nil _
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true]
    intro h
    exact .cons h.1 True.intro (ih h.2)

theorem write_valid (p : Profile) (o w : Nat) (v : Value)
    (h : p.permits (.write o w v) = true) :
    ∃ f ∈ p.hook.fields p.schema, f.offset = o ∧ w = f.kind.width ∧ o % w = 0 ∧
      f.writable = true ∧ f.kind.accepts v = true := by
  simp only [Profile.permits, Option.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨f, hf, hw, hv⟩ := h
  obtain ⟨hm, ho, hn, ha⟩ := field_valid _ _ _ _ hf
  exact ⟨f, hm, ho, hn, ha, hw, hv⟩

theorem frame (p : Profile) (handle : Handler α) (i : Nat)
    (readOnly : ∀ f ∈ p.hook.fields p.schema, f.offset = i → f.writable = false)
    (preserve : ∀ c args s r t, p.allows c = true → handle c args s = some (r, t) →
      t.ctx i = s.ctx i)
    {s t : State α} {es : List Event} (run : Run p (concrete handle) s es t) :
    t.ctx i = s.ctx i := by
  induction run with
  | nil => rfl
  | @cons s t _ e _ hp he _ ih =>
    rw [ih]
    cases e with
    | read =>
      simp [concrete, effect?] at he
      rw [he.2]
    | write o w v =>
      obtain ⟨f, hf, ho, _, _, hw, _⟩ := write_valid _ _ _ _ hp
      have ne : i ≠ o := by
        intro eq
        rw [readOnly f hf (ho.trans eq.symm)] at hw
        contradiction
      simp [concrete, effect?] at he
      rw [← he]
      simp [Store.put, ne]
    | call c args v =>
      simp [concrete, effect?, Option.bind_eq_some_iff] at he
      exact preserve c args s v t hp he

theorem xdp_frame {s t : State (Option UInt32)} {es : List Event}
    (h : replay? Xdp.profile Xdp.handle s es = some t) : t.ctx = s.ctx := by
  funext i
  refine frame _ _ i ?_ ?_ ((replay_iff ..).mp h)
  · have allRO : (Xdp.profile.hook.fields Xdp.profile.schema).all (!·.writable) = true := by decide
    intro f hf _
    simpa using List.all_eq_true.mp allRO f hf
  · intro c args s r t _ he
    unfold Xdp.handle at he
    split at he
    · split at he <;> cases he <;> rfl
    · contradiction

theorem allows_iff (p : Profile) (c : Callee) :
    p.allows c = true ↔ p.supports c = true ∧ ∃ r, p.resolve c = some r ∧
      (r.gplOnly = true → p.gplCompatible = true) ∧ (r.maySleep = true → p.sleepable = true) := by
  unfold Profile.allows
  cases hr : p.resolve c with
  | none => simp
  | some r => cases hg : r.gplOnly <;> cases hs : r.maySleep <;> simp [hg, hs]

theorem weaken (p q : Profile) (a : Model α) (same : p.hook = q.hook)
    (perm : ∀ e, p.permits e = true → q.permits e = true)
    {s t : α} {es : List Event} {word : UInt64} {v : Verdict}
    (h : Invocation p a s es word t v) : Invocation q a s es word t v := by
  obtain ⟨run, ret⟩ := h
  refine ⟨?_, same ▸ ret⟩
  induction run with
  | nil => exact .nil _
  | cons hp he _ ih => exact .cons (perm _ hp) he ih

theorem socket_length_preserved {s t : State UInt32} {es : List Event}
    (h : replay? SocketFilter.profile SocketFilter.handle s es = some t) : t.ctx 0 = s.ctx 0 := by
  refine frame _ _ 0 ?_ ?_ ((replay_iff ..).mp h)
  · have ro : (SocketFilter.profile.hook.fields SocketFilter.profile.schema).all
        (fun f => f.offset != 0 || !f.writable) = true := by decide
    intro f hf ho
    simpa [ho] using List.all_eq_true.mp ro f hf
  · intro c args s r t _ he
    unfold SocketFilter.handle at he
    split at he
    · cases he; rfl
    · contradiction

end Silmaril.Machine.BPF.Programs.Proofs
