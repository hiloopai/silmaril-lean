module

public import Silmaril.Machine.BPF.Programs.Defs
import Silmaril.Proofs.Machine.BPF.Programs.Proofs

/-! Identifier, access, frame and simulation theorems for Linux hook profiles. -/

public section
namespace Silmaril.Machine.BPF.Programs

variable {α β : Type}

theorem ProgType.ofId_id (x : ProgType) : ProgType.ofId? x.id = some x := by
  cases x <;> rfl

theorem ProgType.id_ofId (n : Nat) (x : ProgType) (h : ProgType.ofId? n = some x) : x.id = n :=
  Proofs.decode_id ProgType.all ProgType.id (by decide) n x h

theorem AttachType.ofId_id (x : AttachType) : AttachType.ofId? x.id = some x := by
  cases x <;> rfl

theorem AttachType.id_ofId (n : Nat) (x : AttachType) (h : AttachType.ofId? n = some x) : x.id = n :=
  Proofs.decode_id AttachType.all AttachType.id (by decide) n x h

set_option maxRecDepth 4096 in
theorem helper_count : helperNames.length = 212 := by decide

theorem hook_runnable (h : Hook) : h.contract.progType ≠ .unspec :=
  Proofs.hook_runnable h

theorem has_hook (p : ProgType) : (∃ h : Hook, h.contract.progType = p) ↔ p ≠ .unspec :=
  Proofs.has_hook p

theorem socket_bounds (len cap n : Nat) (word : UInt64)
    (h : socketLength? len cap word = some n) : min len cap ≤ n ∧ n ≤ len :=
  Proofs.socket_bounds len cap n word h

theorem field_valid (fs : List Field) (o w : Nat) (f : Field) (h : field? fs o w = some f) :
    f ∈ fs ∧ f.offset = o ∧ w = f.kind.width ∧ o % w = 0 :=
  Proofs.field_valid fs o w f h

theorem replay_iff (p : Profile) (handle : Handler α) (s t : State α) (es : List Event) :
    replay? p handle s es = some t ↔ Run p (concrete handle) s es t :=
  Proofs.replay_iff p handle s t es

theorem invoke_iff (p : Profile) (handle : Handler α) (s t : State α)
    (es : List Event) (word : UInt64) (v : Verdict) :
    invoke? p handle s es word = some (t, v) ↔
      Invocation p (concrete handle) s es word t v :=
  Proofs.invoke_iff p handle s t es word v

theorem simulate (p : Profile) (a : Model α) (b : Model β) (rel : α → β → Prop)
    (sim : Simulates a b rel) {s t : α} {es : List Event} (h : Run p a s es t)
    (u : β) (start : rel s u) : ∃ v, Run p b u es v ∧ rel t v :=
  Proofs.simulate p a b rel sim h u start

theorem context_sim (handle : Handler α) :
    Simulates (concrete handle) contextOnly (fun s m => s.ctx = m) :=
  Proofs.context_sim handle

theorem invoke_context (p : Profile) (handle : Handler α) {s t : State α}
    {es : List Event} {word : UInt64} {v : Verdict}
    (h : invoke? p handle s es word = some (t, v)) :
    Invocation p contextOnly s.ctx es word t.ctx v :=
  Proofs.invoke_context p handle h

theorem run_permitted (p : Profile) (a : Model α) {s t : α} {es : List Event}
    (h : Run p a s es t) : es.all p.permits = true :=
  Proofs.run_permitted p a h

theorem permissions_iff (p : Profile) (es : List Event) :
    Run p permissionsOnly () es () ↔ es.all p.permits = true :=
  Proofs.permissions_iff p es

theorem write_valid (p : Profile) (o w : Nat) (v : Value)
    (h : p.permits (.write o w v) = true) :
    ∃ f ∈ p.hook.fields p.schema, f.offset = o ∧ w = f.kind.width ∧ o % w = 0 ∧
      f.writable = true ∧ f.kind.accepts v = true :=
  Proofs.write_valid p o w v h

theorem frame (p : Profile) (handle : Handler α) (i : Nat)
    (readOnly : ∀ f ∈ p.hook.fields p.schema, f.offset = i → f.writable = false)
    (preserve : ∀ c args s r t, p.allows c = true → handle c args s = some (r, t) →
      t.ctx i = s.ctx i)
    {s t : State α} {es : List Event} (run : Run p (concrete handle) s es t) :
    t.ctx i = s.ctx i :=
  Proofs.frame p handle i readOnly preserve run

theorem xdp_frame {s t : State (Option UInt32)} {es : List Event}
    (h : replay? Xdp.profile Xdp.handle s es = some t) : t.ctx = s.ctx :=
  Proofs.xdp_frame h

theorem allows_iff (p : Profile) (c : Callee) :
    p.allows c = true ↔ p.supports c = true ∧ ∃ r, p.resolve c = some r ∧
      (r.gplOnly = true → p.gplCompatible = true) ∧ (r.maySleep = true → p.sleepable = true) :=
  Proofs.allows_iff p c

theorem weaken (p q : Profile) (a : Model α) (same : p.hook = q.hook)
    (perm : ∀ e, p.permits e = true → q.permits e = true)
    {s t : α} {es : List Event} {word : UInt64} {v : Verdict}
    (h : Invocation p a s es word t v) : Invocation q a s es word t v :=
  Proofs.weaken p q a same perm h

theorem invoke_permissions (p : Profile) (a : Model α)
    {s t : α} {es : List Event} {word : UInt64} {v : Verdict}
    (h : Invocation p a s es word t v) : Invocation p permissionsOnly () es word () v :=
  ⟨(permissions_iff p es).mpr (run_permitted p a h.1), h.2⟩

theorem socket_length_preserved {s t : State UInt32} {es : List Event}
    (h : replay? SocketFilter.profile SocketFilter.handle s es = some t) : t.ctx 0 = s.ctx 0 :=
  Proofs.socket_length_preserved h

theorem xdp_redirect (s : State (Option UInt32)) (index : UInt64) :
    invoke? Xdp.profile Xdp.handle s [.call (.helper 23) [.scalar index, .scalar 0] (.scalar 4)]
      4 = some ({ s with host := some index.toUInt32 }, .redirect) := by rfl

end Silmaril.Machine.BPF.Programs
