module

public import Silmaril.Cerberus.Core.MemoryTrace.Defs
import Silmaril.Proofs.Cerberus.Core.MemoryTrace.LTS

@[expose] public section
namespace Silmaril.Cerberus.Core.MemoryTrace

open Dynamics Interleave

variable (file : Program) (labels : Labels)

private theorem finishedSilent {wc : Bool} {m : Mem.Concrete.State} {v : Val} {k : List Frame}
    {xs : List Access} {es : Option String} {t : State} (hk : annotationsOnly k = some xs)
    (hs : Step file labels wc ⟨.value v,k,m⟩ es t) : es = none := by
  cases hs with
  | next | choose | update => rfl
  | memory hr =>
    cases k with
    | nil => rw [requestAux_value_nil] at hr; cases hr
    | cons f rest =>
      cases f with
      | annotations ys =>
        cases rest with
        | nil => rw [requestAux_value_annotations] at hr; cases hr
        | cons f rest =>
          cases f with
          | annotations zs => rw [requestAux_value_merge] at hr; cases hr
          | _ => simp [annotationsOnly] at hk
      | _ => simp [annotationsOnly] at hk

private theorem finishedLocal {wc : Bool} {m : Mem.Concrete.State} {v : Val} {k : List Frame}
    {xs : List Access} {es : List String} {t : State} (hk : annotationsOnly k = some xs)
    (h : Local file labels wc ⟨.value v,k,m⟩ es t) : es = [] := by
  suffices ∀ s, s.control = .value v → annotationsOnly s.stack = some xs →
    ∀ ev t, Local file labels wc s ev t → ev = [] from this _ rfl hk _ _ h
  intro s hv ha ev t run
  induction run with
  | refl => rfl
  | head step rest ih =>
    rename_i s t u name remaining
    obtain ⟨c,k,m⟩ := s
    change c = .value v at hv
    subst c
    have hn := finishedSilent file labels ha step
    have ⟨ht, hk', _⟩ := finished_step file labels ha step.forget
    rw [hn, ih ht hk']
    rfl

private theorem driveStep {ts : List (Nat × (Control × List Frame))} {i : Nat} (hp : Pending ts i)
    {done : List (Nat × (Val × List Access))} {k : List Frame} {wc : Bool} {s t : State}
    {es : Option String} (unfinished : Unfinished s)
    (h : Step file labels (taskFlag wc k ts) s es t) :
    Local file labels wc ⟨.interleave done (ts ++ [(i,s.control,s.stack)]),k,s.memory⟩ es.toList
      ⟨.interleave done (ts ++ [(i,t.control,t.stack)]),k,t.memory⟩ := by
  cases h with
  | next hr hc =>
    exact .single (.choose (requestAux_drive_next file labels hp _ done _ _ _ _ k wc unfinished hr hc)
      (plain_interleave _ _))
  | choose hr hc =>
    exact .single (.choose (requestAux_drive_choose file labels hp _ done _ _ _ _ k wc unfinished hr hc)
      (plain_interleave _ _))
  | memory hr =>
    exact .head (.choose (requestAux_drive_memory file labels hp _ _ done _ _ _ _ _ k wc unfinished hr)
      (plain_commitMemory _ _ _)) (.single (.memory (requestAux_commitMemory file labels _ _ _ _ k wc)))
  | update hr =>
    exact .head (.choose (requestAux_drive_update file labels hp _ _ done _ _ _ _ k wc unfinished hr)
      (plain_commitUpdate _ _)) (.single (.update (requestAux_commitUpdate file labels _ _ _ k wc)))

theorem driveTaskProof {ts : List (Nat × (Control × List Frame))} {i : Nat} (hp : Pending ts i)
    {done : List (Nat × (Val × List Access))} {k : List Frame} {wc : Bool} {c : Control}
    {fr : List Frame} {m m' : Mem.Concrete.State} {v : Val} {xs : List Access} {es : List String}
    (h : Task file labels (taskFlag wc k ts) ⟨c,fr,m⟩ es v xs m') :
    Local file labels wc ⟨.interleave done (ts ++ [(i,c,fr)]),k,m⟩ es
      ⟨.interleave ((i,v,xs) :: done) ts,k,m'⟩ := by
  obtain ⟨k', run, hk'⟩ := h
  suffices ∀ s ev t, Local file labels (taskFlag wc k ts) s ev t → t = ⟨.value v,k',m'⟩ →
      Local file labels wc ⟨.interleave done (ts ++ [(i,s.control,s.stack)]),k,s.memory⟩ ev
        ⟨.interleave ((i,v,xs) :: done) ts,k,m'⟩ from this _ _ _ run rfl
  intro s ev t run
  induction run with
  | refl =>
    rintro rfl
    exact .single (.choose (requestAux_finish file labels hp m' done v k' xs k wc hk') (plain_interleave _ _))
  | head step rest ih =>
    rename_i s t u name remaining
    rintro rfl
    specialize ih rfl
    rcases unfinished_or_finished s with hunf | ⟨v0,xs0,hc,hk⟩
    · exact (driveStep file labels hp hunf step).trans ih
    · obtain ⟨cs,ks,ms⟩ := s
      change cs = .value v0 at hc
      subst cs
      have all := Local.head step rest
      have he := finishedLocal file labels hk all
      obtain ⟨hv, hx, hm⟩ := finished_reaches file labels hk all.forgetProof
      simp only [Control.value.injEq] at hv hx hm
      rw [hk', Option.some.injEq] at hx
      subst hv hx hm
      rw [he]
      exact .single (.choose (requestAux_finish file labels hp _ done _ ks _ k wc hk) (plain_interleave _ _))

theorem Tasks.indices {wc : Bool} {k : List Frame} {ts : List (Nat × (Control × List Frame))}
    {m m' : Mem.Concrete.State} {result : List (Nat × (Val × List Access))} {es : List String}
    (h : Tasks file labels wc k ts m es result m') : result.map (·.1) = ts.map (·.1) := by
  induction h with
  | nil => rfl
  | snoc _ _ ih => simp [ih]

theorem arena {wc : Bool} {k : List Frame} {ts : List (Nat × (Control × List Frame))}
    {m m' : Mem.Concrete.State} {result : List (Nat × (Val × List Access))} {es : List String}
    (h : Tasks file labels wc k ts m es result m') (fresh : (ts.map (·.1)).Nodup)
    (idle : ∀ t ∈ ts, activeCall t.2.1 t.2.2 = false) (done : List (Nat × (Val × List Access))) :
    Local file labels wc ⟨.interleave done ts,k,m⟩ es ⟨.interleave (result ++ done) [],k,m'⟩ := by
  induction h generalizing done with
  | nil => exact .refl
  | @snoc ts i c fr m m' m'' v xs a b result run _ ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, List.nodup_cons,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, List.mem_singleton, true_and] at fresh
    have hp : Pending ts i := ⟨fun hi => fresh.2 i hi i rfl rfl, fun t ht => idle t (List.mem_append_left _ ht)⟩
    refine (driveTaskProof file labels hp run).trans ?_
    simpa using ih fresh.1 (fun t ht => idle t (List.mem_append_left _ ht)) ((i,v,xs) :: done)

theorem unseqProof {wc : Bool} {k : List Frame} {ann : List Annot} {es : List EE} {env : Env}
    {m m' : Mem.Concrete.State} {result : List (Nat × (Val × List Access))} {evs : List String}
    (h : Tasks file labels wc k (unseqTasks es env) m evs result m')
    (reads : ∀ x ∈ result, ∀ a ∈ x.2.2, a.write = false) :
    Local file labels wc ⟨.effectExpr (.mk ann (.unseq es)) env,k,m⟩ evs
      ⟨.value (.tuple (result.map (·.2.1))),.annotations (result.flatMap (·.2.2)) :: k,m'⟩ := by
  have hidx : result.map (·.1) = List.range es.length := by rw [h.indices, unseqTasks_indices]
  refine .head (.next (requestAux_unseq file labels m ann es env k wc) (plain_interleave _ _)) ?_
  have ar := arena file labels h (by rw [unseqTasks_indices]; exact List.nodup_range) (by
    intro t ht
    simp only [unseqTasks, List.mem_map] at ht
    obtain ⟨p, _, rfl⟩ := ht
    exact activeCall_effectExpr p.1 env) []
  rw [List.append_nil] at ar
  have order := List.pairwise_lt_range (n := es.length)
  rw [← hidx, List.pairwise_map] at order
  simpa using ar.tail (.next (requestAux_end file labels m' result k wc (noRace_of_reads reads)
    (order.imp Nat.le_of_lt)) ⟨(fun _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩)

end Silmaril.Cerberus.Core.MemoryTrace
