module

public import Silmaril.Process.Mt.Refine.Defs

/-!
# Proofs: refinement morphisms induce simulations of process models

The header is `Silmaril/Process/Mt/Refine/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.Refine

open Silmaril.X86 (Word)
open Silmaril.Process (Memory)
open Silmaril.Process.Mt

/-! ## Renaming lemmas -/

section
variable {σ τ : Type} (f : σ → τ)

theorem mapTh_setTh (th : Nat → Option (TRec σ)) (t : Nat) (r : TRec σ) :
    mapTh f (setTh th t r) = setTh (mapTh f th) t (r.map f) := by
  funext u; by_cases hu : u = t <;> simp [mapTh, setTh, upd, hu]

theorem mapTh_id (th : Nat → Option (TRec σ)) : th = mapTh (fun s => s) th := by
  funext t; cases h : th t with
  | none => simp [mapTh, h]
  | some r => rcases r with ⟨st, c⟩; cases st <;> simp [mapTh, h, TRec.map, TSt.map, Function.comp_def]

theorem TRec.map_wake (r : TRec σ) : (r.wake).map f = (r.map f).wake := by
  rcases r with ⟨st, c⟩; cases st <;> rfl

theorem mapTh_wakeAll (th : Nat → Option (TRec σ)) (ws : List Nat) :
    mapTh f (wakeAll th ws) = wakeAll (mapTh f th) ws := by
  funext u
  by_cases hu : u ∈ ws
  · cases h : th u <;> simp [mapTh, wakeAll, hu, h, TRec.map_wake]
  · simp [mapTh, wakeAll, hu]

theorem isExited_map (st : TSt σ) : (st.map f).isExited = st.isExited := by
  cases st <;> rfl

theorem liveT_map {th : Nat → Option (TRec σ)} {t : Nat} : LiveT (mapTh f th) t ↔ LiveT th t := by
  constructor
  · rintro ⟨r, hr, he⟩
    cases h : th t with
    | none => simp [mapTh, h] at hr
    | some r0 =>
      simp only [mapTh, h, Option.map_some, Option.some.injEq] at hr
      subst hr
      exact ⟨r0, h, by simpa [TRec.map, isExited_map] using he⟩
  · rintro ⟨r, hr, he⟩
    exact ⟨r.map f, by simp [mapTh, hr], by simpa [TRec.map, isExited_map] using he⟩

theorem exLive_map {th : Nat → Option (TRec σ)} :
    (∃ u, LiveT (mapTh f th) u) ↔ ∃ u, LiveT th u :=
  exists_congr fun _ => liveT_map f

theorem lastExit_map (th : Nat → Option (TRec σ)) (c : Nat) :
    lastExit (mapTh f th) c = lastExit th c := by
  unfold lastExit
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((exLive_map f).1 h1) h2
  · exact absurd ((exLive_map f).2 h2) h1
  · rfl

theorem waiting_map {th : Nat → Option (TRec σ)} {a t : Nat} (h : Waiting th a t) :
    Waiting (mapTh f th) a t := by
  obtain ⟨r, k, hr, hst⟩ := h
  exact ⟨r.map f, f ∘ k, by simp [mapTh, hr], by simp [TRec.map, hst, TSt.map]⟩

theorem wakes_map {th : Nat → Option (TRec σ)} {a n : Nat} {ws : List Nat} (h : Wakes th a n ws) :
    Wakes (mapTh f th) a n ws :=
  ⟨h.1, h.2.1, fun t ht => waiting_map f (h.2.2 t ht)⟩

end

/-! ## The induced simulation -/

section
variable {γ : Type} {U V : UIsa γ} {Ok : PlainCond} {M N : MemSys}
  {P : PrimTable γ} {base : Base γ} (u : UIsa.Hom U V) (h : MemSys.Hom Ok M N)

/-- Silent paths of the source memory system are matched by silent paths of the target. -/
theorem silents {s n s' : _} (hr : h.R s n) (hp : Relation.ReflTransGen M.silent s s') :
    ∃ n', Relation.ReflTransGen N.silent n n' ∧ h.R s' n' := by
  induction hp with
  | refl => exact ⟨n, .refl, hr⟩
  | tail _ hs ih =>
    obtain ⟨n₁, p₁, r₁⟩ := ih
    obtain ⟨n₂, p₂, r₂⟩ := h.silent r₁ hs
    exact ⟨n₂, p₁.trans p₂, r₂⟩

/-- Silent paths of the memory system are process runs (`flush` steps). -/
theorem flushes {D : MtCfg V.St γ N.S} {n' : N.S} (hp : Relation.ReflTransGen N.silent D.ms n') :
    MtReach V N P base D { D with ms := n' } := by
  obtain ⟨th, ms, ps, g, mt, st⟩ := D
  induction hp with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (MtStep.flush (C := { th, ms := _, ps, g, mt, status := st }) hs)

variable {u h}

theorem live_of {C : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S} (hD : CfgRel u h C D)
    (hl : C.Live U) : D.Live V := by
  obtain ⟨-, -, -, hg, -, hs⟩ := hD
  exact ⟨hs ▸ hl.1, by rw [hg, u.ended]; exact hl.2⟩

theorem sh_eq {C : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S} (hD : CfgRel u h C D) :
    D.sh N = C.sh M := by
  obtain ⟨-, hR, hp, hg, hm, -⟩ := hD
  simp [MtCfg.sh, h.mem hR, hp, hg, hm]

theorem th_of {C : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S} (hD : CfgRel u h C D) {t : Nat}
    {r : TRec U.St} (ht : C.th t = some r) : D.th t = some (r.map u.f) := by
  rw [hD.1]; simp [mapTh, ht]

theorem step_of {C : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S} (hD : CfgRel u h C D) {t : Nat}
    {s : U.St} {o : UOut U.St γ} (hs : U.step t s (M.view C.ms t) C.g o) :
    V.step t (u.f s) (N.view D.ms t) D.g (o.map u.f) := by
  rw [h.view hD.2.1, hD.2.2.2.1]; exact u.step hs

/-- **One step of the strict process is matched by a run of the permissive one.** -/
theorem step_sim (hok : U.PlainOk Ok) {C C' : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S}
    (hD : CfgRel u h C D) (hst : MtStep U M P base C C') :
    ∃ D', MtReach V N P base D D' ∧ CfgRel u h C' D' := by
  have hD0 := hD
  obtain ⟨th, n, ps, g, mt, st⟩ := D
  obtain ⟨hth, hR, hps, hg, hmt, hst0⟩ := hD
  simp only at hth hps hg hmt hst0
  subst hth hps hg hmt hst0
  have hmem : N.mem n = M.mem C.ms := h.mem hR
  cases hst with
  | @user t r s s' es m ms' hl ht hr hs hm =>
    obtain ⟨n₁, n', hu, hp, hR'⟩ := h.user hR (hok _ _ _ _ _ _ _ hs) hm
    refine ⟨_, (Relation.ReflTransGen.single
      (MtStep.user (P := P) (base := base) (r := r.map u.f) (s := u.f s) (live_of hD0 hl)
        (th_of hD0 ht) (by simp [TRec.map, hr, TSt.map]) (step_of hD0 hs) hu)).trans
      (flushes hp), ?_⟩
    exact ⟨by rw [mapTh_setTh]; rfl, hR', rfl, rfl, rfl, rfl⟩
  | @lib t r s s' m g' hl ht hr hy hs =>
    refine ⟨_, .single (MtStep.lib (P := P) (base := base) (r := r.map u.f) (s := u.f s)
      (live_of hD0 hl) (th_of hD0 ht) (by simp [TRec.map, hr, TSt.map]) (h.synced hR hy)
      (step_of hD0 hs)), ?_⟩
    exact ⟨by rw [mapTh_setTh]; rfl, h.put hR _, rfl, rfl, rfl, rfl⟩
  | @prim t r s p args k sp ret sh2 hl ht hr hy hs hp hpre hpost =>
    refine ⟨_, .single (MtStep.prim (P := P) (base := base) (r := r.map u.f) (s := u.f s)
      (live_of hD0 hl) (th_of hD0 ht) (by simp [TRec.map, hr, TSt.map]) (h.synced hR hy)
      (step_of hD0 hs) hp (by rw [sh_eq hD0]; exact hpre) (by rw [sh_eq hD0]; exact hpost)), ?_⟩
    exact ⟨by rw [mapTh_setTh]; rfl, h.put hR _, rfl, rfl, rfl, rfl⟩
  | @gettid t r s args k ch hl ht hr hy hs =>
    refine ⟨_, .single (MtStep.gettid (P := P) (base := base) (r := r.map u.f) (s := u.f s)
      (live_of hD0 hl) (th_of hD0 ht) (by simp [TRec.map, hr, TSt.map]) (h.synced hR hy)
      (step_of hD0 hs)), ?_⟩
    exact ⟨by rw [mapTh_setTh]; rfl, hR, rfl, rfl, rfl, rfl⟩
  | @setTid t r s a args k ch hl ht hr hy hs =>
    refine ⟨_, .single (MtStep.setTid (P := P) (base := base) (r := r.map u.f) (s := u.f s)
      (live_of hD0 hl) (th_of hD0 ht) (by simp [TRec.map, hr, TSt.map]) (h.synced hR hy)
      (step_of hD0 hs)), ?_⟩
    exact ⟨by rw [mapTh_setTh]; rfl, hR, rfl, rfl, rfl, rfl⟩
  | @futexBlock t r s a op v args k ch hl ht hr hy hs hop hal hw =>
    refine ⟨_, .single (MtStep.futexBlock (P := P) (base := base) (r := r.map u.f) (s := u.f s)
      (live_of hD0 hl) (th_of hD0 ht) (by simp [TRec.map, hr, TSt.map]) (h.synced hR hy)
      (step_of hD0 hs) hop hal (by rw [hmem]; exact hw)), ?_⟩
    exact ⟨by rw [mapTh_setTh]; rfl, hR, rfl, rfl, rfl, rfl⟩
  | @futexAgain t r s a op v args k ch w hl ht hr hy hs hop hal hw hne =>
    refine ⟨_, .single (MtStep.futexAgain (P := P) (base := base) (r := r.map u.f) (s := u.f s)
      (live_of hD0 hl) (th_of hD0 ht) (by simp [TRec.map, hr, TSt.map]) (h.synced hR hy)
      (step_of hD0 hs) hop hal (by rw [hmem]; exact hw) hne), ?_⟩
    exact ⟨by rw [mapTh_setTh]; rfl, hR, rfl, rfl, rfl, rfl⟩
  | @futexWake t r s a op n' args k ch ws hl ht hr hy hs hop hal hws =>
    refine ⟨_, .single (MtStep.futexWake (P := P) (base := base) (r := r.map u.f) (s := u.f s)
      (live_of hD0 hl) (th_of hD0 ht) (by simp [TRec.map, hr, TSt.map]) (h.synced hR hy)
      (step_of hD0 hs) hop hal (wakes_map u.f hws)), ?_⟩
    exact ⟨by rw [mapTh_setTh, mapTh_wakeAll]; rfl, hR, rfl, rfl, rfl, rfl⟩
  | @spurious t r a k hl ht hr =>
    refine ⟨_, .single (MtStep.spurious (U := V) (M := N) (P := P) (base := base)
      (r := r.map u.f) (a := a) (k := u.f ∘ k) (live_of hD0 hl) (th_of hD0 ht)
      (by simp [TRec.map, hr, TSt.map])), ?_⟩
    exact ⟨by rw [mapTh_setTh]; rfl, hR, rfl, rfl, rfl, rfl⟩
  | @clone t r s fl sp ptid ctid tls args k ch t' m' hl ht hr hy hs hf hfresh h0 hmax hpt =>
    refine ⟨_, .single (MtStep.clone (P := P) (base := base) (r := r.map u.f) (s := u.f s)
      (live_of hD0 hl) (th_of hD0 ht) (by simp [TRec.map, hr, TSt.map]) (h.synced hR hy)
      (step_of hD0 hs) hf (by simp [mapTh, hfresh]) h0 hmax (by rw [hmem]; exact hpt)), ?_⟩
    exact ⟨by rw [mapTh_setTh, mapTh_setTh]; rfl, h.put hR _, rfl, rfl, rfl, rfl⟩
  | @exitClear t r s code args k ch a ws m' hl ht hr hy hs hct hmap hlive hws =>
    have e : mapTh u.f (setTh C.th t { r with st := .exited }) =
        setTh (mapTh u.f C.th) t { r.map u.f with st := .exited } := by
      rw [mapTh_setTh]; rfl
    refine ⟨_, .single (MtStep.exitClear (P := P) (base := base) (r := r.map u.f) (s := u.f s)
      (live_of hD0 hl) (th_of hD0 ht) (by simp [TRec.map, hr, TSt.map]) (h.synced hR hy)
      (step_of hD0 hs) hct (by rw [hmem]; exact hmap)
      (by rw [← e, exLive_map]; exact hlive) (by rw [← e]; exact wakes_map u.f hws)), ?_⟩
    exact ⟨by rw [mapTh_wakeAll, e], h.put hR _, rfl, rfl, rfl, rfl⟩
  | @exitPlain t r s code args k ch hl ht hr hy hs hnc =>
    have e : mapTh u.f (setTh C.th t { r with st := .exited }) =
        setTh (mapTh u.f C.th) t { r.map u.f with st := .exited } := by
      rw [mapTh_setTh]; rfl
    refine ⟨_, .single (MtStep.exitPlain (P := P) (base := base) (r := r.map u.f) (s := u.f s)
      (live_of hD0 hl) (th_of hD0 ht) (by simp [TRec.map, hr, TSt.map]) (h.synced hR hy)
      (step_of hD0 hs) (fun a hc hw => by
        rw [← e, exLive_map]; exact hnc a hc (by rw [← hmem]; exact hw))), ?_⟩
    exact ⟨e.symm, hR, rfl, rfl, rfl, by simp only; rw [← e, lastExit_map]⟩
  | @exitGroup t r s code args k ch hl ht hr hy hs =>
    refine ⟨_, .single (MtStep.exitGroup (P := P) (base := base) (r := r.map u.f) (s := u.f s)
      (live_of hD0 hl) (th_of hD0 ht) (by simp [TRec.map, hr, TSt.map]) (h.synced hR hy)
      (step_of hD0 hs)), ?_⟩
    exact ⟨rfl, hR, rfl, rfl, rfl, rfl⟩
  | @base t r s nr args k ch ret m' g' hl ht hr hy hs hn hb =>
    refine ⟨_, .single (MtStep.base (P := P) (base := base) (r := r.map u.f) (s := u.f s)
      (live_of hD0 hl) (th_of hD0 ht) (by simp [TRec.map, hr, TSt.map]) (h.synced hR hy)
      (step_of hD0 hs) hn (by rw [hmem]; exact hb)), ?_⟩
    exact ⟨by rw [mapTh_setTh]; rfl, h.put hR _, rfl, rfl, rfl, rfl⟩
  | @flush ms' hf =>
    obtain ⟨n', hp, hR'⟩ := h.silent hR hf
    exact ⟨_, flushes (D := ⟨mapTh u.f C.th, n, C.ps, C.g, C.mt, C.status⟩) hp,
      rfl, hR', rfl, rfl, rfl, rfl⟩

theorem reach_sim (hok : U.PlainOk Ok) {C C' : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S}
    (hD : CfgRel u h C D) (hr : MtReach U M P base C C') :
    ∃ D', MtReach V N P base D D' ∧ CfgRel u h C' D' := by
  induction hr with
  | refl => exact ⟨D, .refl, hD⟩
  | tail _ hs ih =>
    obtain ⟨D₁, p₁, r₁⟩ := ih
    obtain ⟨D₂, p₂, r₂⟩ := step_sim hok r₁ hs
    exact ⟨D₂, p₁.trans p₂, r₂⟩

theorem fault_sim {C : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S} (hD : CfgRel u h C D)
    (hf : MtFault U M P C) : MtFault V N P D := by
  obtain ⟨hl, t, r, s, ht, hr, hk⟩ := hf
  refine ⟨live_of hD hl, t, r.map u.f, u.f s, th_of hD ht, by simp [TRec.map, hr, TSt.map], ?_⟩
  rcases hk with hk | ⟨p, args, k, hk, hpre⟩
  · exact .inl (step_of hD hk)
  · exact .inr ⟨p, args, u.f ∘ k, step_of hD hk, by rw [sh_eq hD]; exact hpre⟩

theorem obs_eq {C : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S} (hD : CfgRel u h C D) :
    D.obs N = C.obs M := by
  simp [MtCfg.obs, sh_eq hD, hD.2.2.2.2.2]

end

/-! ## Composition of memory-system arrows -/

theorem comp_user {Ok₁ Ok₂ : PlainCond} {M N O : MemSys} (h₁ : MemSys.Hom Ok₁ M N)
    (h₂ : MemSys.Hom Ok₂ N O) {s o t es m s'} (hr : Relation.Comp h₁.R h₂.R s o)
    (hok : Ok₁ t es (M.view s t) m ∧ Ok₂ t es (M.view s t) m) (hu : M.user t es s m s') :
    ∃ o₁ o', O.user t es o m o₁ ∧ Relation.ReflTransGen O.silent o₁ o' ∧
      Relation.Comp h₁.R h₂.R s' o' := by
  obtain ⟨n, r₁, r₂⟩ := hr
  obtain ⟨n₁, n', hu', hp, r₁'⟩ := h₁.user r₁ hok.1 hu
  obtain ⟨o₁, o₂, hu'', hp', r₂'⟩ := h₂.user r₂ (by rw [h₁.view r₁]; exact hok.2) hu'
  obtain ⟨o', hp'', r₂''⟩ := silents h₂ r₂' hp
  exact ⟨o₁, o', hu'', hp'.trans hp'', n', r₁', r₂''⟩

theorem comp_silent {Ok₁ Ok₂ : PlainCond} {M N O : MemSys} (h₁ : MemSys.Hom Ok₁ M N)
    (h₂ : MemSys.Hom Ok₂ N O) {s o s'} (hr : Relation.Comp h₁.R h₂.R s o) (hs : M.silent s s') :
    ∃ o', Relation.ReflTransGen O.silent o o' ∧ Relation.Comp h₁.R h₂.R s' o' := by
  obtain ⟨n, r₁, r₂⟩ := hr
  obtain ⟨n', hp, r₁'⟩ := h₁.silent r₁ hs
  obtain ⟨o', hp', r₂'⟩ := silents h₂ r₂ hp
  exact ⟨o', hp', n', r₁', r₂'⟩

/-! ## Reflection -/

theorem safe_reflect {α β : Type} {SA : α → α → Prop} {FA : α → Prop} {SB : β → β → Prop}
    {FB : β → Prop} {Rel : α → β → Prop} (hr : Reflects SA FA SB FB Rel) {a0 : α} {b0 : β}
    (h0 : Rel a0 b0) (hsafe : ∀ a, Relation.ReflTransGen SA a0 a → ¬ FA a)
    {b : β} (hb : Relation.ReflTransGen SB b0 b) : ¬ FB b := by
  suffices ∃ a, Relation.ReflTransGen SA a0 a ∧ Rel a b from
    let ⟨a, ha, hR⟩ := this; fun hf => hsafe a ha (hr.fault hR hf)
  induction hb with
  | refl => exact ⟨a0, .refl, h0⟩
  | tail _ hs ih =>
    obtain ⟨a, ha, hR⟩ := ih
    obtain ⟨a', ha', hR'⟩ := hr.step hR hs
    exact ⟨a', ha.trans ha', hR'⟩

/-! ## SC into TSO -/

/-- Flushing a single nonempty buffer, entry by entry, installs its writes in order. -/
theorem drain (t : Nat) (L : List BufEntry) (m : Memory) :
    Relation.ReflTransGen tso.silent (⟨m, upd (fun _ => []) t L⟩ : TsoS)
      ⟨overlay m L, fun _ => []⟩ := by
  induction L generalizing m with
  | nil =>
    have : upd (fun _ => ([] : List BufEntry)) t [] = fun _ => [] := by
      funext x; simp [upd]
    simp only [this, overlay, List.foldl_nil]
    exact .refl
  | cons e rest ih =>
    refine Relation.ReflTransGen.head (b := ⟨{ m with bytes := Memory.install m.bytes e.1 e.2 },
      upd (fun _ => []) t rest⟩) ⟨t, e, rest, by simp [upd], ?_⟩ (ih _)
    congr 1
    funext x; by_cases hx : x = t <;> simp [upd, hx]

theorem scTso_user {m0 : Memory} {s : TsoS} {t es} {m s' : Memory} (hr : ScTsoR m0 s)
    (hok : ScOk t es m0 m) (hu : s' = m) :
    ∃ n₁ n', tso.user t es s m n₁ ∧ Relation.ReflTransGen tso.silent n₁ n' ∧ ScTsoR s' n' := by
  obtain ⟨hm, hb⟩ := hr
  obtain ⟨hreg, hov⟩ := hok
  subst hu
  have hbuf : s.buf = fun _ => [] := funext hb
  rcases es with _ | es
  · exact ⟨_, _, ⟨by rw [hm]; exact hreg, hb t, rfl⟩, .refl, rfl, hb⟩
  · by_cases hbar : barrier es = true
    · refine ⟨{ s with mem := s' }, _, ⟨by rw [hm]; exact hreg, ?_⟩, .refl, rfl, hb⟩
      show (if barrier es then _ else _)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hbar)]; exact ⟨hb t, rfl⟩
    · have hbar' : barrier es = false := by simpa using hbar
      refine ⟨⟨s.mem, upd (fun _ => []) t (writesOf es s')⟩, ⟨s', fun _ => []⟩,
        ⟨by rw [hm]; exact hreg, ?_⟩, ?_, rfl, fun _ => rfl⟩
      · show (if barrier es then _ else _)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hbar)]
        cases s
        simp only at hbuf
        subst hbuf
        simp
      · have hov' : overlay s.mem (writesOf es s') = s' := by rw [hm]; exact hov es rfl hbar'
        have := drain t (writesOf es s') s.mem
        rwa [hov'] at this

end Silmaril.Proofs.Process.Mt.Refine
