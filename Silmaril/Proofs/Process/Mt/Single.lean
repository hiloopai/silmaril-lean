module

public import Silmaril.Process.Mt.Single.Defs
public import Silmaril.Process.Mt.Refine.Thms
public import Silmaril.Process.Mt.Thms
public import Silmaril.Process.Mt.Prim.Defs

/-!
# Proofs: from multithreaded process models to single-threaded processes

The header is `Silmaril/Process/Mt/Single/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.Single

open Silmaril.X86 (Word)
open Silmaril.Process (Memory)
open Silmaril.Process.Mt

/-! ## Simulations -/

theorem reach {A B : FaultSys} (f : FaultSys.Hom A B) {a a' : A.S} {b : B.S} (hr : f.R a b)
    (h : Relation.ReflTransGen A.step a a') :
    ∃ b', Relation.ReflTransGen B.step b b' ∧ f.R a' b' := by
  induction h with
  | refl => exact ⟨b, .refl, hr⟩
  | tail _ hs ih =>
    obtain ⟨b1, h1, r1⟩ := ih
    obtain ⟨b2, h2, r2⟩ := f.sim r1 hs
    exact ⟨b2, h1.trans h2, r2⟩

theorem sysHom_ext {A B : FaultSys} {f g : FaultSys.Hom A B} (h : f.R = g.R) : f = g := by
  cases f; cases g; cases h; rfl

theorem isaHom_ext {γ : Type} {U V : UIsa γ} {u v : UIsa.Hom U V} (h : u.f = v.f) : u = v := by
  cases u; cases v; cases h; rfl

theorem memHom_ext {Ok : PlainCond} {M N : MemSys} {a b : MemSys.Hom Ok M N} (h : a.R = b.R) :
    a = b := by
  cases a; cases b; cases h; rfl

theorem modelHom_ext {γ : Type} {A B : MtModel γ} {f g : MtModel.Hom A B} (hu : f.u = g.u)
    (hh : f.h.R = g.h.R) : f = g := by
  obtain ⟨u, h⟩ := f; obtain ⟨u', h'⟩ := g
  cases hu; cases memHom_ext hh; rfl

/-- Subtype runs: a run that ends in a set closed backwards stays in it. -/
theorem reach_back {α : Type} {S : α → α → Prop} {I : α → Prop} (hI : ∀ a b, S a b → I b → I a)
    {a b : α} (h : Relation.ReflTransGen S a b) (hb : I b) : I a := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hb
  | head hs _ ih => exact hI _ _ hs ih

theorem reach_sub {α : Type} {S : α → α → Prop} {I : α → Prop} (hI : ∀ a b, S a b → I b → I a)
    {a b : α} (hb : I b) (h : Relation.ReflTransGen S a b) :
    ∀ ha : I a, Relation.ReflTransGen (fun x y : Subtype I => S x.1 y.1) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => .refl
  | head hs hr ih => exact fun _ => .head (b := ⟨_, reach_back hI hr hb⟩) hs (ih _)

/-! ## Renaming -/

section
variable {σ τ υ : Type}

theorem trec_map_comp (f : σ → τ) (g : τ → υ) (r : TRec σ) : (r.map f).map g = r.map (g ∘ f) := by
  rcases r with ⟨st, c⟩; cases st <;> rfl

theorem mapTh_comp (f : σ → τ) (g : τ → υ) (th : Nat → Option (TRec σ)) :
    mapTh g (mapTh f th) = mapTh (g ∘ f) th := by
  funext t; cases h : th t <;> simp [mapTh, h, trec_map_comp]

theorem mapTh_id' (th : Nat → Option (TRec σ)) : mapTh (fun s => s) th = th := by
  funext t; cases h : th t with
  | none => simp [mapTh, h]
  | some r => rcases r with ⟨st, c⟩; cases st <;> simp [mapTh, h, TRec.map, TSt.map, Function.comp_def]

theorem mapTh_none {f : σ → τ} {th : Nat → Option (TRec σ)} {t : Nat} :
    mapTh f th t = none ↔ th t = none := by simp [mapTh]

end

/-! ## The single-threaded functor -/

section
variable {γ : Type} {U V : UIsa γ} {P : PrimTable γ} {base : Base γ} {tid : Nat}

theorem solo_map_step (u : UIsa.Hom U V) {x x' : SoloCfg U.St γ}
    (h : SoloStep U P base tid x x') : SoloStep V P base tid (x.map u.f) (x'.map u.f) := by
  have hl : ∀ {y : SoloCfg U.St γ}, y.Live U → (y.map u.f).Live V :=
    fun hl => ⟨hl.1, (u.ended _).trans hl.2⟩
  cases h with
  | user hl0 hs => exact .user (hl hl0) (u.step hs)
  | lib hl0 hs => exact .lib (hl hl0) (u.step hs)
  | prim hl0 hs hp hpre hpost => exact .prim (hl hl0) (u.step hs) hp hpre hpost
  | gettid hl0 hs => exact .gettid (hl hl0) (u.step hs)
  | setTid hl0 hs => exact .setTid (hl hl0) (u.step hs)
  | exit hl0 hs => exact .exit (hl hl0) (u.step hs)
  | exitGroup hl0 hs => exact .exitGroup (hl hl0) (u.step hs)
  | base hl0 hs hn hb => exact .base (hl hl0) (u.step hs) hn hb

theorem solo_map_fault (u : UIsa.Hom U V) {x : SoloCfg U.St γ} (h : SoloFault U P tid x) :
    SoloFault V P tid (x.map u.f) := by
  obtain ⟨hl, h⟩ := h
  refine ⟨⟨hl.1, (u.ended _).trans hl.2⟩, ?_⟩
  rcases h with h | ⟨p, args, k, h1, h2⟩
  · exact .inl (u.step h)
  · exact .inr ⟨p, args, u.f ∘ k, u.step h1, h2⟩

theorem soloCfg_map_id (x : SoloCfg U.St γ) : x.map (fun s => s) = x := rfl

theorem graph_id : (fun (x y : SoloCfg U.St γ) => y = x.map (fun s => s)) = Eq := by
  funext x y; exact propext ⟨fun h => h ▸ rfl, fun h => h ▸ rfl⟩

theorem graph_comp {W : UIsa γ} (f : U.St → V.St) (g : V.St → W.St) :
    (fun (x : SoloCfg U.St γ) z => z = x.map (g ∘ f)) =
      Relation.Comp (fun x y => y = x.map f) (fun y z => z = y.map g) := by
  funext x z
  exact propext ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, h1, h2⟩ => h2.trans (h1 ▸ rfl)⟩

end

/-! ## The process functors -/

section
variable {γ : Type} {U V W : UIsa γ} {M N O : MemSys} {P : PrimTable γ} {base : Base γ}

theorem cfgRel_id {Ok : PlainCond} {C D : MtCfg U.St γ M.S} :
    CfgRel (UIsa.Hom.id U) (MemSys.Hom.id Ok M) C D ↔ C = D := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨th, ms, ps, g, mt, st⟩ := C
    obtain ⟨th', ms', ps', g', mt', st'⟩ := D
    change ms = ms' at h2
    simp only at h1 h3 h4 h5 h6
    subst h2 h3 h4 h5 h6
    rw [h1]; exact congrArg (fun th => MtCfg.mk th _ _ _ _ _) (mapTh_id' th).symm
  · rintro rfl
    exact ⟨(mapTh_id' _).symm, rfl, rfl, rfl, rfl, rfl⟩

theorem cfgRel_comp {Ok₁ Ok₂ : PlainCond} {u : UIsa.Hom U V} {v : UIsa.Hom V W}
    {h₁ : MemSys.Hom Ok₁ M N} {h₂ : MemSys.Hom Ok₂ N O} {C : MtCfg U.St γ M.S}
    {E : MtCfg W.St γ O.S} :
    (E.th = mapTh (u.comp v).f C.th ∧ Relation.Comp h₁.R h₂.R C.ms E.ms ∧ E.ps = C.ps ∧
      E.g = C.g ∧ E.mt = C.mt ∧ E.status = C.status) ↔
    Relation.Comp (CfgRel u h₁) (CfgRel v h₂) C E := by
  constructor
  · rintro ⟨h1, ⟨n, r1, r2⟩, h3, h4, h5, h6⟩
    refine ⟨⟨mapTh u.f C.th, n, C.ps, C.g, C.mt, C.status⟩, ⟨rfl, r1, rfl, rfl, rfl, rfl⟩,
      ⟨?_, r2, h3, h4, h5, h6⟩⟩
    rw [h1, mapTh_comp]; rfl
  · rintro ⟨D, ⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4, b5, b6⟩⟩
    refine ⟨?_, ⟨D.ms, a2, b2⟩, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩
    rw [b1, a1, mapTh_comp]; rfl

theorem commits_ok : U.PlainOk (UIsa.Commits U) := fun _ s _ g s' _ _ h => ⟨s, g, s', h⟩

theorem commits_map (u : UIsa.Hom U V) {t es m m'} (h : UIsa.Commits U t es m m') :
    UIsa.Commits V t es m m' :=
  let ⟨s, g, s', hs⟩ := h; ⟨u.f s, g, u.f s', u.step hs⟩

/-- Thread tables only grow. -/
theorem th_back {C C' : MtCfg U.St γ M.S} (h : MtStep U M P base C C') {t : Nat}
    (ht : C'.th t = none) : C.th t = none := by
  have hs : ∀ {th : Nat → Option (TRec U.St)} {t0 r}, setTh th t0 r t = none → th t = none := by
    intro th t0 r h; unfold setTh upd at h; split_ifs at h; exact h
  have hw : ∀ {th : Nat → Option (TRec U.St)} {ws}, wakeAll th ws t = none → th t = none := by
    intro th ws h; unfold wakeAll at h; split_ifs at h
    · cases e : th t with
      | none => rfl
      | some _ => rw [e] at h; cases h
    · exact h
  cases h
  all_goals first
    | exact hs ht | exact hw (hs ht) | exact hs (hs ht) | exact hs (hw ht) | exact ht

theorem oneThread_cfgRel {Ok : PlainCond} {u : UIsa.Hom U V} {h : MemSys.Hom Ok M N}
    {C : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S} {tid : Nat} (hD : CfgRel u h C D)
    (h1 : OneThread tid C) : OneThread tid D := fun t ht => by
  rw [hD.1]; exact mapTh_none.2 (h1 t ht)

/-- A run of the process that ends with one thread is a run of the singleton restriction. -/
theorem single_reach {tid : Nat} {D D' : MtCfg U.St γ M.S} (h : MtReach U M P base D D')
    (h1 : OneThread tid D') (h0 : OneThread tid D) :
    Relation.ReflTransGen (MtModel.singleSys P base tid ⟨U, M⟩).step ⟨D, h0⟩ ⟨D', h1⟩ :=
  reach_sub (I := OneThread tid) (fun _ _ hs h1 t ht => th_back hs (h1 t ht)) h1 h h0

end

/-! ## The SC instance -/

section
variable {γ : Type} {U : UIsa γ} {P : PrimTable γ} {base : Base γ} {tid : Nat}

theorem soloRel_obs {x : SoloCfg U.St γ} {C : MtCfg U.St γ sc.S} (hR : SoloRel tid x C) :
    C.obs sc = (x.status, x.sh) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hR
  simp [MtCfg.obs, MtCfg.sh, SoloCfg.sh, sc, h1, h2, h3, h4, h5]

end

/-! ## The TSO instance -/

section
variable {γ : Type} {U : UIsa γ} {P : PrimTable γ} {base : Base γ} {tid : Nat}

theorem overlay_regions (m : Memory) (b : List BufEntry) : (overlay m b).regions = m.regions := by
  induction b generalizing m with
  | nil => rfl
  | cons e rest ih => exact ih _

theorem overlay_append (m : Memory) (b c : List BufEntry) :
    overlay m (b ++ c) = overlay (overlay m b) c := by
  simp [overlay, List.foldl_append]

/-- The TSO process drains `tid`'s buffer to the configuration with `tid`'s view as memory. -/
theorem flush_all {C : MtCfg U.St γ sc.S} {D : MtCfg U.St γ tso.S} (hT : TsoOne tid C D) :
    MtReach U tso P base D { C with ms := ⟨C.ms, fun _ => []⟩ } := by
  obtain ⟨rfl, hb⟩ := hT
  obtain ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩ := D
  have hbuf : buf = upd (fun _ => []) tid (buf tid) := by
    funext t; by_cases ht : t = tid
    · subst ht; simp [upd]
    · simpa [upd, ht] using hb t ht
  have hp := tso_drain tid (buf tid) mem
  rw [← hbuf] at hp
  exact reach_of_silent (V := U) (N := tso) (P := P) (base := base)
    (D := ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩) hp

theorem tsoOne_of_cfgRel {C : MtCfg U.St γ sc.S} {D : MtCfg U.St γ tso.S}
    (hR : CfgRel (UIsa.Hom.id U) scTso C D) : TsoOne tid C D := by
  obtain ⟨h1, ⟨hm, hb⟩, h3, h4, h5, h6⟩ := hR
  refine ⟨?_, fun t _ => hb t⟩
  obtain ⟨th, ms, ps, g, mt, st⟩ := C
  obtain ⟨th', ⟨mem, buf⟩, ps', g', mt', st'⟩ := D
  simp only at h1 h3 h4 h5 h6 hm hb
  subst h3 h4 h5 h6 hm
  have h1' : th' = th := h1.trans (mapTh_id' th)
  subst h1'
  simp [MtCfg.flat, hb, overlay]

/-- **Forward**: an SC step of the flattened configuration is matched by a TSO run (drain
`tid`'s buffer, then `scTso`'s simulation). -/
theorem tso_fwd (hok : U.PlainOk ScOk) {C C' : MtCfg U.St γ sc.S} {D : MtCfg U.St γ tso.S}
    (hT : TsoOne tid C D) (hs : MtStep U sc P base C C') :
    ∃ D', MtReach U tso P base D D' ∧ TsoOne tid C' D' := by
  obtain ⟨D', h2, hR⟩ := step_sim (u := UIsa.Hom.id U) (h := scTso) hok (cfgRel_scTso C) hs
  exact ⟨D', (flush_all hT).trans h2, tsoOne_of_cfgRel hR⟩

theorem one_tid {σ S : Type} {D : MtCfg σ γ S} (h1 : OneThread tid D) {t : Nat} {r : TRec σ}
    (ht : D.th t = some r) : t = tid := by
  by_contra h; rw [h1 t h] at ht; cases ht

/-- **Faults agree** between a one-thread TSO configuration and its flattening, when the
primitives' preconditions read only the mapping list. -/
theorem tso_fault_iff (hP : PreRegions P) {D : MtCfg U.St γ tso.S} (h1 : OneThread tid D) :
    MtFault U tso P D ↔ MtFault U sc P (D.flat tid) := by
  have hpre : ∀ p sp, P p = some sp → ∀ args,
      (sp.pre tid args (D.sh tso) ↔ sp.pre tid args ((D.flat tid).sh sc)) := fun p sp hp args =>
    hP p sp hp tid args _ _ (overlay_regions _ _) rfl rfl rfl
  constructor
  · rintro ⟨hl, t, r, s, ht, hr, h⟩
    obtain rfl := one_tid h1 ht
    refine ⟨hl, t, r, s, ht, hr, ?_⟩
    rcases h with h | ⟨p, args, k, h1', h2⟩
    · exact .inl h
    · exact .inr ⟨p, args, k, h1', fun sp hp hq => h2 sp hp ((hpre p sp hp args).2 hq)⟩
  · rintro ⟨hl, t, r, s, ht, hr, h⟩
    obtain rfl := one_tid h1 ht
    refine ⟨hl, t, r, s, ht, hr, ?_⟩
    rcases h with h | ⟨p, args, k, h1', h2⟩
    · exact .inl h
    · exact .inr ⟨p, args, k, h1', fun sp hp hq => h2 sp hp ((hpre p sp hp args).1 hq)⟩

/-- **Backward**: a TSO step from a one-thread configuration whose other buffers are empty is
matched by no SC step (a flush, which keeps `tid`'s view) or by one SC step of the flattened
configuration. Plain steps of a non-barrier access list go to `tid`'s buffer; `ScOk` says that
this leaves `tid`'s view at the memory the step produced. -/
theorem tso_back (hok : U.PlainOk ScOk) {D D' : MtCfg U.St γ tso.S} (h1 : OneThread tid D)
    (hb : ∀ t, t ≠ tid → D.ms.buf t = []) (hs : MtStep U tso P base D D') :
    (D'.flat tid = D.flat tid ∨ MtStep U sc P base (D.flat tid) (D'.flat tid)) ∧
      ∀ t, t ≠ tid → D'.ms.buf t = [] := by
  obtain ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩ := D
  have hfl : ∀ m, buf tid = [] → overlay m (buf tid) = m := fun m h => by rw [h]; rfl
  cases hs with
  | @user t r s s' es m ms' hl ht hr hs hm =>
    obtain rfl := one_tid h1 ht
    obtain ⟨hreg, hm⟩ := hm
    have hsc := MtStep.user (U := U) (M := sc) (P := P) (base := base)
      (C := MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩) (ms' := m) hl ht hr hs rfl
    rcases es with _ | es
    · obtain ⟨hbt, rfl⟩ := hm
      refine ⟨.inr ?_, hb⟩
      convert hsc using 1
      simp [MtCfg.flat, hfl m hbt]
    · by_cases hbar : barrier es = true
      · simp only [hbar, ite_true] at hm
        obtain ⟨hbt, rfl⟩ := hm
        refine ⟨.inr ?_, hb⟩
        convert hsc using 1
        simp [MtCfg.flat, hfl m hbt]
      · have hbar' : barrier es = false := by simpa using hbar
        simp only [hbar', Bool.false_eq_true, ite_false] at hm
        subst hm
        refine ⟨.inr ?_, fun u hu => by simpa [upd, hu] using hb u hu⟩
        convert hsc using 1
        have hov := (hok _ _ _ _ _ _ _ hs).2 es rfl hbar'
        simp only [tso] at hov
        simp only [MtCfg.flat, upd, ↓reduceIte, overlay_append, hov]
  | @flush ms' hf =>
    obtain ⟨u, e, rest, hbu, rfl⟩ := hf
    have hu : u = tid := by
      by_contra hne; rw [hb u hne] at hbu; cases hbu
    subst hu
    change buf u = e :: rest at hbu
    refine ⟨.inl ?_, fun v hv => by simpa [upd, hv] using hb v hv⟩
    show MtCfg.flat u ⟨th, ⟨_, upd buf u rest⟩, ps, g, mt, st⟩ = MtCfg.flat u ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩
    simp only [MtCfg.flat, upd, ↓reduceIte, hbu]
    rfl
  | spurious hl ht hr =>
    obtain rfl := one_tid h1 ht
    exact ⟨.inr (.spurious (C := MtCfg.flat _ ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩) hl ht hr), hb⟩
  | @lib t r s s' m g' hl ht hr hy hs =>
    obtain rfl := one_tid h1 ht
    refine ⟨.inr ?_, hb⟩
    convert MtStep.lib (U := U) (M := sc) (P := P) (base := base)
      (C := MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩) hl ht hr trivial hs using 1
    simp [MtCfg.flat, hfl _ hy, sc, tso]
  | @prim t r s p args k sp ret sh2 hl ht hr hy hs hp hpre hpost =>
    obtain rfl := one_tid h1 ht
    have hsh : (MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩).sh sc =
        MtCfg.sh tso ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩ := by
      simp [MtCfg.sh, MtCfg.flat, hfl _ hy, tso, sc]
    refine ⟨.inr ?_, hb⟩
    convert MtStep.prim (U := U) (M := sc) (P := P) (base := base)
      (C := MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩) hl ht hr trivial hs hp (hsh ▸ hpre) (hsh ▸ hpost) using 1
    simp [MtCfg.flat, hfl _ hy, sc, tso]
  | @gettid t r s args k ch hl ht hr hy hs =>
    obtain rfl := one_tid h1 ht
    refine ⟨.inr ?_, hb⟩
    convert MtStep.gettid (U := U) (M := sc) (P := P) (base := base)
      (C := MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩) hl ht hr trivial hs using 1
    simp [MtCfg.flat, hfl _ hy, sc]
  | @setTid t r s a args k ch hl ht hr hy hs =>
    obtain rfl := one_tid h1 ht
    refine ⟨.inr ?_, hb⟩
    convert MtStep.setTid (U := U) (M := sc) (P := P) (base := base)
      (C := MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩) hl ht hr trivial hs using 1
    simp [MtCfg.flat, hfl _ hy, sc]
  | @futexBlock t r s a op v args k ch hl ht hr hy hs hop hal hw =>
    obtain rfl := one_tid h1 ht
    have hmem : sc.mem (MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩).ms = tso.mem (⟨mem, buf⟩ : TsoS) :=
      hfl mem hy
    refine ⟨.inr ?_, hb⟩
    convert MtStep.futexBlock (U := U) (M := sc) (P := P) (base := base)
      (C := MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩) hl ht hr trivial hs hop hal (hmem ▸ hw) using 1
    simp [MtCfg.flat, hfl _ hy, sc]
  | @futexAgain t r s a op v args k ch w hl ht hr hy hs hop hal hw hne =>
    obtain rfl := one_tid h1 ht
    have hmem : sc.mem (MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩).ms = tso.mem (⟨mem, buf⟩ : TsoS) :=
      hfl mem hy
    refine ⟨.inr ?_, hb⟩
    convert MtStep.futexAgain (U := U) (M := sc) (P := P) (base := base)
      (C := MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩) hl ht hr trivial hs hop hal (hmem ▸ hw) hne using 1
    simp [MtCfg.flat, hfl _ hy, sc]
  | @futexWake t r s a op n' args k ch ws hl ht hr hy hs hop hal hws =>
    obtain rfl := one_tid h1 ht
    refine ⟨.inr ?_, hb⟩
    convert MtStep.futexWake (U := U) (M := sc) (P := P) (base := base)
      (C := MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩) hl ht hr trivial hs hop hal hws using 1
    simp [MtCfg.flat, hfl _ hy, sc]
  | @clone t r s fl sp ptid ctid tls args k ch t' m' hl ht hr hy hs hf hfresh h0 hmax hpt =>
    obtain rfl := one_tid h1 ht
    have hmem : sc.mem (MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩).ms = tso.mem (⟨mem, buf⟩ : TsoS) :=
      hfl mem hy
    refine ⟨.inr ?_, hb⟩
    convert MtStep.clone (U := U) (M := sc) (P := P) (base := base)
      (C := MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩) hl ht hr trivial hs hf hfresh h0 hmax (hmem ▸ hpt) using 1
    simp [MtCfg.flat, hfl _ hy, sc, tso]
  | @exitClear t r s code args k ch a ws m' hl ht hr hy hs hct hmap hlive hws =>
    obtain rfl := one_tid h1 ht
    have hmem : sc.mem (MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩).ms = tso.mem (⟨mem, buf⟩ : TsoS) :=
      hfl mem hy
    refine ⟨.inr ?_, hb⟩
    convert MtStep.exitClear (U := U) (M := sc) (P := P) (base := base)
      (C := MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩) hl ht hr trivial hs hct (hmem ▸ hmap) hlive hws using 1
    simp [MtCfg.flat, hfl _ hy, sc, tso]
  | @exitPlain t r s code args k ch hl ht hr hy hs hnc =>
    obtain rfl := one_tid h1 ht
    have hmem : sc.mem (MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩).ms = tso.mem (⟨mem, buf⟩ : TsoS) :=
      hfl mem hy
    refine ⟨.inr ?_, hb⟩
    convert MtStep.exitPlain (U := U) (M := sc) (P := P) (base := base)
      (C := MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩) hl ht hr trivial hs (hmem ▸ hnc) using 1
    simp [MtCfg.flat, hfl _ hy, sc]
  | @exitGroup t r s code args k ch hl ht hr hy hs =>
    obtain rfl := one_tid h1 ht
    refine ⟨.inr ?_, hb⟩
    convert MtStep.exitGroup (U := U) (M := sc) (P := P) (base := base)
      (C := MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩) hl ht hr trivial hs using 1
    simp [MtCfg.flat, hfl _ hy, sc]
  | @base t r s nr args k ch ret m' g' hl ht hr hy hs hn hbs =>
    obtain rfl := one_tid h1 ht
    have hmem : sc.mem (MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩).ms = tso.mem (⟨mem, buf⟩ : TsoS) :=
      hfl mem hy
    refine ⟨.inr ?_, hb⟩
    convert MtStep.base (U := U) (M := sc) (P := P) (base := base)
      (C := MtCfg.flat t ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩) hl ht hr trivial hs hn (hmem ▸ hbs) using 1
    simp [MtCfg.flat, hfl _ hy, sc, tso]


/-! ## The TSO instance, packaged -/

theorem soloTso_one {x : SoloCfg U.St γ} {D : MtCfg U.St γ tso.S} (h : SoloTso tid x D) :
    OneThread tid D := by
  obtain ⟨C, hS, rfl, -⟩ := h
  exact hS.2.2.2.2.2.1

theorem soloTso_fwd (hok : U.PlainOk ScOk) {x x' : SoloCfg U.St γ} {D : MtCfg U.St γ tso.S}
    (h : SoloTso tid x D) (hs : SoloStep U P base tid x x') :
    ∃ D', MtReach U tso P base D D' ∧ SoloTso tid x' D' := by
  obtain ⟨C, hS, hT⟩ := h
  obtain ⟨C', hC, hS'⟩ := solo_step hS hs
  obtain ⟨D', hD, hT'⟩ := tso_fwd hok hT hC
  exact ⟨D', hD, C', hS', hT'⟩

theorem soloTso_bwd (hok : U.PlainOk ScOk) {x : SoloCfg U.St γ} {D D' : MtCfg U.St γ tso.S}
    (h : SoloTso tid x D) (hn : NoThreadSys U tid x) (hs : MtStep U tso P base D D') :
    ∃ x', Relation.ReflTransGen (SoloStep U P base tid) x x' ∧ SoloTso tid x' D' := by
  have h1 := soloTso_one h
  obtain ⟨C, hS, rfl, hb⟩ := h
  obtain ⟨h | h, hb'⟩ := tso_back hok h1 hb hs
  · exact ⟨x, .refl, _, h ▸ hS, rfl, hb'⟩
  · obtain ⟨x', hx, hS'⟩ := step_solo hS hn h
    exact ⟨x', .single hx, _, hS', rfl, hb'⟩

theorem soloTso_fault (hP : PreRegions P) {x : SoloCfg U.St γ} {D : MtCfg U.St γ tso.S}
    (h : SoloTso tid x D) : MtFault U tso P D ↔ SoloFault U P tid x := by
  have h1 := soloTso_one h
  obtain ⟨C, hS, rfl, -⟩ := h
  exact (tso_fault_iff hP h1).trans (fault_iff hS)

theorem soloTso_view {x : SoloCfg U.St γ} {D : MtCfg U.St γ tso.S} (h : SoloTso tid x D) :
    tso.view D.ms tid = x.mem ∧ D.g = x.g ∧ D.status = x.status := by
  obtain ⟨C, hS, rfl, -⟩ := h
  exact ⟨hS.1, hS.2.2.1, hS.2.2.2.2.1⟩

theorem soloTso_obs {x : SoloCfg U.St γ} {D : MtCfg U.St γ tso.S} (h : SoloTso tid x D)
    (hy : tso.synced D.ms tid) : D.obs tso = (x.status, x.sh) := by
  obtain ⟨C, hS, rfl, -⟩ := h
  obtain ⟨th, ⟨mem, buf⟩, ps, g, mt, st⟩ := D
  have hy' : buf tid = [] := hy
  have := soloRel_obs hS
  simp only [MtCfg.flat, hy'] at this
  exact this

end

/-! ## Consequences of the one-thread SC class -/

section
variable {γ : Type} {P : PrimTable γ} {base : Base γ} {tid : Nat} {A : MtModel γ}

theorem soloSc_fwd (S : SoloSc P base tid A) {x x' : SoloCfg A.U.St γ} {C : MtCfg A.U.St γ A.M.S}
    (hR : S.R x C) (h : Relation.ReflTransGen (SoloStep A.U P base tid) x x') :
    ∃ C', MtReach A.U A.M P base C C' ∧ S.R x' C' := by
  induction h with
  | refl => exact ⟨C, .refl, hR⟩
  | tail _ hs ih =>
    obtain ⟨C1, h1, r1⟩ := ih
    obtain ⟨C2, h2, r2⟩ := S.fwd r1 hs
    exact ⟨C2, h1.trans h2, r2⟩

theorem soloSc_bwd (S : SoloSc P base tid A) {x : SoloCfg A.U.St γ} {C C' : MtCfg A.U.St γ A.M.S}
    (hR : S.R x C)
    (hn : ∀ y, Relation.ReflTransGen (SoloStep A.U P base tid) x y → NoThreadSys A.U tid y)
    (h : MtReach A.U A.M P base C C') :
    ∃ y, Relation.ReflTransGen (SoloStep A.U P base tid) x y ∧ S.R y C' := by
  induction h with
  | refl => exact ⟨x, .refl, hR⟩
  | tail _ hs ih =>
    obtain ⟨y, h1, r1⟩ := ih
    obtain ⟨y', h2, r2⟩ := S.bwd r1 (hn y h1) hs
    exact ⟨y', h1.trans h2, r2⟩

end

/-! ## The standard primitives read memory through the mapping list only -/

theorem permitted_congr {m m' : Memory} (h : m'.regions = m.regions) (acc a n) :
    m'.Permitted acc a n ↔ m.Permitted acc a n := by
  simp [Memory.Permitted, Memory.checkSpan, Memory.permits, h]

theorem table_preRegions {γ : Type} : PreRegions (Prim.table (γ := γ)) := by
  intro p sp hp t args sh sh' hreg hps hg hmt
  simp only [Prim.table, Option.map_eq_some_iff] at hp
  obtain ⟨s, -, rfl⟩ := hp
  have hpc := permitted_congr hreg
  cases s <;> simp [Prim.Std.spec, Prim.fence, Prim.load, Prim.store, Prim.xchg, Prim.cas,
    Prim.fadd, Prim.rmw, Prim.RW, Prim.mutexLock, Prim.mutexTrylock, Prim.mutexUnlock,
    Prim.recLock, Prim.recUnlock, Prim.mpscPush, Prim.mpscTakeAll, hpc, hps]

end Silmaril.Proofs.Process.Mt.Single

namespace Silmaril.Proofs.Process.Mt.Single

open Silmaril.Process.Mt

/-! ## Arrow relations of the functors -/

section
variable {γ : Type} {A B C : MtModel γ} {tid : Nat}

theorem proc_id_R : (fun (X Z : MtCfg A.U.St γ A.M.S) =>
    CfgRel (UIsa.Hom.id A.U) (MemSys.Hom.id (UIsa.Commits A.U) A.M) X Z) = Eq := by
  funext X Z; exact propext cfgRel_id

theorem proc_comp_R (u₁ : UIsa.Hom A.U B.U) (h₁ : MemSys.Hom (UIsa.Commits A.U) A.M B.M)
    (u₂ : UIsa.Hom B.U C.U) (h₂ : MemSys.Hom (UIsa.Commits B.U) B.M C.M)
    (hle : ∀ t es m m', UIsa.Commits A.U t es m m' →
      UIsa.Commits A.U t es m m' ∧ UIsa.Commits B.U t es m m') :
    (fun X Z => CfgRel (u₁.comp u₂) ((h₁.comp h₂).mono hle) X Z) =
      Relation.Comp (CfgRel u₁ h₁) (CfgRel u₂ h₂) := by
  funext X Z; exact propext cfgRel_comp

theorem single_id_R : (fun (X Z : { C : MtCfg A.U.St γ A.M.S // OneThread tid C }) =>
    CfgRel (UIsa.Hom.id A.U) (MemSys.Hom.id (UIsa.Commits A.U) A.M) X.1 Z.1) = Eq := by
  funext X Z; exact propext (cfgRel_id.trans Subtype.ext_iff.symm)

theorem single_comp_R (u₁ : UIsa.Hom A.U B.U) (h₁ : MemSys.Hom (UIsa.Commits A.U) A.M B.M)
    (u₂ : UIsa.Hom B.U C.U) (h₂ : MemSys.Hom (UIsa.Commits B.U) B.M C.M)
    (hle : ∀ t es m m', UIsa.Commits A.U t es m m' →
      UIsa.Commits A.U t es m m' ∧ UIsa.Commits B.U t es m m') :
    (fun (X : { C : MtCfg A.U.St γ A.M.S // OneThread tid C })
        (Z : { E : MtCfg C.U.St γ C.M.S // OneThread tid E }) =>
      CfgRel (u₁.comp u₂) ((h₁.comp h₂).mono hle) X.1 Z.1) =
      Relation.Comp (fun (X : { C : MtCfg A.U.St γ A.M.S // OneThread tid C })
          (Y : { D : MtCfg B.U.St γ B.M.S // OneThread tid D }) => CfgRel u₁ h₁ X.1 Y.1)
        (fun Y Z => CfgRel u₂ h₂ Y.1 Z.1) := by
  funext X Z
  refine propext ⟨fun h => ?_, fun ⟨D, a, b⟩ => cfgRel_comp.2 ⟨D.1, a, b⟩⟩
  obtain ⟨D, a, b⟩ := cfgRel_comp.1 h
  exact ⟨⟨D, oneThread_cfgRel a X.2⟩, a, b⟩

end

end Silmaril.Proofs.Process.Mt.Single
