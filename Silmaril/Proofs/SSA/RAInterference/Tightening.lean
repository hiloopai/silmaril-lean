module

public import Silmaril.Proofs.SSA.RAInterference.Interpolate

/-! Close exact executions under local Tighten alone, and lift the closure through a prefix. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

open RARelease.Traces

structure Raises (d e : Msg n V) : Prop where
  loc : d.loc = e.loc
  val : d.val = e.val
  start : d.start = e.start
  time : d.time = e.time
  le : d.view ≤ e.view

inductive Tight : List (Transition n V) → List (Transition n V) → Prop
  | here {d e μ ρ xs : _} (r : Raises d e) (no : d ∉ μ) (nd : d ∉ ρ) (ne : e ∉ ρ)
      (fresh : Fresh [d, e] xs) :
      Tight ((μ, extend ρ d) :: adjoin [d] xs) ((μ, extend ρ e) :: adjoin [e] xs)
  | later {s xs ys : _} (r : Tight xs ys) : Tight (s :: xs) (s :: ys)

theorem Tight.prepend (r : Tight xs ys) (zs : List (Transition n V)) :
    Tight (zs ++ xs) (zs ++ ys) := by
  induction zs with
  | nil => exact r
  | cons _ _ ih => exact .later ih

theorem Tight.step (r : Tight xs ys) (pre : List (Transition n V)) :
    AbstractStep ⟨a, pre ++ xs, w⟩ ⟨a, pre ++ ys, w⟩ := by
  classical
  induction r generalizing pre with
  | @here d e μ ρ xs h no nd ne fresh =>
    let site : Site n V := ⟨a, pre, μ, ρ, xs, w⟩
    have eq (m : Msg n V) : site.fill [m] = ⟨a, pre ++ (μ, extend ρ m) :: adjoin [m] xs, w⟩ := by
      simp [Site.fill, site, extend, adjoin]
    rw [← eq d, ← eq e]
    exact .tighten site d e ⟨nd, fresh d (by simp)⟩ ⟨ne, fresh e (by simp)⟩ no
      h.loc h.val h.start h.time h.le
  | @later s _ _ _ ih => simpa using ih (pre ++ [s])

theorem Tight.opening {zs : List (Transition n V)} (r : Tight zs ((θ, ρ) :: xs)) (sub : μ ⊆ θ) :
    ∃ τ ys, zs = (θ, τ) :: ys ∧ Tight ((μ, τ) :: ys) ((μ, ρ) :: xs) := by
  cases r with
  | here h no nd ne fresh => exact ⟨_, _, rfl, .here h (fun g => no (sub g)) nd ne fresh⟩
  | later r => exact ⟨_, _, rfl, .later r⟩

inductive Core (p : Prog n V X) (a w : View n) (x : X) : List (Transition n V) → Prop
  | run {xs : _} (ok : (Trace.mk a xs w).Valid) (ev : Executes w x p a xs) : Core p a w x xs
  | step {xs ys : _} (h : Core p a w x xs) (up : Tight xs ys) (ok : (Trace.mk a ys w).Valid) :
      Core p a w x ys

theorem Core.lift {pre : List (Transition n V)} (h : Core q b w x ((θ, ρ) :: xs)) (sub : μ ⊆ θ)
    (ok : ∀ z ys, (Trace.mk b ((θ, z) :: ys) w).Valid → (Trace.mk a (pre ++ (μ, z) :: ys) w).Valid)
    (run : ∀ z ys, Executes w x q b ((θ, z) :: ys) → Executes w x p a (pre ++ (μ, z) :: ys)) :
    Core p a w x (pre ++ (μ, ρ) :: xs) := by
  generalize eq : (θ, ρ) :: xs = zs at h
  induction h generalizing ρ xs with
  | run v r => cases eq; exact .run (ok _ _ v) (run _ _ r)
  | step _ up v ih =>
    cases eq
    obtain ⟨τ, ys, same, r⟩ := up.opening sub
    exact .step (ih same.symm) (r.prepend pre) (ok _ _ v)

theorem Core.skip (h : Core p a w x ((θ, ρ) :: xs)) (v : ValidMem μ) (ha : Down μ a) (sub : μ ⊆ θ) :
    Core p a w x ((μ, μ) :: (θ, ρ) :: xs) := by
  refine h.lift (pre := [(μ, μ)]) le_rfl ?_ (fun _ _ t => .skip t)
  intro z ys ok
  obtain ⟨s, hs, down⟩ := ok.last
  refine ⟨?_, List.pairwise_cons.mpr ⟨?_, ok.grows⟩, ?_, ⟨s, .tail _ hs, down⟩, ok.order, ?_⟩
  · exact List.forall_mem_cons.mpr ⟨⟨v, v, le_rfl⟩, ok.mem⟩
  · exact List.forall_mem_cons.mpr ⟨sub, fun t ht =>
      sub.trans ((ok.mem _ (.head _)).2.2.trans ((List.pairwise_cons.mp ok.grows).1 t ht))⟩
  · exact List.forall_mem_cons.mpr ⟨ha, ok.first⟩
  · exact List.forall_mem_cons.mpr ⟨fun _ yes no => (no yes).elim, ok.bound⟩

theorem earlier (ok : (Trace.mk b ((μ, ρ) :: xs) w).Valid) (ha : Down μ a) (le : a ≤ b) :
    (Trace.mk a ((μ, ρ) :: xs) w).Valid := by
  refine ⟨ok.mem, ok.grows, ?_, ok.last, le.trans ok.order, ?_⟩
  · exact List.forall_mem_cons.mpr ⟨ha, fun t ht =>
      more ((ok.mem _ (.head _)).2.2.trans ((List.pairwise_cons.mp ok.grows).1 t ht)) ha⟩
  · intro s hs d hd no
    obtain ⟨l, r, lt⟩ := ok.bound s hs d hd no
    exact ⟨le.trans l, r, (le _).trans_lt lt⟩

theorem Core.get {k : V → Prog n V X} (h : Core (k m.val) (a ⊔ m.view) w x ((μ, ρ) :: xs))
    (ha : Down μ a) (hit : m ∈ μ) (can : a m.loc ≤ m.time) :
    Core (.get m.loc k) a w x ((μ, ρ) :: xs) :=
  h.lift (pre := []) le_rfl (fun _ _ v => earlier v ha le_sup_left) (fun _ _ r => .get m hit can r)

theorem Core.put (h : Core p m.view w x ((extend μ m, ρ) :: xs))
    (v : ValidMem μ) (ha : Down μ a) (wr : Publishes μ a m) :
    Core (.put m.loc m.val p) a w x ((μ, ρ) :: xs) := by
  refine h.lift (pre := []) old_mem ?_ (fun _ _ t => .put m wr t)
  intro z ys ok
  have lo := (advances wr).le
  have t := earlier ok (more old_mem ha) lo
  obtain ⟨_, vz, sub⟩ := t.mem _ (.head _)
  refine ⟨List.forall_mem_cons.mpr ⟨⟨v, vz, old_mem.trans sub⟩, fun _ h => t.mem _ (.tail _ h)⟩,
    by simpa only [List.nil_append, List.pairwise_cons] using t.grows,
    List.forall_mem_cons.mpr ⟨ha, fun _ h => t.first _ (.tail _ h)⟩,
    by simpa only [List.nil_append, List.exists_mem_cons_iff] using t.last, t.order, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun d hd no => ?_, fun _ h => t.bound _ (.tail _ h)⟩
  by_cases eq : d = m
  · subst d; exact ⟨lo, ok.order, wr.advance⟩
  · exact t.bound _ (.head _) d hd (fun g => (mem_add.mp g).elim eq no)

end SSA.RAInterference.Proofs
