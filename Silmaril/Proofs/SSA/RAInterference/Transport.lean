module

public import Silmaril.Proofs.SSA.RAInterference.Placement

/-! Transport placements through environment edits, keeping every local release. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

variable {f : View n → View n} {s t : Transition n V}

def warp (f : View n → View n) (m : Msg n V) := {m with view := f m.view}

noncomputable def image (f : View n → View n) (μ : Mem n V) : Mem n V :=
  letI := Classical.decEq (Msg n V)
  μ.image (warp f)

def Ordered (f : View n → View n) (μ : Mem n V) :=
  ∀ {a b}, Down μ a → Down μ b → ∀ i, a i ≤ b i → f a i ≤ f b i

theorem inject (v : ValidMem μ) (hd : d ∈ μ) (hm : m ∈ μ)
    (eq : warp f d = warp f m) : d = m := by
  have loc : d.loc = m.loc := by simpa [warp] using congrArg Msg.loc eq
  have lo : d.start = m.start := by simpa [warp] using congrArg Msg.start eq
  by_contra ne
  rcases v.apart d hd m hm loc ne with h | h
  · exact (v.segment _ hd).not_ge (h.trans_eq lo.symm)
  · exact (v.segment _ hm).not_ge (h.trans_eq lo)

def Copies (f : View n → View n) (d m : Msg n V) :=
  d.loc = m.loc ∧ d.val = m.val ∧ d.time = f m.view m.loc ∧ d.view ≤ f m.view

theorem copies : Copies f (warp f m) m := ⟨rfl, rfl, rfl, le_rfl⟩

structure Edit (f : View n → View n) (s t : Transition n V) : Prop where
  sub : t.1 ⊆ t.2
  old : ∀ m ∈ s.1, ∃ d ∈ t.1, Copies f d m
  add : ∀ m ∈ s.2, m ∉ s.1 → warp f m ∈ t.2 ∧ warp f m ∉ t.1
  cover : ∀ d ∈ t.2, d ∉ t.1 → ∃ m ∈ s.2, m ∉ s.1 ∧ warp f m = d

theorem Edit.push (h : Edit f s t) (v : ValidMem μ) (sub : s.2 ⊆ μ) (hm : m ∈ s.2)
    (new : m ∉ s.1) : Edit f (extend s.1 m, s.2) (extend t.1 (warp f m), t.2) := by
  obtain ⟨hit, _⟩ := h.add m hm new
  refine ⟨fun _ hd => (mem_add.mp hd).elim (· ▸ hit) (fun e => h.sub e), ?_, ?_, ?_⟩
  · intro d hd
    rcases mem_add.mp hd with rfl | hd
    · exact ⟨_, new_mem, copies⟩
    · obtain ⟨e, he, cp⟩ := h.old d hd
      exact ⟨e, old_mem he, cp⟩
  · intro d hd no
    obtain ⟨yes, neg⟩ := h.add d hd (fun g => no (old_mem g))
    refine ⟨yes, fun g => (mem_add.mp g).elim ?_ neg⟩
    exact fun eq => no ((inject v (sub hd) (sub hm) eq) ▸ new_mem)
  · intro d hd no
    obtain ⟨e, he, ne, eq⟩ := h.cover d hd (fun g => no (old_mem g))
    exact ⟨e, he, fun g => (mem_add.mp g).elim (fun u => no (eq ▸ u ▸ new_mem)) ne, eq⟩

theorem transport (h : Placed w x p a xs) (v : ValidMem μ) (hw : Down μ w)
    (ord : Ordered f μ) (ha : Down μ a) (sub : ∀ s ∈ xs, s.2 ⊆ μ)
    (edit : List.Forall₂ (Edit f) xs ys) (low : b ≤ f a) : Placed (f w) x p b ys := by
  induction h generalizing ys b with
  | done le =>
    cases edit
    exact .done (low.trans fun i => ord ha hw i (le i))
  | skip _ ih =>
    cases edit with
    | @cons _ t _ _ e rest =>
      obtain ⟨u, z⟩ := t
      have eq : u = z := Finset.Subset.antisymm e.sub (by
        intro d hd
        by_contra no
        obtain ⟨m, yes, neg, _⟩ := e.cover d hd no
        exact neg yes)
      subst z
      exact .skip (ih ha (fun s hs => sub s (List.mem_cons_of_mem _ hs)) rest low)
  | @get a θ ρ xs k m hit can next ih =>
    obtain ⟨⟨u, z⟩, _, e, rest, rfl⟩ := List.forall₂_cons_left_iff.mp edit
    obtain ⟨d, hd, key, val, time, le⟩ := e.old m hit
    have hm := v.causal m (sub (θ, ρ) (by simp) (grows next hit))
    have both := join_down ha hm
    have before : b d.loc ≤ d.time := by
      rw [key, time]; exact (low _).trans (ord ha hm _ can)
    have after : b ⊔ d.view ≤ f (a ⊔ m.view) := sup_le
      (low.trans fun i => ord ha both i le_sup_left) (le.trans fun i => ord hm both i le_sup_right)
    rw [← key]
    exact .get d hd before (by rw [val]; exact ih both sub edit after)
  | @put a θ ρ xs k m new le next ih =>
    obtain ⟨⟨u, z⟩, _, e, rest, rfl⟩ := List.forall₂_cons_left_iff.mp edit
    have hm := grows next new_mem
    have sub' := sub (θ, ρ) (by simp)
    have md := v.causal m (sub' hm)
    refine .put (warp f m) (e.add m hm new).2 (low.trans fun i => ord ha md i (le i)) ?_
    refine ih md ?_ (.cons (e.push v sub' hm new) rest) le_rfl
    simpa only [List.forall_mem_cons] using sub

end SSA.RAInterference.Proofs
