module

public import Silmaril.Proofs.SSA.RAInterference.Reservation

/-! Fold a whole interrupted path into one test of exact uninterrupted outcomes. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

variable {γ S F T : Mem n V} {A : View n}

-- T extends the synthesized opening F with the lower halves of earlier
-- program writes. Reads of the comparison program wait until the next
-- local write, or the final snapshot. They need not be in lockstep.
def Test (γ μ F : Mem n V) (p : Prog n V X) (A : View n)
    (xs : List (Transition n V)) (w : View n) (x : X) : Prop :=
  ∀ T, F ⊆ T → ValidMem T → Down T A → (∀ d ∈ T, d ∉ F → Lower γ μ d) →
    ∃ U W, Run p T A U W x ∧
      ∀ q B b, Run q T B U W x → Below γ b B → Placed w x q b xs

theorem synthesize (r : Executes w x p a xs) (ok : (Trace.mk a xs w).Valid)
    (v : ValidMem γ) (sub : ∀ s ∈ xs, s.2 ⊆ γ)
    (before : ∀ s ∈ xs, μ ⊆ s.1) (h : Shadows μ S a) (dec : Decodes γ A a) :
    ∃ F, ValidMem F ∧ (∀ d ∈ F, Upper γ d) ∧ Future S F a ∧ Test γ μ F p A xs w x := by
  induction r generalizing μ S A with
  | @stop θ a le =>
    have incl := before _ (.head _)
    have ambient := sub _ (.head _)
    refine ⟨S, h.valid, (h.more (incl.trans ambient)).copies, .refl, fun T _ _ _ old => ?_⟩
    refine ⟨T, A, .ret, fun q B b r low => complete v ambient dec le ?_ r low⟩
    intro d hd
    by_cases mem : d ∈ S
    · exact .inl ((h.more incl).copies d mem)
    · exact .inr ((old d hd mem).more incl)
  | skip r ih =>
    obtain ⟨F, vf, copies, late, test⟩ := ih (tail_valid ok (nonempty r))
      (fun s hs => sub s (.tail _ hs)) (fun s hs => before s (.tail _ hs)) h dec
    refine ⟨F, vf, copies, late, fun T inc vt ht old => ?_⟩
    obtain ⟨U, W, ev, lift⟩ := test T inc vt ht old
    exact ⟨U, W, ev, fun q B b r low => .skip (lift q B b r low)⟩
  | @get a θ ρ xs k m hit can r ih =>
    have incl := before _ (.head _)
    obtain ⟨u, _, growth⟩ := ok.mem _ (.head _)
    have up := growth.trans (sub _ (.head _))
    have ha := ok.first _ (.head _)
    have hb := join_down ha (u.causal _ hit)
    obtain ⟨S', h', future⟩ := (h.more incl).raise u ha hb le_sup_left
    obtain ⟨d, hd, key, val, read, after⟩ := select_read u v up h' dec hit can
    obtain ⟨F, vf, copies, late, test⟩ := ih (residual ok (executes_placed r) u hb) sub
      (by simpa only [List.forall_mem_cons] using
        And.intro (show θ ⊆ θ from le_rfl) (fun s hs => growth.trans ((List.pairwise_cons.mp ok.grows).1 s hs)))
      h' after
    refine ⟨F, vf, copies, future.trans late le_sup_left, fun T inc vt ht old => ?_⟩
    have yes := inc (late.grows hd)
    obtain ⟨U, W, ev, lift⟩ := test T inc vt (join_down ht (vt.causal _ yes))
      (fun l h no => (old l h no).more incl)
    exact ⟨U, W, .get (.ask d yes key read (by rw [val]; exact .ret)) ev, lift⟩
  | @put a θ ρ xs k m wr r ih =>
    have incl := before _ (.head _)
    have path := executes_placed r
    have up := (grows path).trans (sub _ (.head _))
    have hit := up new_mem
    have hb := wr.valid.causal m new_mem
    have start := (h.more incl).more (old_mem (m := m))
    have h' := start.add wr.valid hb new_mem wr.advance wr.update
    let d := reserved m A
    have after := reserve_decodes v hit dec wr
    have mid := residual ok path wr.valid hb
    obtain ⟨F, vf, copies, late, test⟩ := ih mid (by simpa only [List.forall_mem_cons] using sub)
      (by simpa only [List.forall_mem_cons] using And.intro (show extend θ m ⊆ extend θ m from le_rfl)
           (fun s hs => (grows path).trans ((List.pairwise_cons.mp ok.grows).1 s hs))) h' after
    have next : Future S (extend S (shadow m m.view)) a := .add wr.advance
    refine ⟨F, vf, copies, next.trans late (advances wr).le, fun T inc vt ht old => ?_⟩
    have prev : ∀ l ∈ T, l ∉ F → Lower γ θ l := fun l hl no => (old l hl no).more incl
    have add : Publishes T A d := reserve v (old_mem.trans up) hit dec wr vt ht (by
      intro l hl
      by_cases mem : l ∈ F
      · exact .inl (copies l mem)
      · exact .inr (prev l hl mem))
    obtain ⟨U, W, ev, lift⟩ := test (extend T d) (inc.trans old_mem) add.valid
      (add.valid.causal _ new_mem) (by
        intro l hl no
        rcases mem_add.mp hl with rfl | hl
        · exact ⟨m, new_mem, rfl, rfl, rfl, reserved_time, after⟩
        · exact (prev l hl no).more old_mem)
    refine ⟨U, W, .put d add ev, fun q B b matched low => ?_⟩
    exact through (d := d) v (old_mem.trans up) wr.new rfl rfl after (ev.grows new_mem) add.new
      (run_bounds ev).2 (fun l hl cmp => available v hit after (h.more incl) late prev hl cmp)
      (fun q hq => lift q _ _ hq ⟨_, after, le_rfl⟩) matched low

theorem exact_test (r : Executes w x p a xs) (ok : (Trace.mk a xs w).Valid) :
    ∃ F U W, ValidMem F ∧ Down F a ∧ Run p F a U W x ∧
      ∀ q, Run q F a U W x → Placed w x q a xs := by
  obtain ⟨s, hs, ha, _, top⟩ := ambient ok
  have v := (ok.mem s hs).2.1
  cases xs with
  | nil => cases hs
  | cons t ts =>
    obtain ⟨S, h⟩ := initial (ok.mem t (.head _)).1 (ok.first t (.head _))
    have dec := self_decode v ha
    obtain ⟨F, vf, _, late, test⟩ := synthesize r ok v top (by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact le_rfl
      · exact (ok.mem _ (.head _)).2.2.trans ((List.pairwise_cons.mp ok.grows).1 u hu)) h dec
    have down := more late.grows h.down
    obtain ⟨U, W, ev, lift⟩ := test F le_rfl vf down (fun _ yes no => (no yes).elim)
    exact ⟨F, U, W, vf, down, ev, fun q rq => lift q _ _ rq ⟨_, dec, le_rfl⟩⟩

end SSA.RAInterference.Proofs
