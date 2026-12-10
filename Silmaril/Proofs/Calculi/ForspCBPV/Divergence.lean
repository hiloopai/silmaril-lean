module

public import Silmaril.Proofs.Calculi.ForspCBPV.Embedding
public import Silmaril.Proofs.Calculi.ForspCBPV.Lambda

/-!
# Divergence preservation

Each demand makes positive progress. Expanding the intervening finite
segments gives one consistent path, also for relational primitives.
-/

public section
namespace Silmaril.Calculi.ForspCBPV.Proofs

variable {α β : Type} {R : α → α → Prop} {T : β → β → Prop}

private inductive Walk (R : α → α → Prop) : α → α → Prop where
  | one {a b} : R a b → Walk R a b
  | cons {a b c} : R a b → Walk R b c → Walk R a c

theorem prepend {a b : α} (edge : R a b) (h : Infinite R b) : Infinite R a := by
  obtain ⟨p, rfl, hp⟩ := h
  let q : Nat → α := fun n => match n with | 0 => a | i + 1 => p i
  exact ⟨q, rfl, fun n => by cases n <;> first | exact edge | exact hp _⟩

private theorem Walk.prepend {a b : α} (walk : Walk R a b) (h : Infinite R b) : Infinite R a := by
  induction walk with
  | one edge => exact Proofs.prepend edge h
  | cons edge _ ih => exact Proofs.prepend edge (ih h)

private theorem infiniteOfProgress {a : α} (Q : α → Prop) (ha : Q a)
    (next : ∀ b, Q b → ∃ c, R b c ∧ Q c) : Infinite R a := by
  let advance (b : Subtype Q) : Subtype Q :=
    ⟨(next b.val b.property).choose, (next b.val b.property).choose_spec.2⟩
  let p : Nat → Subtype Q := Nat.rec ⟨a, ha⟩ (fun _ b => advance b)
  exact ⟨fun i => (p i).val, rfl, fun i => (next (p i).val (p i).property).choose_spec.1⟩

private theorem simulate {a : α} {b : β} (rel : α → β → Prop) (hr : rel a b)
    (step : ∀ {x y z}, R x y → rel x z → ∃ v, Walk T z v ∧ rel y v)
    (h : Infinite R a) : Infinite T b := by
  obtain ⟨p, rfl, hp⟩ := h
  -- In the middle of a segment, remember the source position at its end.
  let Q := fun z => ∃ i v, Walk T z v ∧ rel (p i) v
  have start : ∀ i z, rel (p i) z → Q z := by
    intro i z hz
    exact ⟨i + 1, step (hp i) hz⟩
  refine infiniteOfProgress Q (start 0 b hr) ?_
  rintro z ⟨i, v, walk, hv⟩
  cases walk with
  | one edge => exact ⟨v, edge, start i v hv⟩
  | cons edge tail => exact ⟨_, edge, i, v, tail, hv⟩

variable {D P W : Type} {M : Model D P W} {δ : Ops D}

private abbrev live (M : Model D P W) (a b : Forsp.ListConfig String D P W) :=
  Forsp.Step M.rules M.rel a (.more b)

private theorem runWalk {n a b} (h : Forsp.Runs M.rules M.rel n a (.more b)) (hn : 0 < n) :
    Walk (live M) a b := by
  induction n generalizing a with
  | zero => cases hn
  | succ n ih =>
    cases h with
    | step edge tail =>
      cases n with
      | zero => cases tail; exact .one edge
      | succ n => exact .cons edge (ih tail (Nat.zero_lt_succ n))

private theorem walk {a b} (h : Advances M a b) : Walk (live M) a b :=
  let ⟨_, hn, hs, _⟩ := h
  runWalk hs hn

private def At (M : Model D P W) (x : Env D × Comp D) (c : Forsp.ListConfig String D P W) :=
  ∃ e r s w k, Matches M x.1 e ∧ c = cfg (Code.comp x.2 r) e s w k

private theorem callStep {ρ m σ n c} (call : Calls M ρ m σ n) (hc : At M (ρ, m) c) :
    ∃ d, Walk (live M) c d ∧ At M (σ, n) d := by
  obtain ⟨e, r, s, w, k, he, rfl⟩ := hc
  obtain ⟨e', u, ks, he', entry, _⟩ := call he r s w k
  exact ⟨_, walk entry, e', .nil, s, u, ks, he', rfl⟩

private theorem demandStep {x y c} (edge : Demand M.ops x y) (hc : At M x c) :
    ∃ d, Walk (live M) c d ∧ At M y d := by
  cases edge with
  | @bound ρ m x n =>
    obtain ⟨e, r, s, w, k, he, rfl⟩ := hc
    obtain ⟨ks, entry, _⟩ := bindStart he m x n r s w k
    exact ⟨_, walk entry, e, _, s, _, ks, he, rfl⟩
  | @operator ρ m v a hv =>
    obtain ⟨e, r, s, w, k, he, rfl⟩ := hc
    obtain ⟨o, u, _, entry⟩ := value he hv (Code.comp m (Code.word "force" r)) s w k
    exact ⟨_, walk entry, e, _, o :: s, u, k, he, rfl⟩
  | bind hm => exact callStep (bindBody (executes hm)) hc
  | app hv hm => exact callStep (appBody hv (executes hm)) hc
  | force hv => exact callStep (forceBody hv) hc
  | fix => exact callStep fixBody hc
  | recur hv => exact callStep (recurBody hv) hc

theorem diverges {ρ m e} (h : Diverges M.ops ρ m) (he : Matches M ρ e)
    (r : Object D P) (s : List (Object D P)) (w : W) (k : List (Object D P × Bindings D P)) :
    Forsp.Diverges M.rules M.rel (cfg (Code.comp m r) e s w k) :=
  simulate (At M) ⟨e, r, s, w, k, he, rfl⟩ demandStep h

theorem compile_diverges {m} (h : Diverges M.ops .nil m) (s : List (Object D P)) (w : W) :
    Forsp.Diverges M.rules M.rel (.start (compile m) M.base s w) :=
  (walk (install m s w)).prepend (diverges h (.nil _) .nil s (M.alloc w).2 [])

private def CBVAt (x : CBV.Context D × Term D) (y : Env D × Comp D) :=
  CBV.Matches x.1 y.1 ∧ CBV.translate x.2 = y.2

private theorem cbvStep {a b c} (edge : CBV.Demand a b) (hc : CBVAt a c) :
    ∃ d, Walk (Demand δ) c d ∧ CBVAt b d := by
  obtain ⟨σ, n⟩ := c
  obtain ⟨he, rfl⟩ := hc
  cases edge with
  | operator => exact ⟨_, .one .bound, he, rfl⟩
  | operand hf =>
    obtain ⟨f, _, ef⟩ := cbv (δ := δ) hf he
    exact ⟨_, .cons (.bind ef) (.one .bound), .fn f he, rfl⟩
  | body hf ha =>
    obtain ⟨f, hr, ef⟩ := cbv (δ := δ) hf he
    obtain ⟨a, ar, ea⟩ := cbv (δ := δ) ha (.fn f he)
    cases hr with
    | lam x m hm =>
      exact ⟨_, .cons (.bind ef) (.cons (.bind ea) (.one (.app rfl (.force rfl .lam)))),
        .bind _ ar hm, rfl⟩

theorem cbv_diverges {ρ σ m} (h : CBV.Diverges ρ m) (he : CBV.Matches ρ σ) :
    Diverges δ σ (CBV.translate m) :=
  simulate CBVAt ⟨he, rfl⟩ cbvStep h

private theorem cbnStep {a b} (edge : CBN.Demand a b) :
    Demand δ (a.1.embed, CBN.translate a.2) (b.1.embed, CBN.translate b.2) := by
  cases edge with
  | var h => exact .force (findCBN h)
  | operator => exact .operator rfl
  | body h => exact .app rfl (cbn h)

theorem cbn_diverges {ρ m} (h : CBN.Diverges ρ m) : Diverges δ ρ.embed (CBN.translate m) := by
  obtain ⟨p, h0, hp⟩ := h
  exact ⟨fun i => ((p i).1.embed, CBN.translate (p i).2), by simp [h0], fun i => cbnStep (hp i)⟩

end Silmaril.Calculi.ForspCBPV.Proofs
