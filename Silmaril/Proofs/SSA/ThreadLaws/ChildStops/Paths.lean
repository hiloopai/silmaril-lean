module

public import Silmaril.SSA.ThreadLaws.ChildStops.Defs

/-! Neel Krishnaswami, *SSA v2*, `lean/SSA/Thread/ChildStops.lean` at
`d313f96b7fd926454ca15d676f23000fc438d9ce`. Adapted to the pinned types.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA

namespace Tree

section Gen

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

/-- The labelling of a node, below the root. -/
theorem proof_val_node_cons (a : Act) (κ : R a → Tree R X) (r : R a) (p : Path R) :
    (node a κ).val (⟨a, r⟩ :: p) = (κ r).val p :=
  (congrArg (fun t : Tree R X => t.val p) (node_sub a κ r))

/-- The labelling of a node, below another action. -/
theorem proof_val_node_cons_ne {a : Act} (κ : R a → Tree R X) {s : Σ a, R a} (h : s.1 ≠ a)
    (p : Path R) : (node a κ).val (s :: p) = Part.none := by
  simp [node, Raw.node, h]

private theorem Raw.bind_eq_of_noRet (k k' : X → Raw R Y) :
    ∀ (p : Path R) (t : Raw R X), (∀ q x, Sum.inl x ∉ t q) → Raw.bind k p t = Raw.bind k' p t
  | [], t, h => by
    simp only [Raw.bind]
    rcases Part.eq_none_or_eq_some (t []) with e | ⟨z, e⟩
    · rw [e, Part.bind_none, Part.bind_none]
    · rw [e, Part.bind_some, Part.bind_some]
      cases z with
      | inl x => exact absurd (e ▸ Part.mem_some _) (h [] x)
      | inr a => rfl
  | s :: p, t, h => by
    simp only [Raw.bind]
    rcases Part.eq_none_or_eq_some (t []) with e | ⟨z, e⟩
    · rw [e, Part.bind_none, Part.bind_none]
    · rw [e, Part.bind_some, Part.bind_some]
      cases z with
      | inl x => exact absurd (e ▸ Part.mem_some _) (h [] x)
      | inr a => exact Raw.bind_eq_of_noRet k k' p (Raw.child t s) fun q x => h (s :: q) x

/-- **Sequencing after a tree with no leaf `ret` does nothing.** -/
theorem NoRet.proof_bind_eq {c : Tree R X} (h : NoRet c) (k k' : X → Tree R Y) : bind c k = bind c k' :=
  ext (funext fun p => Raw.bind_eq_of_noRet _ _ p c.val h)

theorem proof_noRet_bot : NoRet (⊥ : Tree R X) := fun _ _ h => Part.notMem_none _ h

theorem NoRet.proof_ne_ret {c : Tree R X} (h : NoRet c) (x : X) : c ≠ ret x := fun e =>
  h [] x (e ▸ Part.mem_some _)

theorem NoRet.proof_sub {a : Act} {κ : R a → Tree R X} (h : NoRet (node a κ)) (r : R a) :
    NoRet (κ r) := fun p x hx => h (⟨a, r⟩ :: p) x (by rw [proof_val_node_cons]; exact hx)

/-- **A property that no leaf has, and that the subtrees of a node keep, is of trees with no
leaf.** -/
theorem NoRet.proof_coind (P : Tree R X → Prop)
    (hP : ∀ c, P c → (∀ x, c ≠ ret x) ∧ ∀ a (κ : R a → Tree R X), c = node a κ → ∀ r, P (κ r))
    {c : Tree R X} (h : P c) : NoRet c := by
  intro p
  induction p generalizing c with
  | nil =>
    intro x hx
    rcases Tree.cases c with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · exact Part.notMem_none _ hx
    · exact (hP _ h).1 y rfl
    · have e : Sum.inl x = (Sum.inr a : X ⊕ Act) := Part.mem_some_iff.1 hx
      cases e
  | cons s p ih =>
    intro x hx
    rcases Tree.cases c with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · exact Part.notMem_none _ hx
    · exact Part.notMem_none _ hx
    · obtain ⟨a', r⟩ := s
      by_cases ha : a' = a
      · subst ha
        rw [proof_val_node_cons] at hx
        exact ih ((hP _ h).2 _ _ rfl r) x hx
      · rw [proof_val_node_cons_ne κ (s := ⟨a', r⟩) ha] at hx
        exact Part.notMem_none _ hx

theorem proof_noRet_node {a : Act} {κ : R a → Tree R X} (h : ∀ r, NoRet (κ r)) : NoRet (node a κ) :=
  NoRet.proof_coind (fun c => NoRet c ∨ c = node a κ) (fun c hc => by
    rcases hc with hc | rfl
    · exact ⟨hc.proof_ne_ret, fun a' κ' e r => Or.inl ((e ▸ hc : NoRet (node a' κ')).proof_sub r)⟩
    · refine ⟨fun x e => ret_ne_node _ _ _ e.symm, fun a' κ' e r => ?_⟩
      obtain rfl := node_act_inj e
      obtain rfl := node_inj e
      exact Or.inl (h r)) (Or.inr rfl)

/-- Sequencing after a tree with no leaf has no leaf. -/
theorem NoRet.proof_bind_left {c : Tree R X} (h : NoRet c) (k : X → Tree R Y) : NoRet (bind c k) :=
  NoRet.proof_coind (fun c' => ∃ c : Tree R X, c' = bind c k ∧ NoRet c) (fun c' hc' => by
    obtain ⟨c, rfl, hc⟩ := hc'
    rcases Tree.cases c with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [bot_bind]
      exact ⟨fun x => bot_ne_ret x, fun a κ e => (bot_ne_node _ _ e).elim⟩
    · exact (hc.proof_ne_ret y rfl).elim
    · rw [bind_node]
      refine ⟨fun x e => ret_ne_node _ _ _ e.symm, fun a' κ' e r => ?_⟩
      obtain rfl := node_act_inj e
      obtain rfl := node_inj e
      exact ⟨κ r, rfl, hc.proof_sub r⟩) ⟨c, rfl, h⟩

/-- Sequencing with trees with no leaf has no leaf. -/
theorem proof_noRet_bind (c : Tree R X) {k : X → Tree R Y} (hk : ∀ x, NoRet (k x)) :
    NoRet (bind c k) :=
  NoRet.proof_coind (fun c' => NoRet c' ∨ ∃ c : Tree R X, c' = bind c k) (fun c' hc' => by
    rcases hc' with hc' | ⟨c, rfl⟩
    · exact ⟨hc'.proof_ne_ret, fun a' κ' e r => Or.inl ((e ▸ hc' : NoRet (node a' κ')).proof_sub r)⟩
    · rcases Tree.cases c with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
      · rw [bot_bind]
        exact ⟨fun x => bot_ne_ret x, fun a κ e => (bot_ne_node _ _ e).elim⟩
      · rw [ret_bind]
        exact ⟨(hk y).proof_ne_ret, fun a' κ' e r =>
          Or.inl ((e ▸ hk y : NoRet (node a' κ')).proof_sub r)⟩
      · rw [bind_node]
        refine ⟨fun x e => ret_ne_node _ _ _ e.symm, fun a' κ' e r => ?_⟩
        obtain rfl := node_act_inj e
        obtain rfl := node_inj e
        exact Or.inr ⟨κ r, rfl⟩) (Or.inr ⟨c, rfl⟩)

variable {B : (Σ a, R a) → Prop}

/-- The subtrees of a node. -/
theorem Stops.proof_sub {a : Act} {κ : R a → Tree R X} (h : Stops B (node a κ)) (r : R a) :
    Stops B (κ r) := fun p x hx e he =>
  h (⟨a, r⟩ :: p) x (by rw [proof_val_node_cons]; exact hx) e (List.mem_cons_of_mem _ he)

/-- The subtree below an edge in `B` has no leaf. -/
theorem Stops.proof_noRet {a : Act} {κ : R a → Tree R X} (h : Stops B (node a κ)) {r : R a}
    (hB : B ⟨a, r⟩) : NoRet (κ r) := fun p x hx =>
  h (⟨a, r⟩ :: p) x (by rw [proof_val_node_cons]; exact hx) _ List.mem_cons_self hB

/-- **A property that the subtrees of a node keep, but for those below an edge in `B`, which
have no leaf, is of trees with no leaf below an edge in `B`.** -/
theorem Stops.proof_coind (P : Tree R X → Prop)
    (hP : ∀ c, P c → ∀ a (κ : R a → Tree R X), c = node a κ →
      ∀ r, (B ⟨a, r⟩ → NoRet (κ r)) ∧ (¬ B ⟨a, r⟩ → P (κ r)))
    {c : Tree R X} (h : P c) : Stops B c := by
  intro p
  induction p generalizing c with
  | nil =>
    intro x _ e he
    cases he
  | cons s p ih =>
    intro x hx e he
    rcases Tree.cases c with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · exact (Part.notMem_none _ hx).elim
    · exact (Part.notMem_none _ hx).elim
    · obtain ⟨a', r⟩ := s
      by_cases ha : a' = a
      · subst ha
        rw [proof_val_node_cons] at hx
        obtain ⟨h1, h2⟩ := hP _ h _ _ rfl r
        by_cases hB : B ⟨a', r⟩
        · exact (h1 hB p x hx).elim
        · rcases List.mem_cons.1 he with rfl | he
          · exact hB
          · exact ih (h2 hB) x hx e he
      · rw [proof_val_node_cons_ne κ (s := ⟨a', r⟩) ha] at hx
        exact (Part.notMem_none _ hx).elim

/-- What `Stops.proof_coind` asks, of a tree that has the property. -/
theorem Stops.proof_destr {c : Tree R X} (h : Stops B c) {P : Tree R X → Prop} (hP : ∀ c, Stops B c → P c)
    (a : Act) (κ : R a → Tree R X) (e : c = node a κ) (r : R a) :
    (B ⟨a, r⟩ → NoRet (κ r)) ∧ (¬ B ⟨a, r⟩ → P (κ r)) := by
  subst e
  exact ⟨fun hB => h.proof_noRet hB, fun _ => hP _ (h.proof_sub r)⟩

theorem proof_stops_ret (x : X) : Stops B (ret x : Tree R X) :=
  Stops.proof_coind (fun c => c = ret x) (fun c hc a κ e => by
    rw [hc] at e
    exact (ret_ne_node _ _ _ e).elim) rfl

theorem proof_stops_bot : Stops B (⊥ : Tree R X) :=
  Stops.proof_coind (fun c => c = ⊥) (fun c hc a κ e => by
    rw [hc] at e
    exact (bot_ne_node _ _ e).elim) rfl

/-- A node: the subtrees below an edge in `B` have no leaf, and the others have the property. -/
theorem proof_stops_node {a : Act} {κ : R a → Tree R X}
    (h : ∀ r, (B ⟨a, r⟩ → NoRet (κ r)) ∧ (¬ B ⟨a, r⟩ → Stops B (κ r))) : Stops B (node a κ) :=
  Stops.proof_coind (fun c => Stops B c ∨ c = node a κ) (fun c hc a' κ' e r => by
    rcases hc with hc | rfl
    · exact hc.proof_destr (fun _ => Or.inl) a' κ' e r
    · obtain rfl := node_act_inj e
      obtain rfl := node_inj e
      exact ⟨(h r).1, fun hB => Or.inl ((h r).2 hB)⟩) (Or.inr rfl)

/-- The node clause of `Stops.proof_coind`, for `c ; k` with `c` a node. -/
private theorem stops_bind_node (P : Tree R Y → Prop) {k : X → Tree R Y} {a : Act}
    {κ : R a → Tree R X} (hc : Stops B (node a κ))
    (hP : ∀ c : Tree R X, Stops B c → P (bind c k)) (a' : Act) (κ' : R a' → Tree R Y)
    (e : bind (node a κ) k = node a' κ') (r : R a') :
    (B ⟨a', r⟩ → NoRet (κ' r)) ∧ (¬ B ⟨a', r⟩ → P (κ' r)) := by
  rw [bind_node] at e
  obtain rfl := node_act_inj e
  obtain rfl := node_inj e
  exact ⟨fun hB => (hc.proof_noRet hB).proof_bind_left k, fun _ => hP _ (hc.proof_sub r)⟩

/-- **Sequencing keeps the property.** -/
theorem Stops.proof_bind {c : Tree R X} (h : Stops B c) {k : X → Tree R Y} (hk : ∀ x, Stops B (k x)) :
    Stops B (Tree.bind c k) :=
  Stops.proof_coind (fun c' => Stops B c' ∨ ∃ c : Tree R X, c' = Tree.bind c k ∧ Stops B c)
    (fun c' hc' a' κ' e r => by
      rcases hc' with hc' | ⟨c, rfl, hc⟩
      · exact hc'.proof_destr (fun _ => Or.inl) a' κ' e r
      · rcases Tree.cases c with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
        · rw [bot_bind] at e
          exact (bot_ne_node _ _ e).elim
        · rw [ret_bind] at e
          exact (hk y).proof_destr (fun _ => Or.inl) a' κ' e r
        · exact stops_bind_node
            (fun c' => Stops B c' ∨ ∃ c : Tree R X, c' = Tree.bind c k ∧ Stops B c) hc
            (fun c hc => Or.inr ⟨c, rfl, hc⟩) a' κ' e r)
    (Or.inr ⟨c, rfl, h⟩)

/-- **The loop keeps the property.** -/
theorem proof_stops_dagger {f : X → Tree R (Y ⊕ X)} (hf : ∀ x, Stops B (f x)) (x : X) :
    Stops B (dagger f x) := by
  let P : Tree R Y → Prop := fun c' =>
    ∃ c : Tree R (Y ⊕ X), c' = Tree.bind c (Sum.elim ret (dagger f)) ∧ Stops B c
  refine Stops.proof_coind P (fun c' hc' a' κ' e r => ?_) ⟨f x, dagger_fix f x, hf x⟩
  obtain ⟨c, rfl, hc⟩ := hc'
  rcases Tree.cases c with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [bot_bind] at e
    exact (bot_ne_node _ _ e).elim
  · rw [ret_bind] at e
    cases y with
    | inl y => exact (ret_ne_node _ _ _ e).elim
    | inr x₁ =>
      have e' : dagger f x₁ = node a' κ' := e
      obtain ⟨x₂, -, hx₂, e₂⟩ := dagger_ne_bot (c := f) (x := x₁) (by
        rw [e']
        exact fun h => bot_ne_node _ _ h.symm)
      rw [e₂, dagger_fix] at e'
      rcases Tree.cases (f x₂) with e₃ | ⟨y, e₃⟩ | ⟨a, κ, e₃⟩
      · rw [e₃, bot_bind] at e'
        exact (bot_ne_node _ _ e').elim
      · rw [e₃, ret_bind] at e'
        cases y with
        | inl y => exact (ret_ne_node _ _ _ e').elim
        | inr x₃ => exact (hx₂ x₃ e₃).elim
      · rw [e₃] at e'
        exact stops_bind_node P (e₃ ▸ hf x₂) (fun c hc => ⟨c, rfl, hc⟩) a' κ' e' r
  · exact stops_bind_node P hc (fun c hc => ⟨c, rfl, hc⟩) a' κ' e r

end Gen

variable {𝔸 : Type u} {Fml : Type u} {S : ActSig.{u}} {X Y : Type u}

/-- The subtrees of a node. -/
theorem ChildStops.proof_sub {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X} (h : ChildStops (node a κ))
    (r : (thrSigF 𝔸 Fml S).R a) : ChildStops (κ r) :=
  Stops.proof_sub h r

/-- The child of a `fork` has no leaf `ret`. -/
theorem ChildStops.proof_child {P Q : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h : ChildStops (node ⟨.inr .fork, (P, Q)⟩ κ)) : NoRet (κ (Sum.inr PUnit.unit)) :=
  Stops.proof_noRet (B := IsChild) h ⟨rfl, HEq.rfl⟩

theorem proof_childStops_ret (x : X) : ChildStops (ret x : Tree (thrSigF 𝔸 Fml S).R X) := proof_stops_ret x

theorem ChildStops.proof_bind {c : Tree (thrSigF 𝔸 Fml S).R X} (h : ChildStops c)
    {k : X → Tree (thrSigF 𝔸 Fml S).R Y} (hk : ∀ x, ChildStops (k x)) :
    ChildStops (Tree.bind c k) :=
  Stops.proof_bind h hk

theorem proof_childStops_dagger {f : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
    (hf : ∀ x, ChildStops (f x)) (x : X) : ChildStops (dagger f x) :=
  proof_stops_dagger hf x

/-- **A `fork` whose child has no leaf `ret`.** -/
theorem proof_childStops_fork {P Q : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h1 : ∀ a : 𝔸, ChildStops (κ (Sum.inl a))) (h2 : NoRet (κ (Sum.inr PUnit.unit))) :
    ChildStops (node ⟨.inr .fork, (P, Q)⟩ κ) :=
  proof_stops_node fun (r : 𝔸 ⊕ PUnit.{u + 1}) =>
    match r with
    | Sum.inl a => ⟨fun hB => (nomatch eq_of_heq hB.2), fun _ => h1 a⟩
    | Sum.inr _ => ⟨fun _ => h2, fun hB => (hB ⟨rfl, HEq.rfl⟩).elim⟩

/-- A node that is not a `fork`. -/
theorem proof_childStops_node {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    (ha : a.kind ≠ Sum.inr ThrKind.fork) (h : ∀ r, ChildStops (κ r)) : ChildStops (node a κ) :=
  proof_stops_node fun r => ⟨fun hB => (ha hB.1).elim, fun _ => h r⟩

/-- **A tree of the model**, which has no node of a thread. -/
theorem proof_childStops_thrF (c : Tree S.R X) :
    ChildStops (thrF c : Tree (thrSigF 𝔸 Fml S).R X) :=
  Stops.proof_coind (fun c' => ∃ c : Tree S.R X, c' = thrF c) (fun c' hc' a' κ' e r => by
    obtain ⟨c, rfl⟩ := hc'
    rcases Tree.cases c with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [thrF_bot] at e
      exact (bot_ne_node _ _ e).elim
    · rw [thrF_ret] at e
      exact (ret_ne_node _ _ _ e).elim
    · rw [thrF_node] at e
      obtain rfl := node_act_inj e
      obtain rfl := node_inj e
      exact ⟨fun hB => (nomatch hB.1), fun _ => ⟨κ r, rfl⟩⟩) ⟨c, rfl⟩

end Tree

end SSA
