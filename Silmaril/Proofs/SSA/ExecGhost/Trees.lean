module

public import Silmaril.SSA.ExecGhost.Trees.Defs

/-! # Local structure of S12 erasure for Neel Krishnaswami's *ssa-v2* -/

public section

namespace SSA.ExecGhost.Proofs

variable {𝔸 X : Type} {S : ActSig} {p : S.Kind → Kind}
  {R Q : Thread 𝔸 S X → Thread 𝔸 S X → Prop} {t u : Thread 𝔸 S X} {n : ℕ}

theorem layer_mono (h : Layer p R n t u) (f : ∀ c d, R c d → Q c d) :
    Layer p Q n t u := by
  induction h with
  | ready h =>
    cases h with
    | bot => exact .ready .bot
    | ret x => exact .ready (.ret x)
    | node a k l hp hr => exact .ready (.node a k l hp fun b => f _ _ (hr b))
  | observe k v g hp _ ih => exact .observe k v g hp ih

theorem erases_layer (h : Erases p t u) : Layer p (Erases p) (depth p t u) t u := by
  obtain ⟨R, hr, step⟩ := h
  obtain ⟨n, hn⟩ := step _ _ hr
  have hx := layer_mono hn (Q := Erases p) (fun _ _ h => ⟨R, h, step⟩)
  exact Nat.sInf_mem (s := {i | Layer p (Erases p) i t u}) ⟨n, hx⟩

theorem layer_erases (h : Layer p (Erases p) n t u) : Erases p t u := by
  refine ⟨fun c d => Erases p c d ∨ ∃ i, Layer p (Erases p) i c d, .inr ⟨n, h⟩, ?_⟩
  rintro c d (h | ⟨i, h⟩)
  · exact ⟨_, layer_mono (erases_layer h) fun _ _ => Or.inl⟩
  · exact ⟨i, layer_mono h fun _ _ => Or.inl⟩

theorem erases_cases (h : Erases p t u) :
    Head p (Erases p) t u ∨
    ∃ (k : S.Kind) (v : S.Arg k) (f : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Thread 𝔸 S X),
      t = Tree.node ⟨.inl k, v⟩ f ∧ p k = .observe ∧
      ∀ b, Erases p (f b) u ∧ depth p (f b) u < depth p t u := by
  generalize he : depth p t u = n
  have hl : Layer p (Erases p) n t u := he ▸ erases_layer h
  cases hl with
  | ready hh => exact Or.inl hh
  | observe k v f hp hs =>
    exact Or.inr ⟨k, v, f, rfl, hp, fun b =>
      ⟨layer_erases (hs b), Nat.lt_succ_of_le (Nat.sInf_le (hs b))⟩⟩

theorem head_flip (h : Head p R t u) : Head p (fun x y => R y x) u t := by
  cases h with
  | bot => exact .bot
  | ret x => exact .ret x
  | node a f g hp hr => exact .node a g f hp hr

theorem head_node {a : (thrSig 𝔸 S).Act} {f : (thrSig 𝔸 S).R a → Thread 𝔸 S X}
    (h : Head p R (Tree.node a f) u) :
    classify p a.kind = .run ∧ ∃ g, u = Tree.node a g ∧ ∀ b, R (f b) (g b) := by
  generalize he : Tree.node a f = t at h
  cases h with
  | bot => exact (Tree.bot_ne_node _ _ he.symm).elim
  | ret x => exact (Tree.ret_ne_node _ _ _ he.symm).elim
  | node a' f' g hp hr =>
    cases Tree.node_act_inj he
    cases Tree.node_inj he
    exact ⟨hp, g, rfl, hr⟩

theorem head_ret {x : X} (h : Head p R (Tree.ret x) u) : u = Tree.ret x := by
  generalize he : Tree.ret x = t at h
  cases h with
  | bot => exact (Tree.bot_ne_ret _ he.symm).elim
  | ret _ => rfl
  | node => exact (Tree.ret_ne_node _ _ _ he).elim

theorem head_bot (h : Head p R ⊥ u) : u = ⊥ := by
  generalize he : (⊥ : Thread 𝔸 S X) = t at h
  cases h with
  | bot => rfl
  | ret _ => exact (Tree.bot_ne_ret _ he).elim
  | node => exact (Tree.bot_ne_node _ _ he).elim

theorem head_ended (h : Head p R t u) (hh : Ended t) : Ended u := by
  rcases hh with ⟨x, rfl⟩ | ⟨f, rfl⟩
  · exact Or.inl ⟨x, head_ret h⟩
  · obtain ⟨_, g, he, _⟩ := head_node h
    exact Or.inr ⟨g, he⟩

end SSA.ExecGhost.Proofs
