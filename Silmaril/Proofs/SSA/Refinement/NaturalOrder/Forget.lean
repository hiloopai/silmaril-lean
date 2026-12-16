module

public import Silmaril.SSA.Refinement.NaturalOrder.ReannotationDefs

/-! Neel Krishnaswami, *ssa-v2*, concurrent invariant safety §2(f).
Invert the released formula erasure on N8. Only newlock and the two
forks have non-unique arguments. -/

public section
noncomputable section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Pool
variable {A : Type} [DecidableEq A] [Infinite A] {l a i j : A} {c : Code A}

local notation "S" => Ref.ModelD16.sig (Std.modelD16 A)
local notation "Tsig" => thrSigF A (Std.Fml A) S

private def Unique (r : Code A) := ∀ c : Code A, c.forget = r.forget → c = r

private theorem unique_bot : Unique (⊥ : Code A) := by
  intro c h
  rw [Tree.forget_bot] at h
  exact Tree.mapSig_eq_bot_iff.mp h

private theorem unique_ret (v : Val A) : Unique (Tree.ret v) := by
  intro c h
  rw [Tree.forget_ret] at h
  exact Tree.forget_eq_ret h

private theorem unique_node {k : (Tsig).Kind} {v : (Tsig).Arg k} {f : (Tsig).Ret k → Code A}
    (hi : Function.Injective (thrSigF.forgetArg A (Std.Fml A) S k)) (hf : ∀ b, Unique (f b)) :
    Unique (Tree.node ⟨k, v⟩ f) := by
  intro c h
  rw [Tree.forget_node] at h
  obtain ⟨u, g, rfl, e, he⟩ := Tree.forget_eq_node h
  obtain rfl := hi e
  exact congrArg (Tree.node _) (funext fun b => hf b _ (congrFun he b).symm)

private theorem unique_inc : Unique (increment l a) := by
  iterate 4 refine unique_node (fun _ _ e => e) fun _ => ?_
  exact unique_node (fun _ _ e => e) fun _ => unique_bot

private theorem unique_finish : Unique (joinN i (joinN j (finish l a))) := by
  iterate 3 refine unique_node (fun _ _ e => e) fun _ => ?_
  exact unique_node (fun _ _ e => e) unique_ret

private abbrev fork (l a : A) (F : Contract A) (k : A → Code A) : Code A :=
  Tree.node ⟨.inr .fork, F⟩ (Sum.elim k (fun _ => increment l a))

private theorem invert_fork {F : Contract A} {k : A → Code A} (h : c.forget = (fork l a F k).forget) :
    ∃ G k', c = fork l a G k' ∧ ∀ i, (k' i).forget = (k i).forget := by
  unfold fork at h
  erw [Tree.forget_node] at h
  obtain ⟨G, f, rfl, _, eq⟩ := Tree.forget_eq_node h
  refine ⟨G, fun i => f (.inl i), ?_, fun i => (congrFun eq (.inl i)).symm⟩
  apply congrArg (Tree.node _)
  funext v
  cases v with
  | inl i => rfl
  | inr b => exact unique_inc _ (congrFun eq (.inr b)).symm

private theorem invert_workers {F : Contract A} {G : A → Contract A}
    (h : c.forget = (workers l a F G).forget) : ∃ F' G', c = workers l a F' G' := by
  obtain ⟨F', k, rfl, hk⟩ := invert_fork h
  have second (i : A) : ∃ H, k i = fork l a H (fun j => joinN i (joinN j (finish l a))) := by
    obtain ⟨H, k', eq, hk'⟩ := invert_fork (hk i)
    exact ⟨H, eq.trans (congrArg _ (funext fun j => unique_finish _ (hk' j)))⟩
  choose H hH using second
  exact ⟨F', H, congrArg (fork l a F') (funext hH)⟩

private theorem forget_fork {F F' : Contract A} {k k' : A → Code A}
    (h : ∀ i, (k i).forget = (k' i).forget) :
    (fork l a F k).forget = (fork l a F' k').forget := by
  unfold fork
  erw [Tree.forget_node, Tree.forget_node]
  apply congrArg (Tree.node _)
  funext v
  cases v with
  | inl i => exact h i
  | inr _ => rfl

theorem forget_iff : c.forget = (wide l).forget ↔ ∃ R F G, c = annotated l R F G := by
  constructor
  · intro h
    unfold wide program at h
    erw [Tree.forget_node] at h
    obtain ⟨R, f, rfl, _, eq⟩ := Tree.forget_eq_node h
    have body (a : A) : ∃ F G, f a = workers l a F G := by
      let C := (half a (Outbox.N5.occupied l), half a (Outbox.N5.occupied l))
      exact invert_workers (F := C) (G := fun _ => C) (congrFun eq a).symm
    choose F G h using body
    exact ⟨R, F, G, congrArg (Tree.node _) (funext h)⟩
  · rintro ⟨R, F, G, rfl⟩
    unfold annotated wide program
    erw [Tree.forget_node, Tree.forget_node]
    apply congrArg (Tree.node _)
    funext a
    exact forget_fork fun _ => forget_fork fun _ => rfl

end SSA.Refinement.NaturalOrder.N8.Proofs
