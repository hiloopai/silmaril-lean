module

public import Silmaril.SSA.Krishnaswami.Thread.PoolHolesAdequacy.Thms
public import Silmaril.SSA.Krishnaswami.Tree.DaggerUnique.Thms

/-! Silmaril proofs for **Neel Krishnaswami**, *ssa-v2*,
`lab-assertions-threads.md` §10.5. See NOTICES/KrishnaswamiSSA.
A distinguished new-lock argument denotes an action ending at bottom
or immediate bottom. Both readings commute with sequencing and loops. -/

@[expose] public section

universe u

namespace SSA.Pool.ReleaseProofs

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 Fml X Y : Type u} {S : ActSig.{u}}
local notation "U" => thrSigF 𝔸 Fml S
local notation "Tr" => Tree (ActSig.R (thrSigF 𝔸 Fml S))

variable (f : Fml → Option S.Act) (b : Bool)

def tag : (U).Act → Option S.Act
  | ⟨.inr .newlock, φ⟩ => f φ
  | _ => none

noncomputable def last (a : S.Act) : Tr X :=
  if b then Tree.node ⟨.inl a.kind, a.arg⟩ fun _ => ⊥ else ⊥

noncomputable def restore : Tr X → Tr X :=
  Tree.dagger fun t => t.elim (fun x => Tree.ret (.inl x))
    (fun a κ => (tag f a).elim (Tree.node a fun r => Tree.ret (.inr (κ r))) (last b)) ⊥

theorem map_bot : restore f b (⊥ : Tr X) = ⊥ := by
  unfold restore
  rw [Tree.dagger_fix, Tree.elim_bot, Tree.bot_bind]

theorem map_ret (x : X) : restore f b (Tree.ret x : Tr X) = Tree.ret x := by
  unfold restore
  rw [Tree.dagger_fix, Tree.elim_ret, Tree.ret_bind]
  rfl

theorem last_bind (a : S.Act) (k : X → Tr Y) : (last b a).bind k = last b a := by
  cases b <;> simp [last, Tree.bot_bind, Tree.bind_node]

theorem map_node (a : (U).Act) (κ : (U).R a → Tr X) :
    restore f b (Tree.node a κ) =
      (tag f a).elim (Tree.node a fun r => restore f b (κ r)) (last b) := by
  unfold restore
  rw [Tree.dagger_fix, Tree.elim_node]
  cases tag f a with
  | some a => exact last_bind b a _
  | none =>
    simp only [Option.elim_none, Tree.bind_node, Tree.ret_bind, Sum.elim_inr]

theorem map_bind (c : Tr X) (k : X → Tr Y) :
    restore f b (c.bind k) = (restore f b c).bind fun y => restore f b (k y) := by
  refine Tree.eq_of_bisim (fun t u => ∃ c : Tr X,
    t = restore f b (c.bind k) ∧ u = (restore f b c).bind fun y => restore f b (k y)) ?_ ⟨c, rfl, rfl⟩
  rintro _ _ ⟨t, rfl, rfl⟩
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact .inl (by rw [Tree.bot_bind, map_bot, map_bot, Tree.bot_bind])
  · exact .inl (by rw [Tree.ret_bind, map_ret, Tree.ret_bind])
  rw [Tree.bind_node, map_node, map_node]
  cases tag f a with
  | some a => exact .inl (last_bind b a _).symm
  | none =>
    simp only [Option.elim_none, Tree.bind_node]
    exact .inr (.inr (.inr ⟨a, _, _, rfl, rfl, fun r => ⟨κ r, rfl, rfl⟩⟩))

private theorem map_eq_ret {t : Tr X} {x : X} (h : restore f b t = Tree.ret x) : t = Tree.ret x := by
  rcases Tree.cases t with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [map_bot] at h
    exact (Tree.bot_ne_ret _ h).elim
  · rwa [map_ret] at h
  rw [map_node] at h
  cases e : tag f a with
  | none => rw [e] at h; exact (Tree.ret_ne_node _ _ _ h.symm).elim
  | some a =>
    rw [e] at h
    cases b with
    | false => exact (Tree.bot_ne_ret _ h).elim
    | true => exact (Tree.ret_ne_node _ _ _ h.symm).elim

theorem map_loop (c : X → Tr (Y ⊕ X)) (x : X) :
    restore f b (Tree.dagger c x) = Tree.dagger (fun y => restore f b (c y)) x := by
  let g := fun x => restore f b (c x)
  let H := fun x => restore f b (Tree.dagger c x)
  have fix : ∀ x, H x = (g x).bind (Sum.elim Tree.ret H) := by
    intro x
    unfold H g
    rw [Tree.dagger_fix, map_bind]
    congr 1
    funext v
    cases v <;> first | exact map_ret f b _ | rfl
  refine Tree.eq_dagger_of_fix fix ?_ x
  intro z hz
  by_cases bot : Tree.dagger c z = ⊥
  · exact congrArg (restore f b) bot |>.trans (map_bot f b)
  obtain ⟨y, path, active, he⟩ := Tree.dagger_ne_bot bot
  have lift : ∀ x y, Tree.Silent c x y → Tree.Silent g x y := by
    intro _ _ h
    induction h with
    | refl => exact .refl _
    | step e _ ih => exact .step ((congrArg (restore f b) e).trans (map_ret f b _)) ih
  rw [Tree.dagger_of_silent (lift _ _ path), Tree.dagger_fix] at hz
  rw [show H z = H y from congrArg (restore f b) he, fix]
  rcases Tree.bind_eq_bot hz with bot | ⟨v, ev, k⟩
  · rw [bot, Tree.bot_bind]
  rcases v with v | v
  · exact (Tree.bot_ne_ret _ k.symm).elim
  · exact (active v (map_eq_ret f b ev)).elim

variable [DecidableEq 𝔸] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {f}

theorem smul_map (hf : ∀ (π : FinPerm 𝔸) φ, f (π • φ) = (f φ).map (π • ·))
    (π : FinPerm 𝔸) (c : Tr X) : π • restore f b c = restore f b (π • c) := by
  refine Tree.eq_of_bisim (fun x y => ∃ t : Tr X, x = π • restore f b t ∧ y = restore f b (π • t))
    ?_ ⟨c, rfl, rfl⟩
  rintro _ _ ⟨t, rfl, rfl⟩
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · exact .inl (by rw [map_bot, Tree.smul_bot, map_bot])
  · exact .inl (by rw [map_ret, Tree.smul_ret, map_ret])
  have e : tag (𝔸 := 𝔸) f ⟨k, π • v⟩ = (tag f (⟨k, v⟩ : (U).Act)).map (π • ·) := by
    rcases k with k | k
    · rfl
    · cases k <;> first | rfl | exact hf π _
  erw [Tree.smul_node_mk, map_node, map_node, e]
  cases tag f (⟨k, v⟩ : (U).Act) with
  | none =>
    simp only [Option.elim_none, Option.map_none]
    erw [Tree.smul_node_mk]
    exact .inr (.inr (.inr ⟨_, _, _, rfl, rfl, fun r => ⟨_, rfl, rfl⟩⟩))
  | some a =>
    left
    change π • (last b a : Tr X) = last b (π • a)
    cases b
    · exact Tree.smul_bot π
    · simp only [last, ↓reduceIte]
      erw [Tree.smul_node_mk]
      simp only [Tree.smul_bot]
      rfl

end SSA.Pool.ReleaseProofs
