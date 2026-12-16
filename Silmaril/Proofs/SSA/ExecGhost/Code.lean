module

public import Silmaril.SSA.ExecGhost.Code.Defs

/-! # Decision 45 and S12 for guarded SSA graphs with ghost binders -/

public section

namespace SSA.ExecGhost.Proofs

open Nom

variable {𝔸 W Sorts F C G H X : Type} {S : ActSig.{0}} {El : Sorts → Type}
  [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W] {exec : S.Kind → Prop}

theorem forget_attach (k : ThrKind) (v : k.Arg 𝔸) (m : Marks F k) :
    ThrKind.forgetArg 𝔸 F k (attach k v m) = v := by
  cases k <;> rfl

local notation "SigG" => ghostSig 𝔸 S El W
local notation "Tr" => Thread 𝔸 SigG X
local notation "Ann" => Tree (ActSig.R (thrSigF 𝔸 F SigG)) X

private theorem round_layer (b : Block 𝔸 S El W F C G X H)
    (he : Exec exec b.effect) (K : C × G → Ann) (L : C → Tr)
    (R : Tr → Tr → Prop) (rec : ∀ c g, R (Tree.forget (K (c, g))) (L c)) :
    ∃ n, ∀ h, Layer (kinds exec) R n
      (Tree.forget (Tree.bind (b.round h) (Sum.elim Tree.ret K)))
      (Tree.bind (b.erase.round El W) (Sum.elim Tree.ret L)) := by
  induction b with
  | bot =>
    refine ⟨0, fun _ => ?_⟩
    simp only [Block.round, Block.erase, Bare.round, Tree.bot_bind, Tree.forget_bot]
    exact .ready .bot
  | ret x =>
    refine ⟨0, fun _ => ?_⟩
    simp only [Block.round, Block.erase, Bare.round, Tree.ret_bind, Sum.elim_inl, Tree.forget_ret]
    exact .ready (.ret x)
  | act k v next env =>
    refine ⟨0, fun h => ?_⟩
    simp only [Block.round, Block.erase, Bare.round, Tree.bind_node, Tree.ret_bind, Sum.elim_inr]
    erw [Tree.forget_node]
    refine .ready (.node _ _ _ ?_ fun y => rec (next y) (env h y))
    change (kinds exec : (SigG).Kind → Kind) (.inl k) = .run
    simp [kinds, he k rfl]
  | thread k v mark next env =>
    refine ⟨0, fun h => ?_⟩
    simp only [Block.round, Block.erase, Bare.round, Tree.bind_node, Tree.ret_bind, Sum.elim_inr]
    erw [Tree.forget_node]
    simp only [thrSigF.forgetArg]
    erw [forget_attach]
    exact .ready (.node _ _ _ rfl fun y => rec (next y) (env h y))
  | observe s P body ih =>
    obtain ⟨n, hn⟩ := ih (fun k hk => he k (Set.mem_insert_of_mem _ hk))
    refine ⟨n + 1, fun h => ?_⟩
    simp only [Block.round, Block.erase, Tree.bind_node]
    erw [Tree.forget_node]
    exact .observe _ _ _ rfl fun y => hn (h, y)

/-- Erasure holds at every logical environment. The bound on consecutive
observations is derived from the block. Recursion uses the pinned dagger. -/
theorem graph_erases {r : Graph 𝔸 S El W F C G X} (he : Exec exec r.effect) (c : C) (g : G) :
    Erases (kinds exec) (Tree.forget (r.den (c, g))) (r.bare c) := by
  let R (t u : Tr) := ∃ c g, t = Tree.forget (r.den (c, g)) ∧ u = r.bare c
  refine ⟨R, ⟨c, g, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨d, h, rfl, rfl⟩
  have hd : Exec exec (r d).effect := fun k hk => he k (Set.mem_iUnion_of_mem d hk)
  obtain ⟨n, hn⟩ := round_layer (r d) hd r.den r.bare R (fun z v => ⟨z, v, rfl, rfl⟩)
  refine ⟨n, ?_⟩
  unfold Graph.den Graph.bare
  rw [Tree.dagger_fix, Tree.dagger_fix]
  exact hn h

/-- Dropping the observation generator is the exact effect of erasure.
In particular no specification action is removed. -/
theorem erase_effect (b : Block 𝔸 S El W F C G X H) :
    b.erase.effect = b.effect \ {.observe} := by
  induction b with
  | observe _ _ body ih =>
    rw [Block.erase, ih, Block.effect]
    ext a
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    tauto
  | bot | ret _ | act _ _ _ _ | thread _ _ _ _ _ =>
    ext a
    cases a <;> simp [Bare.effect, Block.effect, Block.erase]

theorem erase_attributes (b : Block 𝔸 S El W F C G X H) :
    Real b.erase.effect ∧ (Exec exec b.erase.effect ↔ Exec exec b.effect) := by
  rw [erase_effect]
  simp [Real, Exec]

variable [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 (ghostSig 𝔸 S El W) W} {r : Graph 𝔸 S El W F C G X} {c : C} {g : G} {w : W}

end SSA.ExecGhost.Proofs
