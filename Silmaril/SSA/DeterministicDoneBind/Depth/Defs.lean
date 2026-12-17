module

public import Silmaril.SSA.Krishnaswami.Tree.Elim.Thms

/-! Independent proof for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14 (H7)
at `eeb02c8ddbaf9f1044e4d16e05d08fde39321044`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.DoneBind

/-- Truncate a tree by counting every action node, including base actions.
At zero even a return is replaced by bottom. -/
@[expose] noncomputable def takeActions {Act : Type u} {R : Act → Type u} {X : Type u} :
    ℕ → Tree R X → Tree R X
  | 0, _ => ⊥
  | n + 1, a => a.elim Tree.ret (fun s k => Tree.node s fun r => takeActions n (k r)) ⊥

end SSA.Pool.DoneBind
