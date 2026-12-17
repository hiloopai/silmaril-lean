module

public import Silmaril.SSA.SignatureRestriction.Institution.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolHolesR.Thms

/-! Relabel the instructions in a family of fillings. The hole types stay fixed. -/

@[expose] public section

namespace SSA.SignatureRestriction.Holes

open Nom Pool

universe u

variable {𝔸 F : Type u} {S U H : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)

/-- Translate each tree, keeping the hole, its argument and its result type. -/
noncomputable def map (r : Fill 𝔸 S F H) : Fill 𝔸 U F H :=
  fun k a => Tree.relabel f hf (r k a)

theorem map_id (r : Fill 𝔸 S F H) : map identityReplies r = r :=
  funext fun k => funext fun a => relabel_id (r k a)

theorem map_comp {V : ActSig.{u}} [∀ k, Nominal 𝔸 (V.Arg k)] [∀ k, Nominal 𝔸 (V.Ret k)]
    {g : ActSig.Hom 𝔸 U V} (hg : g.RetBij) (r : Fill 𝔸 S F H) :
    map (composeReplies hf hg) r = map hg (map hf r) :=
  funext fun k => funext fun a => relabel_comp hf hg (r k a)

variable [DecidableEq 𝔸] [Nominal 𝔸 F]
  [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)] {s : Finset 𝔸} {r : Fill 𝔸 S F H}

theorem supports (hr : Fill.Supports s r) : Fill.Supports s (map hf r) := by
  intro k π hπ a
  rw [map, map, Tree.smul_relabel, hr k π hπ]

end SSA.SignatureRestriction.Holes
