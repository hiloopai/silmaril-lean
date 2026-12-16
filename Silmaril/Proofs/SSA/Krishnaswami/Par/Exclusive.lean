module

public import Silmaril.SSA.Krishnaswami.Run.Defs.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Known.lean and lean/SSA/Par/Lock.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Adjoining an exclusive component to a separation algebra

These are the common field proofs of `knownAlg` and `lockAlg` from the source,
factored over the empty value of the second component.
-/

public section

namespace SSA.Proofs.Exclusive

open SepAlg Nom

variable {W F : Type*}

/-- At least one of the two parts has an empty second component. -/
abbrev joins [SepAlg W] (e : F) (x y z : W × F) : Prop :=
  Join x.1 y.1 z.1 ∧ ((x.2 = e ∧ z.2 = y.2) ∨ (y.2 = e ∧ z.2 = x.2))

theorem assoc [SepAlg W] (e : F) :
    ∀ {a b c ab abc : W × F}, joins e a b ab → joins e ab c abc →
      ∃ bc, joins e b c bc ∧ joins e a bc abc := by
  rintro ⟨a, fa⟩ ⟨b, fb⟩ ⟨c, fc⟩ ⟨ab, fab⟩ ⟨abc, fabc⟩ ⟨h1, hf1⟩ ⟨h2, hf2⟩
  obtain ⟨bc, hbc, habc⟩ := join_assoc h1 h2
  dsimp only at hf1 hf2
  rcases hf1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(bc, fabc), ⟨hbc, Or.inl ⟨rfl, rfl⟩⟩, ⟨habc, Or.inl ⟨rfl, rfl⟩⟩⟩
  · exact ⟨(bc, fabc), ⟨hbc, Or.inr ⟨rfl, rfl⟩⟩, ⟨habc, Or.inl ⟨rfl, rfl⟩⟩⟩
  · exact ⟨(bc, fabc), ⟨hbc, Or.inl ⟨rfl, rfl⟩⟩, ⟨habc, Or.inl ⟨rfl, rfl⟩⟩⟩
  · exact ⟨(bc, _), ⟨hbc, Or.inl ⟨rfl, rfl⟩⟩, ⟨habc, Or.inr ⟨rfl, rfl⟩⟩⟩

theorem func [SepAlg W] (e : F) :
    ∀ {h g w w' : W × F}, joins e h g w → joins e h g w' → w = w' := by
  rintro ⟨h, fh⟩ ⟨g, fg⟩ ⟨w, fw⟩ ⟨w', fw'⟩ ⟨h1, hf1⟩ ⟨h2, hf2⟩
  obtain rfl := join_func h1 h2
  dsimp only at hf1 hf2
  rcases hf1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf2 with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp_all

theorem cancel [SepAlg W] (e : F) :
    ∀ {h h' g w : W × F}, joins e h g w → joins e h' g w → h = h' := by
  rintro ⟨h, fh⟩ ⟨h', fh'⟩ ⟨g, fg⟩ ⟨w, fw⟩ ⟨h1, hf1⟩ ⟨h2, hf2⟩
  obtain rfl := join_cancel h1 h2
  dsimp only at hf1 hf2
  rcases hf1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf2 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp_all

theorem equivariant {𝔸 : Type*} [NomSepAlg 𝔸 W] [MulAction (FinPerm 𝔸) F]
    (e : F) (π : FinPerm 𝔸) (he : π • e = e) :
    ∀ {h g w : W × F}, joins e h g w → joins e (π • h) (π • g) (π • w) := by
  rintro ⟨h, fh⟩ ⟨g, fg⟩ ⟨w, fw⟩ ⟨h1, hf⟩
  refine ⟨NomSepAlg.join_smul π h1, ?_⟩
  dsimp only at hf
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨he, rfl⟩
  · exact Or.inr ⟨he, rfl⟩

end SSA.Proofs.Exclusive
