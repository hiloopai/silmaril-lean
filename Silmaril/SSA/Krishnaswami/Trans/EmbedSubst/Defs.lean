module

public import Silmaril.SSA.Krishnaswami.Trans.Embed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/EmbedSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The embeddings commute with renaming and substitution

Syntactic facts about the embeddings of `SSA/Trans/Embed.lean`, for use in proofs about `E` and
the label fragment inside EEC† (for example proofs.md §7.7, where `C` is defined through
renamings and substitutions of regions).

* `Ren.emb`, `Subst.emb`: a renaming, or a pure substitution, of contexts of data types as a
  renaming, or a substitution, of EEC†.
* `Tm.toVal_ren`, `Tm.E_ren`, `LTm.toCmp_ren`: the embeddings commute with renaming.
* `Tm.toVal_subst`, `LTm.toCmp_subst`: the embeddings of values, label terms and regions commute
  with substitution of values.
* `LTm.toCmp_ssubst`: the embedding of label terms and regions commutes with substitution for
  the stoup.

There is no `E_subst`: `E⟦[σ]a⟧` and `[σ]E⟦a⟧` are different terms of EEC† (at a variable `x` the
first is `E⟦σ(x)⟧` and the second is `F σ(x)`), equal only in the equational theory.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open EEC (ofTy ofCtx ofLTy ofCTy)

/-! ## Renamings -/

/-- A renaming of contexts of data types as a renaming of EEC†. -/
def Ren.emb : {Γ Δ : Ctx S} → Ren Γ Δ → EEC.Ren (ofCtx Γ) (ofCtx Δ)
  | [], _, _ => fun _ x => nomatch x
  | A :: Γ, _, ρ => fun B (x : EEC.Var (ofTy A :: ofCtx Γ) B) =>
      match x with
      | .z => (ρ .z).emb
      | .s y => Ren.emb (fun _ z => ρ (.s z)) y

/-! ## Substitutions -/

/-- A pure substitution of contexts of data types as a substitution of EEC†. -/
def Subst.emb : {Γ Δ : Ctx S} → Subst Γ Δ → EEC.Subst (ofCtx Γ) (ofCtx Δ)
  | [], _, _ => fun _ x => nomatch x
  | A :: Γ, _, σ => fun B (x : EEC.Var (ofTy A :: ofCtx Γ) B) =>
      match x with
      | .z => (σ .z).toVal
      | .s y => Subst.emb (fun _ z => σ (.s z)) y

end SSA
