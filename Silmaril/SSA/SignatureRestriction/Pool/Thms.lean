module

public import Silmaril.SSA.SignatureRestriction.Pool.Defs
import Silmaril.Proofs.SSA.SignatureRestriction.Pool

/-! Exact steps of the open pool, including the names made and learnt. -/

public section

namespace SSA.SignatureRestriction

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {𝔸 W F X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] {S U : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 U W} {sem : F → Set (Part 𝔸 W F)}

variable {σ δ : Cfg 𝔸 S W F X} {τ : Cfg 𝔸 U W F X} {t : 𝔸}
  {c : Tree (thrSigF 𝔸 F S).R X} {p g z : Part 𝔸 W F} {B N : Finset 𝔸}

include hf in
theorem supp_reply (k : S.Kind) (b : U.Ret (f.kind k)) (w : W) :
    supp (𝔸 := 𝔸) (f.ret k b, w) = supp (b, w) :=
  Proofs.supp_reply hf k b w

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F] in
theorem lookup (h : σ.pool.val t = some (c, p)) :
    (pool hf σ).pool.val t = some (Tree.relabel f hf c, p) :=
  Proofs.lookup hf h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F] in
theorem lookup_back {d : Tree (thrSigF 𝔸 F U).R X}
    (h : (pool hf σ).pool.val t = some (d, p)) :
    ∃ c, σ.pool.val t = some (c, p) ∧ Tree.relabel f hf c = d :=
  Proofs.lookup_back hf h

theorem pool_one (T : Tbl 𝔸 W F) (t : 𝔸) (c : Tree (thrSigF 𝔸 F S).R X)
    (p : Part 𝔸 W F) (o : Option F) :
    pool hf (Cfg.one T t c p o) = Cfg.one T t (Tree.relabel f hf c) p o :=
  Proofs.pool_one hf T t c p o

theorem fitsAt_iff : FitsAt sem (pool hf σ) g z ↔ FitsAt sem σ g z :=
  Proofs.fitsAt_iff hf

theorem fits_iff : Fits sem (pool hf σ) g ↔ Fits sem σ g :=
  Proofs.fits_iff hf

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F] in
theorem atBot_iff : (pool hf σ).AtBot ↔ σ.AtBot :=
  Proofs.atBot_iff hf

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F] in
/-- An empty live pool reflects equality, even if the action map merges opcodes. -/
theorem empty_inj (he : σ.pool.dom = ∅) (h : pool hf σ = pool hf δ) : σ = δ :=
  Proofs.empty_inj hf he h

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] in
theorem base_back {k : U.Kind} {v : U.Arg k}
    {κ : U.Ret k → Tree (thrSigF 𝔸 F U).R X}
    (he : Tree.relabel f hf c = Tree.node ⟨.inl k, v⟩ κ) :
    ∃ (l : S.Kind) (a : S.Arg l) (η : S.Ret l → Tree (thrSigF 𝔸 F S).R X),
      c = Tree.node ⟨.inl l, a⟩ η :=
  Proofs.base_back hf he

theorem step (hs : Step (M.restrict f) sem σ g t B N δ) :
    Step M sem (pool hf σ) g t B N (pool hf δ) :=
  Proofs.step hf hs

theorem step_back (hs : Step M sem (pool hf σ) g t B N τ) :
    ∃ δ, Step (M.restrict f) sem σ g t B N δ ∧ pool hf δ = τ :=
  Proofs.step_back hf hs

theorem move {l : MvLbl 𝔸 W F X} (h : Move sem σ g l δ p) :
    Move sem (pool hf σ) g l (pool hf δ) p :=
  Proofs.move hf h

theorem move_back {l : MvLbl 𝔸 W F X} (h : Move sem (pool hf σ) g l τ p) :
    ∃ δ, Move sem σ g l δ p ∧ pool hf δ = τ :=
  Proofs.move_back hf h

theorem fault_iff : Fault M sem (pool hf σ) g ↔ Fault (M.restrict f) sem σ g :=
  Proofs.fault_iff hf

end SSA.SignatureRestriction
