module

public import Silmaril.SSA.ContextsComparison.Observed.Thms

/-!
# Choosing obligations in Neel Krishnaswami's safe programs with holes

Both contracts use the original `regTy` and both tests use `Pool.Fill.CtxEq`.
See `NOTICES/KrishnaswamiSSA` for the source revision and attribution.
-/

@[expose] public section

namespace SSA.ContextsComparison.Reindex

open Nom Ref SepAlg SSA.Std Observed
open scoped ProdAlg

section Prefix

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Model A S W} {T : ThrModel I} {G : Ctx S} {B : S.Ty} {l : S.LTy}

/-- Bind a region exit `z` and call the pinned hole at the extended
environment. The code chooses the token from the result alone. -/
noncomputable def tail (c : CTm T G (.arr B) .reg) (γ : I.env G) (o : I.ty B → Obs)
    (r : Pool.Fill A I.sig T.Fml (regHoles I (B :: G) l)) : T.Tr (I.lab l) :=
  Tree.bind (c.den γ) fun z => r .unit ((γ, z), o z)

/-- On each specified exit of the prefix, split off an admissible hole
input. The split may depend on the part, but the token is fixed by the
result. Every framed return must satisfy the surrounding label. -/
def TailPre (K : LTyR T.parts (B :: G) l) (P : CAssn T (B :: G)) (J : LTyR T.parts G (.arr B))
    (L : LTyR T.parts G l) (γ : I.env G) (o : Obs) (token : I.ty B → Obs) : Prop :=
  ∀ z p, (z, p) ∈ postD J γ o → ∃ x f, Join x f p ∧ (x, token z) ∈ P.sat (γ, z) ∧
    ∀ E, Machine.framePostD (fun _ => postD K (γ, z) (token z)) f E ⊆ postD L γ o

end Prefix

variable {A : Type} [DecidableEq A] [Infinite A] {G : Ctx sig} {k : sig.LTy}

/-- An equivariant way of choosing a call's obligation from its arguments
and one heap value. The address is determined by the hole environment. -/
structure Selector (A : Type) [DecidableEq A] [Infinite A] (G : Ctx sig) where
  addr : (model A).env G → A
  token : (model A).env G → Obs → Val A → Obs
  addr_perm : ∀ (π : FinPerm A) γ, addr (π • γ) = π • addr γ
  token_perm : ∀ (π : FinPerm A) γ o v, token (π • γ) o (π • v) = token γ o v

/-- Every permitted call at `L, U` owns the cell and can call `K, P`
on the same part. All allowed returns at the selected obligation must
satisfy the caller's postcondition. This involves no program equivalence. -/
def Accepts (b : Selector A G) (K : LTyR (thr A).parts G k) (P : CAssn (thr A) G)
    (L : LTyR (thr A).parts G k) (U : CAssn (thr A) G) : Prop :=
  ∀ γ p o, (p, o) ∈ U.sat γ → ∃ v, p.1.val (b.addr γ) = some v ∧
    (p, b.token γ o v) ∈ P.sat γ ∧ postD K γ (b.token γ o v) ⊆ postD L γ o

/-- Insert an owned read at each invocation of the hole. -/
noncomputable def adapt (b : Selector A G) (r : RegionFill A G k) : RegionFill A G k :=
  fun _ z => readCall (b.addr z.1) z.1 (b.token z.1 z.2) r

/-- Both heaps are admitted at `Obs.none`. The context can retain
its obligation whichever cell the inhale delivers. -/
noncomputable def cells : CAssn T Δ := liftA T ((cell 0).or (cell 1))

/-- Pass an obligation only on one. -/
def recover : Selector ℤ Δ where
  addr γ := γ.1.2
  token _ _ := obligation
  addr_perm _ _ := rfl
  token_perm _ _ _ v := by cases v <;> rfl

/-- The call for `cells` never takes an obligation. -/
def retain : Selector ℤ Δ where
  addr γ := γ.1.2
  token _ _ _ := Obs.none
  addr_perm _ _ := rfl
  token_perm _ _ _ _ := rfl

end SSA.ContextsComparison.Reindex
