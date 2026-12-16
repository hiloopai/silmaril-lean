module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolEnv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolEnv.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- The pool of one thread that is safe, knowing some of the names known, is good, where it fits:
for a run token, or none, by which the thread may stop as it does. -/
theorem good_one_of_safeDRev {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₀ D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p g : Part 𝔸 W Fml}
    (h : M.SafeDRev sem (fun _ => Set.univ) Sp s₀ c p) (hsD : s₀ ⊆ D) {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {o : Option Fml} (hSp : StopOk sem Sp o) (hF : Fits sem (Cfg.one T t c p o) g) :
    GoodRev M sem D (Cfg.one T t c p o) g :=
  proof_good_one_of_safeDRev h hsD hSp hF

/-- The pool of one thread that is safe and does not stop is good, where it fits. -/
theorem SafeRetRev.good_one {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p g : Part 𝔸 W Fml}
    (h : SafeRetRev M sem D c p) {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    (hF : Fits sem (Cfg.one T t c p o) g) : GoodRev M sem D (Cfg.one T t c p o) g :=
  SafeRetRev.proof_good_one h hF

section Along

variable {E : Env 𝔸 W Fml X}

theorem EStep.goodRev {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EStep M sem part s s')
    (hG : GoodRev M sem s.1 s.2.1 (part s.2.2)) : GoodRev M sem s'.1 s'.2.1 (part s'.2.2) :=
  EStep.proof_goodRev h hG

theorem EMove.goodRev {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q → Prop}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EMove sem part mv s s')
    (hG : GoodRev M sem s.1 s.2.1 (part s.2.2)) : GoodRev M sem s'.1 s'.2.1 (part s'.2.2) :=
  EMove.proof_goodRev h hG

/-- **Lemma 0, beside an environment.**  A run of a good pool comes to a good pool. -/
theorem GoodRev.reach {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).Reach s s')
    (hG : GoodRev M sem s.1 s.2.1 (E.part s.2.2)) : GoodRev M sem s'.1 s'.2.1 (E.part s'.2.2) :=
  GoodRev.proof_reach h hG

end Along

end Pool

end SSA
