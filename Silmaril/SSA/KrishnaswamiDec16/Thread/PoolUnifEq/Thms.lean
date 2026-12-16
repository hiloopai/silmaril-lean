module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnif2.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqUnif.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolUnifEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnifEq.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The rule `fix-unif` for the equality of pools (notes/concurrent/equations.md 4.6)

`EqSem.UnifOn P E` (`Conc/EqUnif`) is what the rule `fix-unif` asks of an equality of thread trees,
for the maps `τ` of the states of the loops with `P`; `EqSem.Unif E` is the case of every map.  The equality of pools has it
for the maps that keep the names of the states of the invariant (`Pool.KeepsNames`, `PoolUnif2`).

* `EqSem.pool_unifN`: **the equality of pools has `EqSem.UnifN`** (`Conc/EqUnif.lean`), which is
  `EqSem.UnifOn` at `Pool.KeepsNames`: what the rule asks for the maps `τ` that keep the names of
  the states of the invariant of the first loop.
* `CEqLab.fixUnif_pool`: so the rule `fix-unif` for names (`CEqLab.fixUnifN`, `Conc/EqUnif.lean`)
  holds of the equality of pools, for a pure `h` that keeps the names of `M` (`CTm.KeepsNames`,
  `Conc/TermPure.lean`).
* `CTm.keepsNames_of_leftInverse`: a pure `h` with a pure left inverse, a label term `κ` with
  `h ; κ = id`, keeps the names of every `M`.  `CTm.keepsNames_of_part`: so does every `h`, of an `M`
  whose parts have the names of their exits.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- **The equality of pools has what `fix-unif` asks, for the maps that keep the names of the states
of the invariant.**  It is `Pool.Equiv.unif` at the machine of threads of the model. -/
theorem EqSemD16.pool_unifN (T : ThrModelD16 I) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    (EqSemD16.pool T hE hI hW1 hL).UnifN :=
  EqSemD16.proof_pool_unifN T hE hI hW1 hL

/-! ### The condition on the label term of the rule -/

section Rules

variable {Γ : Ctx S} {l k m m' : S.LTy}

/-- A label term keeps the names of an `M` whose parts have the names of their exits. -/
theorem CTmD16.keepsNames_of_part {h : CTmD16 T Γ m' (.lab m)} {M : LTyRD16 T.parts Γ m}
    (hM : ∀ (γ : I.env Γ) (e : I.lab m), ∀ q ∈ M.at γ e,
      supp (𝔸 := 𝔸) e ⊆ supp γ ∪ supp q.1) :
    h.KeepsNames M :=
  CTmD16.proof_keepsNames_of_part hM

/-- A pure label term with a pure left inverse keeps the names of every `M`. -/
theorem CTmD16.keepsNames_of_leftInverse {h : CTmD16 T Γ m' (.lab m)} {κ : CTmD16 T Γ m (.lab m')}
    (hκ : κ.Pure) (hinv : ∀ (γ : I.env Γ) (e : I.lab m), (h.ssubst κ).den γ e = Tree.ret e)
    (M : LTyRD16 T.parts Γ m) : h.KeepsNames M :=
  CTmD16.proof_keepsNames_of_leftInverse hκ hinv M

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- **The rule `fix-unif` holds of the equality of pools**, for a pure `h` that keeps the names of
`M`. -/
theorem CEqLabD16.fixUnif_pool (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    {L : LTyRD16 T.parts Γ l} {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts Γ m}
    {M' : LTyRD16 T.parts Γ m'} {s : CTmD16 T Γ l (.lab k)} {h : CTmD16 T Γ m' (.lab m)}
    {t : CTmD16 T Γ (.prod k m) (.lab m)} {t' : CTmD16 T Γ (.prod k m') (.lab m')} (hp : h.Pure)
    (hk : h.KeepsNames M) (hs : CValidLabD16 L s K) (ht : CValidLabD16 (.prod K M) t M)
    (ht' : CValidLabD16 (.prod K M') t' M') (hh : CValidLabD16 M' h M)
    (he : CEqLabD16 (EqSemD16.pool T hE hI hW1 hL) (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLabD16 (EqSemD16.pool T hE hI hW1 hL) L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLabD16.fixUnifN hE hW1 (EqSemD16.pool_unifN T hE hI hW1 hL) hp hk hs ht ht' hh he

end Rules

end Ref

end SSA
