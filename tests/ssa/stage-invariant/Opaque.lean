module

import Silmaril.SSA.KrishnaswamiStageInvariant.Thms

/-! A terminal probe in an opaque reading of Neel Krishnaswami's stage.
See NOTICES/KrishnaswamiSSA. -/

namespace SSA.Vcf4d4394.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt Rd)
open _root_.SSA.Ve2a996fe.SC.Pool (LzSt tkn Env.lazyOf)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (PEHyp TakesPool)
open scoped Pointwise ProdAlg

universe u

variable {𝔸 W Fml Y A A' : Type u} {S : ActSig.{u}} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {τ : A → A'} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop} {own : W → Finset 𝔸}

/-- `NotGiven` supplies a support and a dark run. In particular, the
initial membership test must be supplied separately. -/
theorem opaqueProbe {e : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {O : OLRd M sem E G F c τ Jr} {t n : 𝔸} (hyp : PEHyp M sem own)
    (dark : NotGiven M sem G F c c' τ Jr t e O n) (known : n ∈ e.1.D)
    (order : LeRet M sem e.1.D (Tree.bind (c e.1.x) (Tree.rmap τ)) (c' (τ e.1.x)) e.1.p)
    (stop : StopOk sem (fun _ => ∅) e.1.o) :
    let L := Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F)
    let start := (olStart M sem G F c τ Jr t e.1 O.sn).1
    Start L e.1.D e.1.T t e.1.p e.1.o start.2.2 → Fits sem start.2.1 (L.part start.2.2) →
    ∀ (g f g' g'' : Part 𝔸 W Fml) (σ' σ'' : Cfg 𝔸 S W Fml (Y ⊕ A'))
      (l : MvLbl 𝔸 W Fml (Y ⊕ A')),
      Join g f (L.part O.l.2.2) → RawChain sem O.l.2.1 g σ' g' →
      Move sem σ' g' l σ'' g'' → TakesPool O.PL O.PT l → n ∉ l.given := by
  intro L s start fits g f g' g'' σ' σ'' l part chain move take
  obtain ⟨_, tree, sub, id, tok, outside, run⟩ := dark
  exact Comparison.framedProbe hyp order (Finset.Subset.refl _) start stop fits tree sub id tok
    known outside run part chain move take

end SSA.Vcf4d4394.SC.Pool.Clients
