module

public import Silmaril.SSA.SeparationComparison.Havoc.Defs
import Silmaril.Proofs.SSA.SeparationComparison.Havoc

/-! General havoc rules along moving frames. These Silmaril proofs extend
Neel Krishnaswami's *ssa-v2* (A5). See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison
open Nom SepAlg Machine

variable {A W : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  {M : Machine A S W} {T : Type} {V : T → Type} [∀ t, Nominal A (V t)]
  {t : T} {Q : Fam A (V t) W} {a : (ghostSig A S V W).Act}
  {n : Finset A} {h : W}

variable {X : Type} [Nominal A X] {k : (ghostSig A S V W).R a → Tree (ghostSig A S V W).R X}
  {p r : W} {u : V t}

/-- A local step that releases no room crosses a possibly blocking inhale. -/
theorem inhale_exchange (i : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (loc : (M.withGhostT V).LocalAct a) (nr : NoRelease (M.withGhostT V) a)
    (ha : supp a ⊆ n) (hq : supp Q ⊆ n) (hh : supp h ⊆ n)
    (ok : (M.withGhostT V).step a h ≠ none) :
    (M.withGhostT V).AgreeNom n
      (two (inhA S t Q) a (fun _ x => x)) (two a (inhA S t Q) (fun x _ => x)) h :=
  Proofs.inhale_exchange i w1 loc nr ha hq hh ok

/-- Exchange one havoc with a separate local nonblocking action that releases no room. -/
theorem commute_havoc (e : M.Equivariant) (i : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (loc : (M.withGhostT V).LocalAct a) (nr : NoRelease (M.withGhostT V) a)
    (nb : ∀ v O, (M.withGhostT V).step a v = some O → O.Nonempty)
    (ha : supp a ⊆ n) (hq : supp Q ⊆ n) (hh : supp h ⊆ n) (hk : FunSupports (↑n : Set A) k)
    (hd : Q.Determinate) (j : Join r p h) (hp : p ∈ Q.sat u)
    (ok : (M.withGhostT V).step a r ≠ none) :
    (M.withGhostT V).AgreeNom n
      ((exhaleT S t Q).bind fun _ => (inhaleT S t Q).bind fun _ => (Tree.op a).bind k)
      ((Tree.op a).bind fun x => (exhaleT S t Q).bind fun _ => (inhaleT S t Q).bind fun _ => k x) h :=
  Proofs.commute_havoc e i w1 loc nr nb ha hq hh hk hd j hp ok

/-- A second havoc absorbs the first across a separate local action, even a free. -/
theorem havoc_past (e : M.Equivariant) (i : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (w2 : NomSepAlg.W2 A W) (loc : (M.withGhostT V).LocalAct a)
    (nb : ∀ v O, (M.withGhostT V).step a v = some O → O.Nonempty)
    (ha : supp a ⊆ n) (hq : supp Q ⊆ n) (hh : supp h ⊆ n) (hk : FunSupports (↑n : Set A) k)
    (hd : Q.Determinate) (j : Join r p h) (hp : p ∈ Q.sat u)
    (ok : (M.withGhostT V).step a r ≠ none) :
    (M.withGhostT V).AgreeNom n
      ((exhaleT S t Q).bind fun _ => (inhaleT S t Q).bind fun _ =>
        (Tree.op a).bind fun x => (exhaleT S t Q).bind fun _ => (inhaleT S t Q).bind fun _ => k x)
      ((Tree.op a).bind fun x => (exhaleT S t Q).bind fun _ => (inhaleT S t Q).bind fun _ => k x) h :=
  Proofs.havoc_past e i w1 w2 loc nb ha hq hh hk hd j hp ok

end SSA.SeparationComparison
