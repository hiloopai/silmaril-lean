module

public import Silmaril.SSA.ResumptionModel.Bound.Defs
import Silmaril.Proofs.SSA.ResumptionModel.Bound

public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u
variable {K J A B D : Type*}

theorem bounded_iff (s : Set A) : Bounded K s ↔ Nonempty (s ↪ K) :=
  Proofs.bounded_iff s

theorem bounded_nat (s : Set A) : Bounded ℕ s ↔ s.Countable :=
  Proofs.bounded_nat s

theorem bounded_mono {s : Set A} (h : Bounded K s) (j : K ↪ J) : Bounded J s :=
  Proofs.bounded_mono h j

theorem bounded_map (f : A → B) {o : Seg.Obs D A} (h : Bounded K o.ex) :
    Bounded K (o.map f).ex :=
  Proofs.bounded_map f h

theorem bounded_bind (o : Seg.Obs D A) (f : A → Seg.Obs D B)
    (ho : Bounded K o.ex) (hf : ∀ x, Bounded K (f x).ex) :
    Bounded (K × K) (o.bind f).ex :=
  Proofs.bounded_bind o f ho hf

theorem bounded_dagger (lab : D → A → Prop) (f : A → Seg.Obs D (B ⊕ A))
    (hf : ∀ x, Bounded K (f x).ex) (x : A) :
    Bounded (List K) (Seg.Obs.dagger lab f x).ex :=
  Proofs.bounded_dagger lab f hf x

variable {𝔸 Fml X Y P L : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 P] [Nominal 𝔸 L]

theorem bounded_nbind {f : X → P → Seg.NObs 𝔸 P L Y} {s : Finset 𝔸} (hs : Seg.NSupp s f)
    (hf : ∀ x p, Bounded K (f x p).ex) (o : P → Seg.NObs 𝔸 P L X)
    (p : P) (ho : Bounded K (o p).ex) : Bounded (K × K) (Seg.nbind o f p).ex :=
  Proofs.bounded_nbind hs hf o p ho

theorem bounded_ndagger (δ : Seg.DeadAt 𝔸 P L) {f : X → P → Seg.NObs 𝔸 P L (Y ⊕ X)}
    {s : Finset 𝔸} (hs : Seg.NSupp s f) (hf : ∀ x p, Bounded K (f x p).ex) (x : X) (p : P) :
    Bounded (List K) (Seg.ndagger δ f x p).ex :=
  Proofs.bounded_ndagger δ hs hf x p

variable {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {W : Type u} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}

theorem exit_path {E : Env 𝔸 W} {H B' N : Finset 𝔸} {t : Tree S.R X} {x : X}
    {w w' : W} {q q' : E.Q} (h : M.AExits E H t w q B' N x w' q') :
    ∃ p, Sum.inl x ∈ t.val p :=
  Proofs.exit_path h

theorem bounded_segFam (M : Machine 𝔸 S W) (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q]
    (G : Finset 𝔸) (t : FsTree 𝔸 S X) (p : W × E.FsQ) :
    Bounded (ExitCode 𝔸 S (W × E.FsQ)) (M.segFam E G t p).ex :=
  Proofs.bounded_segFam M E G t p

theorem bounded_out (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (q : Classes hE hI hW Fml X) (i : Test 𝔸 W) :
    Bounded (ExitCode 𝔸 S (W × i.env.FsQ)) (out hE hI hW q i).ex :=
  Proofs.bounded_out hE hI hW q i

end Silmaril.SSA.ResumptionModel
