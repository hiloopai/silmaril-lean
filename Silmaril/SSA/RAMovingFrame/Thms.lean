module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Frozen
import Silmaril.Proofs.SSA.RAMovingFrame.Nominal
import Silmaril.Proofs.SSA.RAMovingFrame.Fixed

/-!
# Refinement with changing frames and iteration

New results for Neel Krishnaswami's *ssa-v2*, §9.5. See [README.md](README.md).
-/

public section

universe u

namespace Silmaril.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA
open scoped Pointwise

variable {A V X Y : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X] [Nominal A Y]
  {c d : Tree (raSig A V).R X} {h : WStore A V} {s : Finset A}

/-- Restrict the quantification over all environments to the nominal ones. -/
theorem along_nominal (ref : (raW A V).RefAlong c d h) : (raW A V).RefNom s c d h :=
  ⟨fun E _ D q _ _ _ => ref.exits E D q, fun E _ D q _ _ _ => ref.covers E D q,
    fun E _ D q _ _ _ => ref.divAt E D q, fun E _ D q _ _ _ => ref.infs E D q⟩

/-- Freeze any compatible frame and recover exact nominal outcomes and may-divergence. -/
theorem nominal_refines (hc : Supports (↑s : Set A) c)
    (hd : Supports (↑s : Set A) d) (safe : ¬ (raW A V).Faults c h)
    (ref : (raW A V).RefNom s c d h) : (raW A V).Refines c d {h} :=
  Proofs.SSA.RAMovingFrame.nominal_refines hc hd safe ref

/-- The unrestricted moving-frame order implies fixed-frame refinement of safe threads. -/
theorem along_refines (hc : Supports (↑s : Set A) c) (hd : Supports (↑s : Set A) d)
    (safe : ¬ (raW A V).Faults c h) (ref : (raW A V).RefAlong c d h) :
    (raW A V).Refines c d {h} :=
  nominal_refines hc hd safe (along_nominal ref)

/-- Erase frame changes from a nonfaulting thread's exit, including the exact private names. -/
theorem project_exit {E : Env A (WStore A V)} {q q' : E.Q} {D B N : Finset A} {x : X}
    {k : WStore A V} (e : (raW A V).AExits E D c h q B N x k q')
    (safe : ¬ (raW A V).Faults c h) : (raW A V).Exits c h B x k :=
  Proofs.SSA.RAMovingFrame.project_exit e safe

/-- Continuations need only refine on the ordinary unframed exits of the implementation. -/
theorem nominal_bind {f g : X → Tree (raSig A V).R Y}
    (hc : Supports (↑s : Set A) c) (hd : Supports (↑s : Set A) d) (hh : supp h ⊆ s)
    (hf : FunSupports (↑s : Set A) f) (hg : FunSupports (↑s : Set A) g)
    (safe : ¬ (raW A V).Faults c h) (ref : (raW A V).RefNom s c d h)
    (next : ∀ B x k, (raW A V).Exits c h B x k →
      (raW A V).RefNom (s ∪ supp x ∪ supp k) (f x) (g x) k) :
    (raW A V).RefNom s (Tree.bind c f) (Tree.bind d g) h :=
  Proofs.SSA.RAMovingFrame.nominal_bind hc hd hh hf hg safe ref next

/-- One-way refinement of possibly infinite loops. Only unframed back edges must restore I. -/
theorem nominal_dagger {b b' : X → Tree (raSig A V).R (Y ⊕ X)}
    (hb : FunSupports (↑s : Set A) b) (hb' : FunSupports (↑s : Set A) b')
    (I : X → WStore A V → Prop)
    (safe : ∀ x k, I x k → ¬ (raW A V).Faults (b x) k)
    (back : ∀ x k B z l, I x k → (raW A V).Exits (b x) k B (.inr z) l → I z l)
    (body : ∀ x k, I x k → (raW A V).RefNom (s ∪ supp x ∪ supp k) (b x) (b' x) k)
    {x : X} (hi : I x h) :
    (raW A V).RefNom (s ∪ supp x ∪ supp h) (Tree.dagger b x) (Tree.dagger b' x) h :=
  Proofs.SSA.RAMovingFrame.nominal_dagger hb hb' I safe back body hi

/-- The ordinary RA machine has no blocking actions, so refinement preserves total triples. -/
theorem refines_total {P : Set (WStore A V)} {Q : Set (X × WStore A V)}
    (ref : (raW A V).Refines c d P) (tr : (raW A V).TripleTotal d P Q) :
    (raW A V).TripleTotal c P Q :=
  Proofs.SSA.RAMovingFrame.refines_total ref tr

section Fixed

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {c c' : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)}
  {sc sc' sQ sQI : Finset 𝔸}

/-- One-way fixed-frame loop rule under a triple for the specification body. -/
theorem refines_dagger (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hcs' : FunSupports (↑sc' : Set 𝔸) c')
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c' x) {h | (x, h) ∈ I} (sumPost Q I))
    (hcc : ∀ x, M.Refines (c x) (c' x) {h | (x, h) ∈ I}) (x : X) :
    M.Refines (Tree.dagger c x) (Tree.dagger c' x) {h | (x, h) ∈ I} :=
  Proofs.SSA.RAMovingFrame.refines_dagger hE hI hcs hcs' hQ hQI hc hcc x

end Fixed

end Silmaril.SSA.RAMovingFrame
