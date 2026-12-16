module

public import Silmaril.SSA.QuotientIteration.Defs

/-!
# Families of Krishnaswami's typed open-pool classes

These are new operations on the typed quotient of [PoolBisim](../../PoolBisim/Defs.lean).
See the [source notice](../../../../NOTICES/KrishnaswamiSSA/README.md).
-/

@[expose] public section

namespace Silmaril.SSA.QuotientIteration.Typed

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {s : Finset 𝔸} {P : Finset 𝔸 → Set (X × Part 𝔸 W F)}
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W F)} {R : Finset 𝔸 → Set (Z × Part 𝔸 W F)}

/-- A legal start has enough known names for the code and its input.
The resource precondition may depend on both the input and the names. -/
structure Entry (s : Finset 𝔸) (P : Finset 𝔸 → Set (X × Part 𝔸 W F)) where
  names : Finset 𝔸
  input : X
  part : Part 𝔸 W F
  code : s ⊆ names
  known : Supports (↑names : Set 𝔸) input
  legal : (input, part) ∈ P names

/-- A single supported implementation for every legal start. Only the input
selects the tree. The initial resource and names constrain its type. -/
structure Family (M : Machine 𝔸 S W) (sem : F → Set (Part 𝔸 W F)) (s : Finset 𝔸)
    (P : Finset 𝔸 → Set (X × Part 𝔸 W F)) (Q : Finset 𝔸 → Set (Y × Part 𝔸 W F)) where
  tree : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y
  support : FunSupports (↑s : Set 𝔸) (fun x => (tree x).val)
  safe : ∀ e : Entry s P, M.SafeD sem Q (fun _ => ∅) e.names (tree e.input).val e.part

theorem Family.adm (f : Family M sem s P Q) : FsTree.Adm f.tree :=
  ⟨s, f.support⟩

def Family.eval (f : Family M sem s P Q) (e : Entry s P) :
    Quotient (safePoolSetoid M sem Q (fun _ => ∅) e.names e.part) :=
  Quotient.mk _ ⟨f.tree e.input, f.safe e⟩

/-- Identify families exactly when their existing typed classes agree at
every legal start. This excludes arbitrary, potentially incoherent tuples. -/
def classes (M : Machine 𝔸 S W) (sem : F → Set (Part 𝔸 W F)) (s : Finset 𝔸)
    (P : Finset 𝔸 → Set (X × Part 𝔸 W F)) (Q : Finset 𝔸 → Set (Y × Part 𝔸 W F)) :
    Setoid (Family M sem s P Q) :=
  Setoid.ker Family.eval

def Class (M : Machine 𝔸 S W) (sem : F → Set (Part 𝔸 W F)) (s : Finset 𝔸)
    (P : Finset 𝔸 → Set (X × Part 𝔸 W F)) (Q : Finset 𝔸 → Set (Y × Part 𝔸 W F)) :=
  Quotient (classes M sem s P Q)

def Family.proj (f : Family M sem s P Q) : Class M sem s P Q := Quotient.mk _ f

def eval (a : Class M sem s P Q) (e : Entry s P) :
    Quotient (safePoolSetoid M sem Q (fun _ => ∅) e.names e.part) :=
  Quotient.lift (fun f => f.eval e) (fun _ _ h => congrFun h e) a

/-- A round exits on the left or reestablishes the invariant on the right. -/
abbrev Round (Q : Finset 𝔸 → Set (Y × Part 𝔸 W F)) (P : Finset 𝔸 → Set (X × Part 𝔸 W F)) :=
  fun D => sumPost (Q D) (P D)

noncomputable def Family.dagger (f : Family M sem s P (Round Q P)) : Family M sem s P Q where
  tree := FsTree.dagger f.tree
  support := by simpa only [FsTree.dagger_val f.adm] using f.support.dagger
  safe e := by
    rw [FsTree.dagger_val f.adm]
    exact Machine.SafeD.dagger f.support (fun D x p hs hx hp =>
      f.safe ⟨D, x, p, hs, Tree.supports_ret_iff.mp hx, hp⟩) e.code (Tree.supports_ret_iff.mpr e.known) e.legal

noncomputable def Family.seq (f : Family M sem s P Q) (g : Family M sem s Q R) : Family M sem s P R where
  tree x := FsTree.bind (f.tree x) g.tree
  support := by simpa only [FsTree.bind_val _ g.adm, Set.union_self] using f.support.bind g.support
  safe e := by
    rw [FsTree.bind_val _ g.adm]
    exact (f.safe e).bind g.support e.code (fun D x p hs hx hp =>
      g.safe ⟨D, x, p, e.code.trans hs, Tree.supports_ret_iff.mp hx, hp⟩)

def Family.id : Family M sem s P P where
  tree := FsTree.ret
  support := fun π _ x => Tree.smul_ret π x
  safe e := Machine.safeD_ret (Tree.supports_ret_iff.mpr e.known) e.legal

/-- Continue with a typed family on the right. Return an exit unchanged. -/
def Family.resume (k : Family M sem s P Q) : Family M sem s (Round Q P) Q where
  tree := Sum.elim FsTree.ret k.tree
  support := by
    rintro π h (y | x)
    · exact Tree.smul_ret π y
    · exact k.support π h x
  safe := by
    rintro ⟨D, y | x, p, ds, known, legal⟩
    · exact Machine.safeD_ret (Tree.supports_ret_iff.mpr (fun π h => Sum.inl.inj (known π h))) legal
    · exact k.safe ⟨D, x, p, ds, (fun π h => Sum.inr.inj (known π h)), legal⟩

end Silmaril.SSA.QuotientIteration.Typed
