module

public import Silmaril.SSA.KrishnaswamiProtocols.Seg.NomCat.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Elgot.Thms
public import Silmaril.SSA.Krishnaswami.Cat.FreydToIndexed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/ElgotFreyd.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

/-!
# A complete Elgot monad on nominal sets is an Elgot Freyd category
(notes/concurrent/bridge.md 2.1, (B1c))

`ElgotMonad 𝔸` (`Seg/Elgot.lean`) is a Kleisli triple on nominal sets with a class of admissible
Kleisli maps.  Here it is put in the categorical form of `Cat/Freyd.lean`, over the category of
nominal sets (`Seg/NomCat.lean`).

* `ElgotMonad.KHom M A B`: a computation from `A` to `B`: an admissible map `A → M.T B`.
* `ElgotMonad.toFreyd M`: the Freyd category.  `J u = ret ∘ u`; composition is `bind`; the action
  is `(δ, a) ↦ bind (f a) (b ↦ ret (δ, b))`; copairing is `Sum.elim`.
* `ElgotMonad.toElgotFreyd M`: **with the iteration of `M`, an `ElgotFreyd (NomCat 𝔸)`**.  The law
  of strength is not a field of `ElgotMonad`: it follows from naturality and uniformity
  (`dagger_str`).
* `ElgotMonad.toIndexed M`: the indexed Elgot Freyd category, by `ElgotFreyd.toIndexed`.  So the
  semantics of λ_lab and its soundness (`Lab/Sem`, `Lab/Sound`) are there for every complete
  Elgot monad on nominal sets: the trees with a finite support, the segments, the outcomes.

Nothing is asked of `M` but its fields.
-/

@[expose] public section

universe a u v

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Nom

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸] (M : ElgotMonad.{a, u, v} 𝔸)

/-! ## Three facts about `bind` and `dagger`, on plain nominal sets -/

section Plain

variable {D X Y Z : Type u} [Nominal 𝔸 D] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Pairing with a fixed element has a finite support. -/
theorem fsFun_pair (d : D) : FsFun 𝔸 (fun x : X => (d, x)) :=
  FsFun.prodMk (FsFun.const d) FsFun.id

/-- `x ↦ ret (d, x)` is admissible. -/
theorem adm_pair (d : D) : M.Adm (fun x : X => M.ret (d, x)) :=
  M.adm_pure (fsFun_pair d)

/-- The action of a computation beside a parameter is admissible. -/
theorem adm_act {f : X → M.T Y} (hf : M.Adm f) :
    M.Adm (fun p : D × X => M.bind (f p.2) fun y => M.ret (p.1, y)) :=
  M.adm_bind (M.adm_comp hf FsFun.snd)
    (M.adm_pure (FsFun.prodMk (FsFun.comp FsFun.fst FsFun.fst) FsFun.snd))

end Plain

/-! ## The Freyd category -/

/-- A computation from `A` to `B`: an admissible Kleisli map. -/
@[reducible]
def KHom (A B : NomCat.{a, u} 𝔸) : Type (max u v) :=
  {f : A.carrier → M.T B.carrier // M.Adm f}

variable {M}

theorem khom_ext {A B : NomCat.{a, u} 𝔸} {f g : M.KHom A B} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (funext h)

variable (M)

variable {A B C Δ : NomCat.{a, u} 𝔸}

/-- An equivariant function as a computation. -/
def kJ (u : A ⟶ B) : M.KHom A B :=
  ⟨fun x => M.ret (u.toFun x), M.adm_pure (FsFun.of_equivariant fun π x => (u.smul' π x).symm)⟩

/-- Sequencing. -/
def kcomp (f : M.KHom A B) (g : M.KHom B C) : M.KHom A C :=
  ⟨fun x => M.bind (f.1 x) g.1, M.adm_bind' f.2 g.2⟩

/-- A computation beside a parameter. -/
def kact (Δ : NomCat.{a, u} 𝔸) (f : M.KHom A B) : M.KHom (Δ ⊗ A) (Δ ⊗ B) :=
  ⟨fun p : Δ.carrier × A.carrier =>
      (M.bind (f.1 p.2) fun y => M.ret ((p.1, y) : Δ.carrier × B.carrier) :
        M.T (Δ.carrier × B.carrier)),
    M.adm_act (D := Δ.carrier) f.2⟩

open Distributive in
/-- Copairing. -/
def kcopair (f : M.KHom A C) (g : M.KHom B C) : M.KHom (A ⊕ₒ B) C :=
  ⟨(Sum.elim f.1 g.1 : A.carrier ⊕ B.carrier → M.T C.carrier), M.adm_elim f.2 g.2⟩

open Distributive in
/-- Iteration. -/
def kdagger (f : M.KHom A (B ⊕ₒ A)) : M.KHom A B :=
  ⟨M.dagger (X := A.carrier) (Y := B.carrier) f.1,
    M.adm_dagger (X := A.carrier) (Y := B.carrier) f.2⟩

end ElgotMonad

end SSA
