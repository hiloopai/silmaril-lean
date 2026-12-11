module

public import Silmaril.Calculi.ForspTypedCategory.Defs
public import Silmaril.Calculi.ForspTyped.Thms
import Silmaril.Proofs.Calculi.ForspTypedCategory.Erasure
import Silmaril.Proofs.Calculi.ForspTypedCategory.Lexical
import Silmaril.Proofs.Calculi.ForspTypedCategory.Agreement
import Silmaril.Proofs.Calculi.ForspTypedCategory.Quotient

/-! # Typed Forsp functors, lexical closure laws and observations -/

@[expose] public section
namespace Silmaril.Calculi.ForspTypedCategory

open CategoryTheory ForspTyped Forsp.Reference

variable {A B C : Interface}

theorem valid_output {Γ Δ : Ctx} {s t : Shape} (p : Code Γ s Δ t) (h : Valid Γ) : Valid Δ :=
  Proofs.valid_output p h

/-- Construct the target boundary of an existing derivation. -/
def target {Δ : Ctx} {t : Shape} (A : Interface) (p : Code A.ctx A.stack Δ t) : Interface :=
  ⟨Δ, t, valid_output p A.valid⟩

theorem present_id (A : Interface) : present (.skip : A.Program A) = 𝟙 A := rfl

theorem present_comp (p : A.Program B) (q : B.Program C) :
    present (A := A) (B := C) (p.seq q) = present p ≫ present q := rfl

/-- The two projections jointly determine the arrow. -/
theorem arrow_ext (f g : A ⟶ B) (he : f.erase = g.erase) (ha : f.act = g.act) : f = g :=
  Proofs.joint_ext f g he ha

instance : forgetCode.Full where
  map_surjective g := by
    obtain ⟨_, p, rfl⟩ := g
    exact ⟨present p, rfl⟩

instance : functions.Faithful where
  map_injective h := Subtype.ext (congrArg (fun f => f.hom'.toFun) h)

theorem forgetCode_eq (f g : A ⟶ B) : forgetCode.map f = forgetCode.map g ↔ f.act = g.act :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Universal property of the extensional category, for arbitrary target categories. -/
theorem factor_iff {D : Type*} [Category* D] (F : Interface ⥤ D) :
    (∃! G : Extensional ⥤ D, forgetCode ⋙ G = F) ↔ RespectsMeaning F :=
  Proofs.factor_iff F

theorem semantics_apply (f : A ⟶ B) (x : A.Space) : semantics.map f x = f.act x := rfl

universe v

theorem kleisli_apply (m : Type → Type v) [Monad m] [LawfulMonad m]
    (f : A ⟶ B) (x : A.Space) :
    (forgetCode ⋙ kleisli m).map f x = pure (semantics.map f x) := rfl

/-- A faithful return operation suffices to distinguish typed functions. -/
theorem kleisli_faithful (m : Type → Type v) [Monad m] [LawfulMonad m]
    (inj : ∀ X : Type, Function.Injective (pure : X → m X)) : (kleisli m).Faithful where
  map_injective h := Subtype.ext (funext fun x => inj _ (congrFun h x))

/-- Creation curries the stack action and fixes the lexical environment. -/
theorem thunk_apply (f : A ⟶ B) (s : Shape) (ρ : Env A.ctx) (saved : s.Meaning)
    (args : A.stack.Meaning) :
    (semantics.map (Arrow.thunk f s) (ρ, saved)).2.1 args =
      (semantics.map f (ρ, args)).2 := rfl

/-- The quotient respects thunking as well as ordinary composition. -/
theorem thunk_congr (f g : A ⟶ B) (s : Shape) (h : forgetCode.map f = forgetCode.map g) :
    forgetCode.map (Arrow.thunk f s) = forgetCode.map (Arrow.thunk g s) := by
  apply (forgetCode_eq _ _).mpr
  simp only [Arrow.thunk, (forgetCode_eq f g).mp h]

/-- Applying a freshly closed program returns exactly its result stack.
The caller keeps the function binding and its own original history. -/
theorem thunk_invoke (f : A ⟶ B) (name : String) (ok : name ∉ reserved) (x : A.Space) :
    semantics.map (Arrow.thunk f A.stack ≫ invoke A B.stack name ok) x =
      (((fun args => (f.act (x.1, args)).2), x.1), (f.act x).2) := rfl

theorem balanced (f : A ⟶ B) : Partial.Boundary "quote" f.words := Proofs.balanced f

theorem body_eq (f : A ⟶ B) : f.erase = .list f.words := Proofs.body_eq f

theorem comp_words (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).words = f.words ++ g.words := Proofs.comp_words f g

/-- Erasure composes even on arbitrary stores and primitive relations. -/
theorem partial_comp (spec : Forsp.PrimSpec String Int64 Prim World) (f : A ⟶ B) (g : B ⟶ C) :
    Partial.denote rules spec (f ≫ g).erase =
      Partial.seq (Partial.denote rules spec f.erase) (Partial.denote rules spec g.erase) :=
  Proofs.partial_comp spec f g

variable {body : Value} {st : State} {x : A.Space}

/-- On reference inputs the unique possible finite outcome realizes the
functor, including higher-order components. Pair labels may be reassigned. -/
theorem adequacy (f : A ⟶ B) (hb : Relabel f.erase body) (hx : Related A.ctx A.stack x st) :
    ∃ out, Silent st.world out.world ∧ Related B.ctx B.stack (semantics.map f x) out ∧
      ∀ r, Partial.denote rules (Forsp.graph handler) body st r ↔ r = .ok out :=
  Proofs.adequacy f hb hx

/-- Soundness and completeness for ground observations of the executable core. -/
theorem ground_iff (f : A ⟶ B) (hb : Relabel f.erase body) (hx : Related A.ctx A.stack x st)
    (hg : B.stack.Ground) (y : B.stack.Meaning) :
    (semantics.map f x).2 = y ↔ Observes body st B.stack y :=
  Proofs.ground f hb hx hg y

theorem respects_visible (f : A ⟶ B) {y : A.Space} (h : Agree A x y) :
    Agree B (semantics.map f x) (semantics.map f y) := Proofs.respects_visible f h

/-- Equality on visible bindings and the stack already suffices to
preserve ground observations after every compatible typed continuation. -/
theorem continuation_agreement (f g : A ⟶ B) (k : B ⟶ C)
    (h : Agree B (semantics.map f x) (semantics.map g x)) (hx : Related A.ctx A.stack x st)
    (hg : C.stack.Ground) (y : C.stack.Meaning) :
    Observes (f ≫ k).erase st C.stack y ↔ Observes (g ≫ k).erase st C.stack y :=
  Proofs.continuation f g k h hx hg y

/-- For a visibly ground result, identity and the single-name fetches
already separate all differences detectable by typed continuations. -/
theorem visible_iff (f g : A ⟶ B) (hx : Related A.ctx A.stack x st) (hb : VisibleGround B) :
    Agree B (semantics.map f x) (semantics.map g x) ↔ Indistinguishable f g st :=
  Proofs.visible_iff f g hx hb

end Silmaril.Calculi.ForspTypedCategory
