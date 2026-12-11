module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Library
public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Operations
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Ground.Client.Programs
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Ground.Client.Transport
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Ground.Client.Shape

/-! # Constructor, tag and guarded pattern elaboration for finite plans -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
open Core Adapter
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
  {P : Plan heads} {L : Labels G heads} {F : Fields P L} {D J : TypeModel}
  (same : Agrees H.old J D) (h : L.Realizes D) (r : F.group.Realizes J)
  (k : P.header.Index) (c : F.group.Tag k) {K W : Fragment} {M : @Model D K} {N : @Model J W}
  (f : Includes M (indexed h k c)) (g : Includes N (regular r k c))
  {d : Nat} {Γ : Context D J d}

theorem make_eval {s : Focus D 0} (i : Includes M s) {δ : Ctx 0 d} (ρ : @Env _ _ D Fin.elim0 δ)
    (z : Constructor M s) (xs : ∀ j, Term K δ (s.arg j)) :
    run M ((z.term M s).apps xs) ρ = s.build Fin.elim0 (fun j => run M (xs j) ρ) :=
  Proofs.construct i ρ z xs

theorem case_eval {s : Focus D 0} (i : Includes M s) (l : @Sugar.Library D _ M)
    {δ : Ctx 0 d} (ρ : @Env _ _ D Fin.elim0 δ) (x : Term K δ s.self) (j : s.Slot) {t : Ty 0}
    (yes : Term K δ (.arr (s.arg j) t)) (no : Term K δ t) :
    run M (caseAt s i l x j yes no) ρ =
      if tagAt s (run M x ρ) then run M yes ρ (s.project Fin.elim0 (run M x ρ) j) else run M no ρ :=
  Proofs.case_eval i ρ l x j yes no

theorem tag_build (a : F.group.Tag k) (ys : @Curried.Args _ J _ Fin.elim0 (regular r k a).arg) :
    tagAt (regular r k c) ((regular r k a).build Fin.elim0 ys) = decide (a = c) := by
  unfold tagAt Focus.build; erw [cast_cast, cast_eq]; exact r.test_make _ _ _ _ _ _

/-- The Core binder types still name exactly the requested original
instance and the corresponding regular member. -/
theorem object_types :
    (object same h r k).src = (P.point k).type ∧
      (object same h r k).dst = P.header.self anchor k := by
  constructor
  · simp only [object, Types.cast, Labels.self, Point.type, Ty.subst, mappedArgs_eq]
  · exact Ty.subst_id _

theorem field_eq (j : F.group.Slot k c) :
    field same h r k c j = shape same h r (F.route k c j) :=
  (Proofs.shape_eq same h r (F.route k c j)).symm

theorem routed_eq {p : TypeCtor} {x : Point p} {s} {a : Label heads p s} {b : Field P.header}
    (m : Route P x a b) (v : Value J (b.type anchor)) :
    routed same h r m v = fieldBack same anchor Fin.elim0 h r m v :=
  Proofs.routed_eq same h r m v

include f g in
/-- The bare references correspond on every tuple of fields. -/
theorem constructor_back (a : Constructor M (indexed h k c)) (b : Constructor N (regular r k c))
    (ρ : @Env _ _ J Fin.elim0 Γ.dst) (ys : @Curried.Args _ J _ Fin.elim0 (regular r k c).arg) :
    (object same h r k).back (@Curried.uncurry _ J Fin.elim0 _ _ _ (run N (b.term N _) ρ) ys) =
      @Curried.uncurry _ D Fin.elim0 _ _ _ (run M (a.term M _) (Γ.env ρ)) (fun j => (field same h r k c j).back (ys j)) :=
  (congrArg _ (Proofs.introduction g ρ b ys)).trans
    ((Proofs.build same h r k c ys).trans (Proofs.introduction f (Γ.env ρ) a _).symm)

/-- Apply the two constructor symbols to all the elaborated fields. -/
def make (a : Constructor M (indexed h k c)) (b : Constructor N (regular r k c))
    (xs : ∀ j, Program M N Γ (field same h r k c j)) : Program M N Γ (object same h r k) :=
  ⟨(a.term M _).apps fun j => (xs j).src, (b.term N _).apps fun j => (xs j).dst,
    by exact Proofs.make same h r k c f g a b xs⟩

def test (x : Program M N Γ (object same h r k)) : Program M N Γ .bool :=
  ⟨isTag _ f x.src, isTag _ g x.dst, by exact Proofs.test same h r k c f g x⟩

/-- Match a tag, bind one of its fields and evaluate the handler.
Cases can nest, and the fallback can itself match another tag. -/
def caseField (l : @Sugar.Library D _ M) (u : @Sugar.Library J _ N)
    (x : Program M N Γ (object same h r k)) (j : F.group.Slot k c)
    {t : Types D J} (yes : Program M N Γ ((field same h r k c j).arr t)) (no : Program M N Γ t) :
    Program M N Γ t :=
  ⟨caseAt _ f l x.src j yes.src no.src, caseAt _ g u x.dst j yes.dst no.dst,
    by exact Proofs.caseField same h r k c f g x l u j yes no⟩

/-- Both directions use the entire term context, including function
spaces and arbitrarily long lists. All type instances are ground. -/
theorem Program.holds_iff (p : Program M N Γ .bool) :
    p.target.holds ⟨J, N⟩ ↔ p.source.holds ⟨D, M⟩ := by
  unfold Sentence.holds Program.source Program.target
  refine forall_congr' fun δ => ?_; cases Subsingleton.elim (α := TyEnv 0) δ Fin.elim0
  exact Γ.env.forall_congr (fun ρ => iff_of_eq (congrArg (· = true) (p.same_bool ρ)))

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
