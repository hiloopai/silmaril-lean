module

public import Silmaril.SSA.ExpressionReflection.Model.Defs

public section

namespace SSA.ExpressionReflection.Proofs

variable {S : Sig} {Γ Δ : Ctx S} {X Y Z : S.Base → Type}

theorem map_inj (f : ∀ b, X b → Y b) (i : ∀ b, Function.Injective (f b)) (A : S.Ty) :
    Function.Injective (mapData f A) := by
  induction A with
  | base b => exact i b
  | zero => exact fun a => nomatch a
  | unit => exact fun _ _ _ => rfl
  | prod A B l r => exact fun _ _ h => Prod.ext (l (congrArg Prod.fst h)) (r (congrArg Prod.snd h))
  | sum A B l r =>
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (l (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (r (Sum.inr.inj h))

theorem map_comp (f : ∀ b, X b → Y b) (g : ∀ b, Y b → Z b)
    (A : S.Ty) (a : A.interp X) :
    mapData g A (mapData f A a) = mapData (fun b x => g b (f b x)) A a := by
  induction A with
  | base | unit => rfl
  | zero => nomatch a
  | prod A B l r => exact congrArg₂ Prod.mk (l _) (r _)
  | sum A B l r =>
    cases a with
    | inl a => exact congrArg Sum.inl (l a)
    | inr a => exact congrArg Sum.inr (r a)

theorem reify_move (ρ : Ren Γ Δ) (A : S.Ty) (v : Data Γ A) :
    reify A (move ρ A v) = (reify A v).ren ρ := by
  induction A with
  | base | unit => rfl
  | zero => nomatch v
  | prod A B l r => exact congrArg₂ Tm.pair (l _) (r _)
  | sum A B l r =>
    cases v with
    | inl v => exact congrArg Tm.inl (l v)
    | inr v => exact congrArg Tm.inr (r v)

/-- Every functional table over a possible context extends to a model
on types. There is no finiteness assumption on the table. -/
theorem realize (h : Possible Γ) (t : Table Γ) (ht : t.Functional) :
    ∃ M : Model S, Nonempty (Realizes M t) := by
  classical
  obtain ⟨H, hH⟩ := exists_support h
  let X := H.base (Names Γ)
  let e : ∀ b, Names Γ b → X b := fun _ x => (⟨hH x⟩, some x)
  have i : ∀ b, Function.Injective (e b) := fun _ _ _ h => Option.some.inj (congrArg Prod.snd h)
  have supply : ∀ p (a : (S.psrc p).interp X),
      ∃ b : (S.ptrg p).interp X, ∀ x y, t p x y → mapData e _ x = a → mapData e _ y = b := by
    intro p a
    by_cases k : ∃ x y, t p x y ∧ mapData e _ x = a
    · obtain ⟨x,y,w,rfl⟩ := k
      refine ⟨mapData e _ y, fun u v hu eq => ?_⟩
      cases map_inj e i _ eq
      rw [ht _ _ _ _ hu w]
    · obtain ⟨b⟩ := (support_nonempty H (Names Γ) _).2
        (H.pop p ((support_nonempty H (Names Γ) _).1 ⟨a⟩))
      exact ⟨b, fun x y w q => (k ⟨x, y, w, q⟩).elim⟩
  choose op hop using supply
  exact ⟨⟨X, op⟩, ⟨⟨e, i, fun p x y w => (hop p _ x y w rfl).symm⟩⟩⟩

end SSA.ExpressionReflection.Proofs
