module

public import Silmaril.SSA.ResumptionModel.Final.Defs

/-! A small code for every pointed system. Private names are kept in arbitrary
representatives. Permutation edges ensure that equality of codes respects renaming. -/

@[expose] public section

namespace Silmaril.SSA.ResumptionModel.Proofs

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 Fml X Y Z T : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 T]
  {D : Profile 𝔸} {C : Rule D Fml X}

abbrev Point (C : Rule D Fml X) := Σ A : System C, A.Y

def shift (π : FinPerm 𝔸) (a : Point C) : Point C := ⟨a.1, π • a.2⟩

def Stable (R : Point C → Point C → Prop) : Prop :=
  (∀ a b, R a b → ∀ π, R (shift π a) (shift π b)) ∧
  ∀ (T : Type u) [Nominal 𝔸 T] (h : ∀ A : System C, Arrow 𝔸 A.Y T),
    (∀ a b, R a b → h a.1 a.2 = h b.1 b.2) →
    ∀ a b, R a b → (a.1.next a.2).map (h a.1) = (b.1.next b.2).map (h b.1)

def Related (a b : Point C) : Prop := ∃ R, Stable R ∧ R a b

theorem stable_related : Stable (Related (C := C)) := by
  constructor
  · rintro a b ⟨R, hr, hab⟩ π
    exact ⟨R, hr, hr.1 a b hab π⟩
  · rintro T _ h hh a b ⟨R, hr, hab⟩
    exact hr.2 T h (fun x y hxy => hh x y ⟨R, hr, hxy⟩) a b hab

abbrev Behavior (C : Rule D Fml X) := Quot (Related (C := C))

private abbrev Response (𝔸 : Type u) := Σ k : ThrKind.{u}, ThrKind.Ret 𝔸 k

private noncomputable def child (a : RawHead 𝔸 Fml X Y) (y : Y) (r : Response 𝔸) : Y :=
  open Classical in
  match a with
  | .ret _ => y
  | .op k _ κ => if e : r.1 = k then κ (e ▸ r.2) else y

omit [Infinite 𝔸] in
private theorem mapped_head (a : Head 𝔸 Fml X Y) (b : Head 𝔸 Fml X Z)
    (f : Arrow 𝔸 Y T) (g : Arrow 𝔸 Z T) (y : Y) (z : Z)
    (h : a.1.map (fun _ => PUnit.unit) = b.1.map (fun _ => PUnit.unit))
    (hs : ∀ r, f (child a.1 y r) = g (child b.1 z r)) : Head.map f a = Head.map g b := by
  apply Subtype.ext
  rcases a with ⟨(x | ⟨k, v, κ⟩), _⟩ <;> rcases b with ⟨(x' | ⟨k', v', κ'⟩), _⟩
  · obtain rfl := RawHead.ret.inj h
    rfl
  · cases h
  · cases h
  · obtain ⟨rfl, he, _⟩ := RawHead.op.inj h
    obtain rfl := eq_of_heq he
    apply congrArg (RawHead.op k v)
    funext r
    simpa [child] using hs ⟨k, r⟩

private abbrev Entry (D : Profile 𝔸) (Fml X Y : Type u) [Nominal 𝔸 Fml]
    [Nominal 𝔸 X] [Nominal 𝔸 Y] (i : D.I) :=
  Seg.Mark × Finset 𝔸 × Head 𝔸 Fml X Y × D.P i

private def result {i : D.I} (e : Entry D Fml X Y i) := (e.1, Res.mk e.2.1 e.2.2)

private theorem listing (a : Point C) (i : D.I) :
    ∃ l : D.K i → Option (Entry D Fml X a.1.Y i), ∀ x,
      x ∈ (a.1.next a.2 i).ex ↔ ∃ j e, l j = some e ∧ result e = x := by
  classical
  obtain ⟨g, hg⟩ := a.1.bound a.2 i
  let valid := fun j (e : Entry D Fml X a.1.Y i) =>
    g j = some (result e) ∧ result e ∈ (a.1.next a.2 i).ex
  refine ⟨fun j => if h : ∃ e, valid j e then some h.choose else none, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := hg x hx
    have h : ∃ e, valid j e := by
      obtain ⟨b, y, hy, _⟩ := Res.exists_rep_disjoint x.2 ∅
      have eq : result (D := D) (i := i) (x.1, b, y) = x := Prod.ext rfl hy.symm
      exact ⟨(x.1, b, y), by unfold valid; rw [eq]; exact ⟨hj, hx⟩⟩
    exact ⟨j, h.choose, dite_eq_left h, Option.some.inj (h.choose_spec.1.symm.trans hj)⟩
  · rintro ⟨j, e, he, rfl⟩
    dsimp only at he
    split at he
    · rename_i h
      obtain rfl := Option.some.inj he
      exact h.choose_spec.2
    · cases he

private noncomputable def entries (a : Point C) (i : D.I) := (listing a i).choose

private def erase {i : D.I} (e : Entry D Fml X Y i) :=
  (e.1, e.2.1, e.2.2.1.1.map (fun _ => PUnit.unit), e.2.2.2)

private abbrev Edge (D : Profile 𝔸) := FinPerm 𝔸 ⊕ (Σ i : D.I, D.K i × Response 𝔸)

private noncomputable def follow (a : Point C) : Edge D → Point C
  | .inl π => shift π a
  | .inr ⟨i, j, r⟩ => ⟨a.1, (entries a i j).elim a.2 fun e => child e.2.2.1.1 a.2 r⟩

private noncomputable def snapshot (a : Point C) (i : D.I) :=
  ((a.1.next a.2 i).dead, (a.1.next a.2 i).inf, fun j => (entries a i j).map erase)

private noncomputable def code (a : Point C) (p : List (Edge D)) := snapshot (p.foldl follow a)

private theorem stable_code : Stable (fun a b : Point C => code a = code b) := by
  have sub (a b : Point C) (h : code a = code b) (e : Edge D) :
      code (follow a e) = code (follow b e) := funext fun p => congrFun h (e :: p)
  refine ⟨fun a b h π => sub a b h (.inl π), ?_⟩
  intro T _ h hh
  have incl (a b : Point C) (hab : code a = code b) (i : D.I) :
      ((a.1.next a.2).map (h a.1) i).ex ⊆ ((b.1.next b.2).map (h b.1) i).ex := by
    rintro ⟨m, w⟩ ⟨o, ho, rfl⟩
    obtain ⟨j, e, he, eq⟩ := ((listing a i).choose_spec _).mp ho
    have hc := congrArg (fun s => (s [] i).2.2 j) hab
    change (entries a i j).map erase = (entries b i j).map erase at hc
    change entries a i j = some e at he
    rw [he] at hc
    cases he' : entries b i j with
    | none => rw [he'] at hc; cases hc
    | some e' =>
      rw [he'] at hc
      have heq := Option.some.inj hc
      have hchild (r : Response 𝔸) :
          h a.1 (child e.2.2.1.1 a.2 r) = h b.1 (child e'.2.2.1.1 b.2 r) := by
        have key := hh _ _ (sub a b hab (.inr ⟨i, j, r⟩))
        simp only [follow, he, he', Option.elim_some] at key
        exact key
      have hm := mapped_head e.2.2.1 e'.2.2.1 _ _ _ _ (congrArg (fun z => z.2.2.1) heq) hchild
      have hm' : m = e'.1 := (congrArg Prod.fst eq).symm.trans (congrArg Prod.fst heq)
      have hb : e.2.1 = e'.2.1 := congrArg (fun z => z.2.1) heq
      have hp : e.2.2.2 = e'.2.2.2 := congrArg (fun z => z.2.2.2) heq
      refine ⟨(result e').2, ((listing b i).choose_spec _).mpr ⟨j, e', he', Prod.ext hm'.symm rfl⟩, ?_⟩
      rw [show o = (result e).2 from (congrArg Prod.snd eq).symm]
      change Res.mk _ (_, _) = Res.mk _ (_, _)
      exact congrArg₂ Res.mk hb.symm (Prod.ext hm.symm hp.symm)
  intro a b hab
  funext i
  have hs : snapshot a i = snapshot b i := congrArg (fun s => s [] i) hab
  exact Seg.Obs.ext' (fun m x => ⟨fun e => incl a b hab i e, fun e => incl b a hab.symm i e⟩)
    (fun d => Set.ext_iff.mp (congrArg Prod.fst hs) d) (iff_of_eq (congrArg (fun z => z.2.1) hs))

theorem small_behavior (C : Rule D Fml X) : Small.{u} (Behavior C) := by
  let repr := fun s : Set.range (code (C := C)) => (Quot.mk _ s.2.choose : Behavior C)
  apply small_of_surjective.{u,u+1,u} (f := repr)
  rintro ⟨a⟩
  let s : Set.range (code (C := C)) := ⟨code a, a, rfl⟩
  exact ⟨s, Quot.sound ⟨_, stable_code, s.2.choose_spec⟩⟩

end Silmaril.SSA.ResumptionModel.Proofs
