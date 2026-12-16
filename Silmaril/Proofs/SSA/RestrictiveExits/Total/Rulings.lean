module

public import Silmaril.Proofs.SSA.RestrictiveExits.Total.Evaluation
public import Silmaril.Proofs.SSA.RestrictiveExits.Total.Comparison

/-! Dependent refinements and well-founded loop variants in the test interpretation. -/

@[expose] public section
namespace SSA.TotalTest

open RestrictiveTest (Answer Oracle total adm less adm_prod adm_wk)
open Ref Nom SepAlg RestrictiveTest.Answer
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m : S.LTy} {p : S.CTy}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {o : Oracle I}

variable {L : LTyR T.parts Γ l} {P : CAssn T Γ} {γ : I.env Γ} {w : LPart 𝔸 W T.Fml}
  {x y : Answer (I.lab l)} {t r : Prop}

structure Zone (𝔸 W : Type) [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] where
  ok : W → Prop
  down : ∀ {u v w}, Join u v w → ok w → ok u

variable {Z : Zone 𝔸 W}

def Used (Z : Zone 𝔸 W) (w : LPart 𝔸 W T.Fml) := Z.ok w.1.1

theorem Used.lower {v : LPart 𝔸 W T.Fml} (hw : Used (T := T) Z w) (l : less (T := T) v w) :
    Used (T := T) Z v := by
  obtain ⟨_, _, hj⟩ := l
  exact Z.down (join_comm hj.1.1) hw

def Valid (L : LTyR T.parts Γ l) (γ : I.env Γ) (w : LPart 𝔸 W T.Fml) (t : Prop) :=
  Good t t (adm L γ w) (fun _ => t)

def Equal (L : LTyR T.parts Γ l) (γ : I.env Γ) (w : LPart 𝔸 W T.Fml)
    (x y : Answer (I.lab l)) := Match (less (T := T)) (adm L γ) w x y

def Holds (Z : Zone 𝔸 W) (o : Oracle I) : CJudg T 𝓔 → Prop
  | .reg μ L u P _ => ∀ γ w, Used (T := T) Z w → w ∈ P.sat γ → Valid L γ w (total μ) (test o u γ ())
  | .lab μ L u M => ∀ γ w, Used (T := T) Z w → ∀ a, w ∈ M.at γ a → Valid L γ w (total μ) (test o u γ a)
  | .eqReg _ L u v P => ∀ γ w, Used (T := T) Z w → w ∈ P.sat γ → Equal L γ w (test o u γ ()) (test o v γ ())
  | .eqLab _ L u v M => ∀ γ w, Used (T := T) Z w → ∀ a, w ∈ M.at γ a → Equal L γ w (test o u γ a) (test o v γ a)

theorem Valid.drop {A : S.Ty} {δ : I.env (A :: Γ)} (h : Valid L.wk δ w t x) :
    Valid L δ.1 w t x := by simpa only [Valid, adm_wk] using h

theorem Equal.drop {A : S.Ty} {δ : I.env (A :: Γ)} (h : Equal L.wk δ w x y) :
    Equal L δ.1 w x y := by
  have e : adm L.wk δ = adm L δ.1 := funext fun _ => adm_wk _ _ _
  simpa only [Equal, e] using h

theorem Valid.map {K : LTyR T.parts Γ l} (h : Valid L γ w t x)
    (k : ∀ a, adm L γ w a → adm K γ w a) : Valid K γ w t x :=
  Good.mono h id id k (fun _ _ => id)

theorem Valid.narrow {K : LTyR T.parts Γ l} (h : Valid L γ w t x) (k : SubD K L) :
    Valid K γ w t x :=
  h.map (fun a u => k.sound.1 γ a u)

theorem Valid.seq (h : Valid L γ w t x) (δ : Fx) : Valid (L.seq δ) γ w t x :=
  h.map (fun _ u => by rwa [adm, LTyR.at_seq])

theorem Valid.frame {q z : LPart 𝔸 W T.Fml} {F : CAssn T Γ}
    (h : Valid L γ w t x) (hq : q ∈ F.sat γ) (j : Join w q z) : Valid (L.star F) γ z t x :=
  Good.mono h id id (fun _ u => by rw [adm, LTyR.at_star]; exact ⟨w, q, u, hq, j⟩)
    (fun _ _ => id)

theorem identical (h : Safe (adm L γ w) x) (k : x = y) : Equal L γ w x y :=
  ⟨h, k ▸ h, k ▸ .eq _⟩

theorem Valid.equal (h : Valid L γ w t x) (k : x = y) : Equal L γ w x y := identical h.safe k

theorem Equal.map {K : LTyR T.parts Γ l} (h : Equal L γ w x y)
    (k : ∀ a, L.at γ a ⊆ K.at γ a) : Equal K γ w x y :=
  ⟨Good.mono h.1 id id (fun a h => k a h) (fun _ _ => id),
    Good.mono h.right id id (fun a h => k a h) (fun _ _ => id),
    h.agrees.map fun a ⟨v, hv, hp⟩ => ⟨v, hv, k a hp⟩⟩

theorem Equal.frame {q z : LPart 𝔸 W T.Fml} {F : CAssn T Γ}
    (h : Equal L γ w x y) (hq : q ∈ F.sat γ) (j : Join w q z) : Equal (L.star F) γ z x y := by
  have add {v u : LPart 𝔸 W T.Fml} (hu : Join v q u) (a) (hp : adm L γ v a) :
      adm (L.star F) γ u a := by
    rw [adm, LTyR.at_star]; exact ⟨v, q, hp, hq, hu⟩
  refine ⟨Good.mono h.1 id id (add j) (fun _ _ => id), Good.mono h.right id id (add j) (fun _ _ => id), h.agrees.map ?_⟩
  rintro a ⟨v, ⟨p, ne, hv⟩, hp⟩
  obtain ⟨u, hu, hz⟩ := join_assoc hv j
  exact ⟨u, ⟨p, ne, hz⟩, add hu a hp⟩

theorem Equal.bind {K : LTyR T.parts Γ k} {u v : Answer (I.lab k)} (h : Equal K γ w u v)
    {s s' : I.lab k → Answer (I.lab l)}
    (hw : Used (T := T) Z w) (hs : ∀ z, Used (T := T) Z z → ∀ a, z ∈ K.at γ a → Equal L γ z (s a) (s' a)) :
    Equal L γ w (u.thenDo s) (v.thenDo s') :=
  Match.bind h (fun z e => hs z (e.elim (fun k => k.symm ▸ hw) hw.lower))

variable {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {s s' : CTm T Γ l (.lab k)} {f f' : CTm T Γ (.prod k m) (.lab m)}

theorem fixed (hs : Holds Z o (𝓔 := 𝓔) (.lab .part L s K))
    (hf : Holds Z o (𝓔 := 𝓔) (.lab .part (.prod K M) f M)) :
    Holds Z o (𝓔 := 𝓔) (.lab .part L (.fix s f) M) := by
  intro γ w hw a ha
  have h := hf γ w hw
  simp only [Valid, total, adm_prod] at h
  exact (Safe.iterate h a ha).then (hs γ w hw)

theorem fixed_eq {b : Bool} (hs : Holds Z o (𝓔 := 𝓔) (.eqLab b L s s' K))
    (hf : Holds Z o (𝓔 := 𝓔) (.eqLab b (.prod K M) f f' M)) :
    Holds Z o (𝓔 := 𝓔) (.eqLab b L (.fix s f) (.fix s' f') M) := by
  intro γ w hw a ha
  have prod : adm (.prod K M) γ = fun u => Sum.elim (adm K γ u) (adm M γ u) :=
    funext (adm_prod K M γ)
  have h := hf γ
  simp only [Equal, prod] at h
  have e : Equal K γ w (iter (test o f γ) a) (iter (test o f' γ) a) :=
    Match.iterate Used.lower h hw a ha
  exact e.bind hw (hs γ)

variable {O : S.Ty} {N : LTyR T.parts (O :: Γ) m}
  {ρ : T.parts.ty O → T.parts.ty O → Prop} {hρ : ∀ (π : FinPerm 𝔸) x y, ρ x y → ρ (π • x) (π • y)}

theorem fixed_total (wf : WellFounded ρ) (hs : Holds Z o (𝓔 := 𝓔) (.lab .tot L s K))
    (hf : Holds Z o (𝓔 := 𝓔) (.lab .tot (.prod K.wk (N.lower ρ hρ)) f.wk N)) :
    Holds Z o (𝓔 := 𝓔) (.lab .tot L (.fix s f) N.ex) := by
  intro γ w hw a ha
  rw [LTyR.at_ex] at ha
  obtain ⟨n, hn⟩ := ha
  simp only [test]
  induction n using wf.induction generalizing a with
  | h n ih =>
    rw [unroll]
    have h := hf (γ,n) w hw a hn
    rw [test_wk] at h
    refine Good.then h (fun x hx => ?_)
    cases x with
    | inl x =>
      change w ∈ K.wk.at (γ,n) x at hx
      rw [LTyR.at_wk] at hx
      exact hs γ w hw x hx
    | inr x =>
      change w ∈ (N.lower ρ hρ).at (γ,n) x at hx
      rw [LTyR.at_lower] at hx
      obtain ⟨j, hj, hx⟩ := hx
      exact ih j hj x hx

theorem fixed_unique {b : Bool} {u : CTm T Γ l (.lab m)} (wf : WellFounded ρ)
    (hf : Holds Z o (𝓔 := 𝓔) (.lab .part (.prod K.wk (N.lower ρ hρ)) f.wk N))
    (hu : Holds Z o (𝓔 := 𝓔) (.eqLab b L u (f.ssubst (.pair s u)) N.ex)) :
    Holds Z o (𝓔 := 𝓔) (.eqLab b L u (.fix s f) N.ex) := by
  intro γ w hw a ha
  refine ⟨(hu γ w hw a ha).left, ?_, ?_⟩
  · rw [LTyR.at_ex] at ha
    obtain ⟨n, hn⟩ := ha
    induction n using wf.induction generalizing a with
    | h n ih =>
      have e := (hu γ w hw a (by rw [LTyR.at_ex]; exact ⟨n, hn⟩)).right
      rw [test_ssubst] at e
      simp only [test] at e ⊢
      rw [unroll]
      have h := hf (γ,n) w hw a hn
      rw [test_wk] at h
      cases eq : test o f γ a <;> rw [eq] at h e
      case out b x =>
        cases x with
        | inl _ => exact e
        | inr y =>
          have hx : w ∈ (N.lower ρ hρ).at (γ,n) y := h.1
          rw [LTyR.at_lower] at hx
          obtain ⟨j, hj, hx⟩ := hx
          exact (ih j hj y hx).add b False.elim
      all_goals exact e
  rw [LTyR.at_ex] at ha
  obtain ⟨n, hn⟩ := ha
  induction n using wf.induction generalizing a with
  | h n ih =>
    have e := (hu γ w hw a (by rw [LTyR.at_ex]; exact ⟨n, hn⟩)).agrees
    apply e.trans
    rw [test_ssubst]
    simp only [test]
    rw [unroll]
    have h := hf (γ,n) w hw a hn
    rw [test_wk] at h
    refine Agrees.prefix (Good.safe h) (fun x hx => ?_)
    cases x with
    | inl _ => exact .eq _
    | inr x =>
      change w ∈ (N.lower ρ hρ).at (γ,n) x at hx
      rw [LTyR.at_lower] at hx
      obtain ⟨j, hj, hx⟩ := hx
      exact ih j hj x hx

end SSA.TotalTest
