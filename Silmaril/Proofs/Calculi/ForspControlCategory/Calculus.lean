module

public import Silmaril.Calculi.ForspControl.Thms
public import Silmaril.Calculi.ForspTyped.Partial.Thms

/-!
# Successful results in a recursive call environment

To prove an upper bound on the least call relation we can assume recursive
calls satisfy the bound, are genuine calls and can themselves be unfolded.
The last property lets us look through the library closures in a CFG driver.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspControlCategory.Proofs

open ForspControl ForspTyped.Partial
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA.Semantics (Env)

variable {α Φ W : Type} {rel : Spec α Φ W}

abbrev Table (α Φ W : Type) := Calls Name (Data α Φ) Prim W

structure Approx (rel : Spec α Φ W) where
  app : Table α Φ W
  below : Below app (calls rules rel)
  unfold : Below app (unfoldCalls rules rel app)

def full (rel : Spec α Φ W) : Approx rel :=
  ⟨calls rules rel, fun _ _ _ h => h, fun _ _ _ h => (calls_fixed rules rel) ▸ h⟩

/-- Take the union of all post-fixed approximations below the bound. If
unfolding preserves the bound, this union is also pre-fixed. -/
theorem calls_induction {P : Table α Φ W}
    (step : ∀ A : Approx rel, Below A.app P → Below (unfoldCalls rules rel A.app) P) :
    Below (calls rules rel) P := by
  let g : Table α Φ W := fun v s r => ∃ A : Approx rel, Below A.app P ∧ A.app v s r
  have lower : Below g (calls rules rel) := fun _ _ _ ⟨A, _, h⟩ => A.below _ _ _ h
  have upper : Below g P := fun _ _ _ ⟨_, hp, h⟩ => hp _ _ _ h
  have opens : Below g (unfoldCalls rules rel g) := by
    rintro v s r ⟨A, hp, h⟩
    have incl : Below A.app g := fun _ _ _ a => ⟨A, hp, a⟩
    exact unfold_mono incl v s r (A.unfold v s r h)
  have lower' : Below (unfoldCalls rules rel g) (calls rules rel) := by
    rw [calls_fixed rules rel]
    exact unfold_mono lower
  let B : Approx rel := ⟨unfoldCalls rules rel g, lower', unfold_mono opens⟩
  have closed : Below (unfoldCalls rules rel g) g :=
    fun _ _ _ h => ⟨B, step ⟨g, lower, opens⟩ upper, h⟩
  exact fun v s r h => upper v s r (calls_least closed v s r h)

abbrev Post (α Φ W : Type) := Store α Φ W → Prop

def Ok (app : Table α Φ W) (a : Code α Φ) (st out : Store α Φ W) :=
  interpret rules app (.list a) st (.ok out)

/-- Every successful execution in the approximation factors through the
postcondition. Every specified intermediate store is realizable in the
full semantics. Both properties hold before arbitrary trailing code. -/
structure Rule (A : Approx rel) (a : Code α Φ) (st : Store α Φ W) (P : Post α Φ W) : Prop where
  split : ∀ {b out}, Ok A.app (a ++ b) st out → ∃ mid, P mid ∧ Ok A.app b mid out
  join : ∀ {b mid out}, P mid → Ok (calls rules rel) b mid out →
    Ok (calls rules rel) (a ++ b) st out

variable {A : Approx rel} {a b : Code α Φ} {st mid out : Store α Φ W}
  {P Q : Post α Φ W}

theorem Rule.back (h : Rule A a st P) (run : Ok A.app a st out) : P out := by
  obtain ⟨mid, hp, eq⟩ := h.split (b := []) (by simpa using run)
  exact Except.ok.inj eq ▸ hp

theorem Rule.go (h : Rule A a st P) (hp : P out) : Ok (calls rules rel) a st out := by
  simpa using h.join (b := []) (out := out) hp rfl

theorem Rule.congr (h : Rule A a st P) (eq : ∀ y, P y ↔ Q y) : Rule A a st Q :=
  ⟨fun run => let ⟨y, hy, rest⟩ := h.split run; ⟨y, (eq y).mp hy, rest⟩,
    fun hy => h.join ((eq _).mpr hy)⟩

theorem Rule.bind {B : Store α Φ W → Post α Φ W} (h : Rule A a st P)
    (k : ∀ y, P y → Rule A b y (B y)) :
    Rule A (a ++ b) st (fun z => ∃ y, P y ∧ B y z) := by
  constructor
  · intro rest z run
    rw [List.append_assoc] at run
    obtain ⟨y, hy, r⟩ := h.split run
    obtain ⟨w, hw, r⟩ := (k y hy).split r
    exact ⟨w, ⟨y, hy, hw⟩, r⟩
  · rintro rest w z ⟨y, hy, hw⟩ r
    rw [List.append_assoc]
    exact h.join hy ((k y hy).join hw r)

abbrev To (A : Approx rel) (a : Code α Φ) (x y : Store α Φ W) := Rule A a x (Eq y)

theorem Rule.seq (h : To A a st mid) (k : Rule A b mid P) : Rule A (a ++ b) st P :=
  (h.bind (B := fun _ => P) (fun _ e => e ▸ k)).congr (by simp)

theorem nil : To A [] st st :=
  ⟨fun h => ⟨_, rfl, h⟩, fun e h => e ▸ h⟩

theorem seq_ok {f g : Transformer Name (Data α Φ) Prim W} :
    seq f g st (.ok out) ↔ ∃ y, f st (.ok y) ∧ g y (.ok out) := by
  constructor
  · rintro ⟨(_ | y), h, k⟩
    · cases k
    · exact ⟨y, h, k⟩
  · rintro ⟨y, h, k⟩
    exact ⟨.ok y, h, k⟩

variable {e : Bindings α Φ} {xs : Code α Φ} {s : W}

private theorem pushed {v : Object α Φ}
    (eq : ∀ (app : Table α Φ W) (b : Code α Φ),
      interpret rules app (.list (a ++ b)) ⟨e, xs, s⟩ =
        seq (ForspTyped.Partial.push v) (interpret rules app (.list b)) ⟨e, xs, s⟩) :
    To A a ⟨e, xs, s⟩ ⟨e, v :: xs, s⟩ := by
  constructor
  · intro b out h
    rw [Ok, eq, seq_ok] at h
    obtain ⟨_, ev, rest⟩ := h
    exact ⟨_, (Except.ok.inj ev).symm, rest⟩
  · rintro b _ out rfl h
    rw [Ok, eq, seq_ok]
    exact ⟨_, rfl, h⟩

theorem literal (v : Data α Φ) : To A [.data v] ⟨e, xs, s⟩ ⟨e, .data v :: xs, s⟩ :=
  pushed (fun _ _ => rfl)

theorem quoted (v : Object α Φ) : To A [.sym .quote, v] ⟨e, xs, s⟩ ⟨e, v :: xs, s⟩ :=
  pushed (fun _ _ => rfl)

abbrev clos (a : Code α Φ) (e : Bindings α Φ) : Object α Φ := .closure (.list a) e

theorem thunk (a : Code α Φ) : To A [.list a] ⟨e, xs, s⟩ ⟨e, clos a e :: xs, s⟩ :=
  pushed (fun _ _ => by cases a <;> rfl)

private theorem symbol_ok {app : Table α Φ W} {x : Name} {v : Object α Φ}
    (hx : x ≠ .quote) (hv : Forsp.lookup x st.env = some v) :
    Ok app ([.sym x] ++ b) st out ↔ ∃ y, app v st (.ok y) ∧ Ok app b y out := by
  change interpret rules app (.pair (.sym x) (.list b)) st (.ok out) ↔ _
  rw [interpret.eq_def]
  simp only [rules, hx, ↓reduceIte, seq_ok, resolve, hv, Ok]

theorem symbol {x : Name} {v : Object α Φ} (hx : x ≠ .quote)
    (hv : Forsp.lookup x st.env = some v)
    (upper : ∀ y, A.app v st (.ok y) → P y)
    (lower : ∀ y, P y → calls rules rel v st (.ok y)) :
    Rule A [.sym x] st P := by
  constructor
  · intro b out run
    obtain ⟨y, hy, rest⟩ := (symbol_ok hx hv).mp run
    exact ⟨y, upper y hy, rest⟩
  · exact fun h rest => (symbol_ok hx hv).mpr ⟨_, lower _ h, rest⟩

theorem closure_ok {app : Table α Φ W} :
    unfoldCalls rules rel app (clos a e) st (.ok out) ↔
      ∃ y, Ok app a { st with env := e } y ∧ out = { y with env := st.env } := by
  change seq _ _ _ _ ↔ _
  simp only [seq_ok, pureT, Except.ok.injEq, Ok]

theorem call {x : Name} (hx : x ≠ .quote) (hv : Forsp.lookup x st.env = some (clos a e))
    (body : Rule A a { st with env := e } P) :
    Rule A [.sym x] st (fun z => ∃ y, P y ∧ z = { y with env := st.env }) := by
  refine symbol hx hv ?_ ?_
  · intro z h
    obtain ⟨y, run, eq⟩ := closure_ok.mp (A.unfold _ _ _ h)
    exact ⟨y, body.back run, eq⟩
  · rintro z ⟨y, hy, eq⟩
    rw [calls_fixed rules rel]
    exact closure_ok.mpr ⟨y, body.go hy, eq⟩

end Silmaril.Calculi.ForspControlCategory.Proofs
