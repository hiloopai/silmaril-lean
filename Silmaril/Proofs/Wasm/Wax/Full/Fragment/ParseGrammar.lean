module

public import Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Thms

/-! # Proofs: parser agreement on function signatures

See `Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Thms`. `GF` runs the legacy fragment parser
symbolically on signature token streams, `GL` the full parser (its `for` loops restated as
named bodies, `ftBody`, `flBody`, checked definitionally equal), and `Link` connects both to
the shared grammar, the lexers and the retraction.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs


section GFsec
open Silmaril.Wasm.Wax
open Silmaril.Wasm.Wax.Parse
namespace GF

def K (ts : Array Silmaril.Wasm.Wax.Token) : List Tok := ts.toList.map (·.tok)

def run {α : Type} (m : P α) (ts : Array Silmaril.Wasm.Wax.Token) (i : Nat) : Except String (α × Nat) := (m.run ts).run i

theorem run_bind {α β : Type} (m : P α) (f : α → P β) (ts : Array Silmaril.Wasm.Wax.Token) (i : Nat) :
    run (m >>= f) ts i = (match run m ts i with
      | .ok (a, j) => run (f a) ts j
      | .error e => .error e) := by
  simp only [run]
  show (StateT.run ((m.run ts) >>= fun a => (f a).run ts) i) = _
  simp only [StateT.run, bind, StateT.bind, Except.bind]
  cases ReaderT.run m ts i <;> rfl

theorem run_pure {α : Type} (a : α) (ts : Array Silmaril.Wasm.Wax.Token) (i : Nat) : run (pure a : P α) ts i = .ok (a, i) := rfl

theorem run_map {α β : Type} (f : α → β) (m : P α) (ts : Array Silmaril.Wasm.Wax.Token) (i : Nat) :
    run (f <$> m) ts i = (match run m ts i with
      | .ok (a, j) => .ok (f a, j)
      | .error e => .error e) := by
  simp only [run]
  show StateT.run (Functor.map f (m.run ts)) i = _
  simp only [StateT.run, Functor.map, StateT.map]
  cases ReaderT.run m ts i <;> rfl

theorem run_peekAt (k : Nat) (ts : Array Silmaril.Wasm.Wax.Token) (i : Nat) :
    run (peekAt k) ts i = .ok (((K ts).drop i)[k]?.getD .eof, i) := by
  simp [run, peekAt, K, ReaderT.run, StateT.run, bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, read, readThe, MonadReaderOf.read,
    ReaderT.read, liftM, monadLift, MonadLift.monadLift, ReaderT.bind, ReaderT.pure]

theorem run_advance (ts : Array Silmaril.Wasm.Wax.Token) (i : Nat) : run advance ts i = .ok ((), i + 1) := rfl

theorem run_peek {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {t : Tok} {r : List Tok} (h : (K ts).drop i = t :: r) :
    run peek ts i = .ok (t, i) := by
  simp [peek, run_peekAt, h]

theorem run_peek1 {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {t u : Tok} {r : List Tok} (h : (K ts).drop i = t :: u :: r) :
    run (peekAt 1) ts i = .ok (u, i) := by
  simp [run_peekAt, h]

theorem drop_succ {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {t : Tok} {r : List Tok} (h : (K ts).drop i = t :: r) :
    (K ts).drop (i + 1) = r := by
  rw [← List.drop_drop, h]; rfl

theorem run_optSym_yes {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {s : String} {r : List Tok}
    (h : (K ts).drop i = .sym s :: r) : run (optSym s) ts i = .ok (true, i + 1) := by
  simp only [optSym, isSym, run_bind, run_peek h, run_pure, beq_self_eq_true, ↓reduceIte,
    run_advance]

theorem run_optSym_no {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {s : String} {t : Tok} {r : List Tok}
    (h : (K ts).drop i = t :: r) (hne : t ≠ .sym s) : run (optSym s) ts i = .ok (false, i) := by
  have : (t == Tok.sym s) = false := by simpa using hne
  simp only [optSym, isSym, run_bind, run_peek h, run_pure, this, Bool.false_eq_true, ↓reduceIte]

theorem run_isSym {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {s : String} {t : Tok} {r : List Tok}
    (h : (K ts).drop i = t :: r) : run (isSym s) ts i = .ok (t == .sym s, i) := by
  simp only [isSym, run_bind, run_peek h, run_pure]

theorem run_isKw {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {s : String} {t : Tok} {r : List Tok}
    (h : (K ts).drop i = t :: r) : run (isKw s) ts i = .ok (t == .kw s, i) := by
  simp only [isKw, run_bind, run_peek h, run_pure]

theorem run_expectSym {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {s : String} {r : List Tok}
    (h : (K ts).drop i = .sym s :: r) : run (expectSym s) ts i = .ok ((), i + 1) := by
  simp only [expectSym, run_bind, run_isSym h, beq_self_eq_true, ↓reduceIte, run_advance]

theorem run_expectKw {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {s : String} {r : List Tok}
    (h : (K ts).drop i = .kw s :: r) : run (expectKw s) ts i = .ok ((), i + 1) := by
  simp only [expectKw, run_bind, run_isKw h, beq_self_eq_true, ↓reduceIte, run_advance]

theorem run_ident {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {x : String} {r : List Tok}
    (h : (K ts).drop i = .ident x :: r) : run Silmaril.Wasm.Wax.Parse.ident ts i = .ok (x, i + 1) := by
  simp only [Silmaril.Wasm.Wax.Parse.ident, run_bind, run_peek h, run_advance, run_pure]

/-! ## Scalar value types -/

inductive SType where
  | i32 | i64 | f32 | f64
  deriving DecidableEq, Repr

def SType.name : SType → String
  | .i32 => "i32" | .i64 => "i64" | .f32 => "f32" | .f64 => "f64"

def SType.wax : SType → Silmaril.Wasm.Wax.ValType
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64

theorem run_valType {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {t : SType} {r : List Tok}
    (h : (K ts).drop i = .ident t.name :: r) : run valType ts i = .ok (t.wax, i + 1) := by
  cases t <;> simp only [valType, SType.name, run_bind, run_peek h] <;> rfl


end GF

namespace GF

theorem drop_add {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {l r : List Tok} (h : (K ts).drop i = l ++ r) :
    (K ts).drop (i + l.length) = r := by
  rw [← List.drop_drop, h]; simp

structure SParam where
  name : String
  type : SType
  deriving DecidableEq, Repr

def SParam.toks (p : SParam) : List Tok := [.ident p.name, .sym ":", .ident p.type.name]

def SParam.wax (p : SParam) : Option String × Silmaril.Wasm.Wax.ValType := (some p.name, p.type.wax)

def paramsToks : List SParam → List Tok
  | [] => []
  | [p] => p.toks
  | p :: q :: rest => p.toks ++ .sym "," :: paramsToks (q :: rest)

theorem run_param {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {p : SParam} {r : List Tok}
    (h : (K ts).drop i = p.toks ++ r) : run param ts i = .ok (p.wax, i + 3) := by
  have h0 : (K ts).drop i = .ident p.name :: .sym ":" :: .ident p.type.name :: r := by
    rw [h]; rfl
  have h2 : (K ts).drop (i + 1 + 1) = .ident p.type.name :: r := by
    rw [drop_succ (drop_succ h0)]
  simp only [param, run_bind, run_peek h0, run_peek1 h0, run_advance, run_valType h2, run_pure,
    SParam.wax]

theorem run_commaList_params {ts : Array Silmaril.Wasm.Wax.Token} : ∀ (ps : List SParam) (fuel i : Nat) (r : List Tok),
    ps ≠ [] → ps.length < fuel → (K ts).drop i = paramsToks ps ++ .sym ")" :: r →
    run (commaList ")" param fuel) ts i = .ok (ps.map SParam.wax, i + (paramsToks ps).length + 1)
  | [], _, _, _, hne, _, _ => absurd rfl hne
  | [p], fuel + 1, i, r, _, _, h => by
    have h' : (K ts).drop i = p.toks ++ .sym ")" :: r := by simpa [paramsToks] using h
    have hp : (K ts).drop i = .ident p.name :: (.sym ":" :: .ident p.type.name :: .sym ")" :: r) := by
      rw [h']; rfl
    have h3 : (K ts).drop (i + 3) = .sym ")" :: r := by
      have := drop_add (l := p.toks) h'; simpa [SParam.toks] using this
    simp only [commaList, run_bind, run_optSym_no hp (by simp), Bool.false_eq_true, ↓reduceIte,
      run_param h', run_optSym_no (s := ",") h3 (by simp), run_expectSym h3, run_pure]
    simp [paramsToks, SParam.toks]
  | p :: q :: rest, fuel + 1, i, r, _, hf, h => by
    have h' : (K ts).drop i = p.toks ++ (.sym "," :: (paramsToks (q :: rest) ++ .sym ")" :: r)) := by
      simpa [paramsToks] using h
    have hp : (K ts).drop i = .ident p.name :: (.sym ":" :: .ident p.type.name :: .sym "," ::
        (paramsToks (q :: rest) ++ .sym ")" :: r)) := by rw [h']; rfl
    have h3 : (K ts).drop (i + 3) = .sym "," :: (paramsToks (q :: rest) ++ .sym ")" :: r) := by
      have := drop_add (l := p.toks) h'; simpa [SParam.toks] using this
    have ih := run_commaList_params (q :: rest) fuel (i + 3 + 1) r (by simp) (by have := hf; simp only [List.length_cons] at this ⊢; omega)
      (drop_succ h3)
    simp only [commaList, run_bind, run_optSym_no hp (by simp), Bool.false_eq_true, ↓reduceIte,
      run_param h', run_optSym_yes h3, ih]
    simp only [paramsToks, SParam.toks, run_pure]
    simp; omega

end GF

namespace GF

theorem K_length (ts : Array Silmaril.Wasm.Wax.Token) : (K ts).length = ts.size := by simp [K]

theorem size_of_drop {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {l r : List Tok} {t : Tok} (h : (K ts).drop i = l ++ t :: r) :
    i + l.length < ts.size := by
  have := congrArg List.length h
  simp only [List.length_drop, List.length_append, List.length_cons, K_length] at this; omega

theorem params_len_le (ps : List SParam) : ps.length ≤ (paramsToks ps).length := by
  match ps with
  | [] => simp [paramsToks]
  | [p] => simp [paramsToks, SParam.toks]
  | p :: q :: rest =>
    have := params_len_le (q :: rest)
    simp only [paramsToks, List.length_append, List.length_cons, SParam.toks] at this ⊢; omega

theorem run_params {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {ps : List SParam} {r : List Tok}
    (h : (K ts).drop i = paramsToks ps ++ .sym ")" :: r) :
    run (commaList ")" param ts.size) ts i = .ok (ps.map SParam.wax, i + (paramsToks ps).length + 1) := by
  have hs := size_of_drop h
  obtain ⟨f, hf⟩ : ∃ f, ts.size = f + 1 := ⟨ts.size - 1, by omega⟩
  cases ps with
  | nil =>
    rw [hf]
    simp only [paramsToks, List.nil_append] at h
    simp only [commaList, run_bind, run_optSym_yes h, ↓reduceIte, run_pure, paramsToks, List.map_nil,
      List.length_nil, Nat.add_zero]
  | cons p rest =>
    have := params_len_le (p :: rest)
    exact run_commaList_params (p :: rest) ts.size i r (by simp) (by omega) h

/-- A function signature: scalar named parameters and at most one scalar result. -/
structure SSig where
  name : String
  params : List SParam
  result : Option SType
  deriving Repr

def SSig.resToks : Option SType → List Tok
  | some t => [.sym "->", .ident t.name]
  | none => []

/-- `fn name ( params ) (-> T)? { }`. -/
def SSig.toks (f : SSig) : List Tok :=
  [.kw "fn", .ident f.name, .sym "("] ++ paramsToks f.params ++ [.sym ")"] ++ SSig.resToks f.result ++
    [.sym "{", .sym "}"]

def SSig.wax (f : SSig) : Silmaril.Wasm.Wax.Field :=
  .func f.name none (some ⟨f.params.map SParam.wax, f.result.toList.map SType.wax⟩) none [] []

end GF

namespace GF

theorem run_read (ts : Array Silmaril.Wasm.Wax.Token) (i : Nat) : run (read : P (Array Silmaril.Wasm.Wax.Token)) ts i = .ok (ts, i) := rfl

theorem run_funcType {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {ps : List SParam} {res : Option SType} {r : List Tok}
    (h : (K ts).drop i = .sym "(" :: (paramsToks ps ++ .sym ")" :: (SSig.resToks res ++ .sym "{" :: r))) :
    run funcType ts i = .ok (⟨ps.map SParam.wax, res.toList.map SType.wax⟩,
      i + 1 + (paramsToks ps).length + 1 + (SSig.resToks res).length) := by
  have h1 := drop_succ h
  have hp := run_params (ps := ps) (r := SSig.resToks res ++ .sym "{" :: r) h1
  have h2 : (K ts).drop (i + 1 + (paramsToks ps).length + 1) = SSig.resToks res ++ .sym "{" :: r := by
    have := drop_add (l := paramsToks ps ++ [.sym ")"]) (r := SSig.resToks res ++ .sym "{" :: r)
      (by rw [h1]; simp)
    simpa [Nat.add_assoc] using this
  simp only [funcType, run_bind, run_expectSym h, run_read, hp]
  cases res with
  | none =>
    simp only [SSig.resToks, List.nil_append] at h2
    simp only [run_optSym_no (s := "->") h2 (by simp), Bool.false_eq_true, ↓reduceIte, run_bind,
      run_pure, Option.toList_none, List.map_nil, SSig.resToks, List.length_nil, Nat.add_zero]
  | some t =>
    simp only [SSig.resToks, List.cons_append] at h2
    have h3 := drop_succ h2
    simp only [run_optSym_yes h2, ↓reduceIte, resultType, run_bind,
      run_optSym_no (s := "(") h3 (by simp), Bool.false_eq_true, run_valType h3, run_pure]
    simp [SSig.resToks]

theorem run_funDecl {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {f : SSig} {r : List Tok}
    (h : (K ts).drop i = .kw "fn" :: .ident f.name :: .sym "(" ::
      (paramsToks f.params ++ .sym ")" :: (SSig.resToks f.result ++ .sym "{" :: r))) :
    run funDecl ts i = .ok ((f.name, none, some ⟨f.params.map SParam.wax, f.result.toList.map SType.wax⟩),
      i + 2 + 1 + (paramsToks f.params).length + 1 + (SSig.resToks f.result).length) := by
  have h1 := drop_succ h
  have h2 := drop_succ h1
  have hft := run_funcType h2
  simp only [funDecl, run_bind, run_expectKw h, run_ident h1, run_isSym h2,
    show (Tok.sym "(" == Tok.sym "!") = false by decide, Bool.false_eq_true, ↓reduceIte,
    run_optSym_no (s := ":") h2 (by simp), run_pure, show (Tok.sym "(" == Tok.sym "(") = true by decide,
    run_map, hft]

end GF

namespace GF

theorem run_bracedBlock_empty {ts : Array Silmaril.Wasm.Wax.Token} {i n : Nat} {r : List Tok}
    (h : (K ts).drop i = .sym "{" :: .sym "}" :: r) :
    run (bracedBlock (n + 1)) ts i = .ok ([], i + 2) := by
  have h1 := drop_succ h
  simp only [bracedBlock, run_bind, run_expectSym h, statementList, run_optSym_yes h1, ↓reduceIte, run_pure]

theorem sig_drop {ts : Array Silmaril.Wasm.Wax.Token} {i : Nat} {f : SSig} {r : List Tok}
    (h : (K ts).drop i = f.toks ++ r) :
    (K ts).drop i = .kw "fn" :: .ident f.name :: .sym "(" ::
      (paramsToks f.params ++ .sym ")" :: (SSig.resToks f.result ++ .sym "{" :: .sym "}" :: r)) := by
  rw [h]; simp [SSig.toks]

theorem sig_len (f : SSig) : f.toks.length =
    2 + 1 + (paramsToks f.params).length + 1 + (SSig.resToks f.result).length + 2 := by
  simp [SSig.toks]; omega

theorem run_field_sig {ts : Array Silmaril.Wasm.Wax.Token} {i n : Nat} {f : SSig} {r : List Tok}
    (h : (K ts).drop i = f.toks ++ r) :
    run (field (n + 1)) ts i = .ok (f.wax, i + f.toks.length) := by
  have h0 := sig_drop h
  have hd := run_funDecl (r := .sym "}" :: r) h0
  have hb : (K ts).drop (i + 2 + 1 + (paramsToks f.params).length + 1 + (SSig.resToks f.result).length) =
      .sym "{" :: .sym "}" :: r := by
    have := drop_add (l := [.kw "fn", .ident f.name, .sym "("] ++ paramsToks f.params ++ [.sym ")"] ++
      SSig.resToks f.result) (r := .sym "{" :: .sym "}" :: r) (by rw [h0]; simp)
    rw [← this]; congr 1; simp; omega
  have hpeek : run peek ts i = .ok (.kw "fn", i) := run_peek h0
  simp only [field, run_bind, hpeek]
  show run (field.definition (n + 1) []) ts i = _
  simp only [field.definition, run_bind, hpeek, hd, run_isSym hb,
    show (Tok.sym "{" == Tok.sym "'") = false by decide, Bool.false_eq_true, ↓reduceIte, run_pure,
    run_bracedBlock_empty hb, SSig.wax, sig_len]
  simp; omega

end GF

namespace GF

def modToks (fs : List SSig) : List Tok := fs.flatMap SSig.toks

theorem run_fields {ts : Array Silmaril.Wasm.Wax.Token} {fuel : Nat} : ∀ (fs : List SSig) (n i : Nat),
    fs.length < n → (K ts).drop i = modToks fs ++ [.eof] →
    ∃ j, run (fields (fuel + 1) n) ts i = .ok (fs.map SSig.wax, j)
  | [], n + 1, i, _, h => by
    simp only [modToks, List.flatMap_nil, List.nil_append] at h
    exact ⟨i, by simp only [fields, run_bind, run_peek h, beq_self_eq_true, ↓reduceIte, run_pure,
      List.map_nil]⟩
  | f :: fs, n + 1, i, hn, h => by
    have h' : (K ts).drop i = f.toks ++ (modToks fs ++ [.eof]) := by simp [modToks, h]
    have h0 := sig_drop h'
    have hfield := run_field_sig (n := fuel) h'
    obtain ⟨j, hj⟩ := run_fields (fuel := fuel) fs n (i + f.toks.length) (by simp at hn; omega) (drop_add h')
    refine ⟨j, ?_⟩
    simp only [fields, run_bind, run_peek h0, show (Tok.kw "fn" == Tok.eof) = false by decide,
      Bool.false_eq_true, ↓reduceIte, run_optSym_no (s := ";") h0 (by simp), hfield, hj, run_pure,
      List.map_cons]

theorem sigs_len_le : ∀ fs : List SSig, fs.length ≤ (modToks fs).length
  | [] => by simp [modToks]
  | f :: fs => by
    have ih := sigs_len_le fs
    have := sig_len f
    simp only [modToks, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

theorem parseTokens_sigs {ts : Array Silmaril.Wasm.Wax.Token} {fs : List SSig} (h : K ts = modToks fs ++ [.eof]) :
    Silmaril.Wasm.Wax.parseTokens ts = .ok (fs.map SSig.wax) := by
  have hlen : fs.length < ts.size + 1 := by
    have := congrArg List.length h
    rw [K_length] at this
    have := sigs_len_le fs
    simp at *; omega
  obtain ⟨j, hj⟩ := run_fields (ts := ts) (fuel := 4 * ts.size + 63) fs (ts.size + 1) 0 hlen (by simp [h])
  have : Silmaril.Wasm.Wax.parseTokens ts = (run (fields (4 * ts.size + 63 + 1) (ts.size + 1)) ts 0).map Prod.fst := rfl
  rw [this, hj]; rfl

end GF
end GFsec



section GLsec
open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Parse
namespace GL

def KL (ts : Array LToken) : List Token := ts.toList.map (·.tok)

def frun {α : Type} (m : P α) (i : Nat) : Except ParseError (α × Nat) := m.run i

theorem frun_bind {α β : Type} (m : P α) (f : α → P β) (i : Nat) :
    frun (m >>= f) i = (match frun m i with
      | .ok (a, j) => frun (f a) j
      | .error e => .error e) := by
  simp only [frun, StateT.run, bind, StateT.bind, Except.bind]
  cases m i <;> rfl

theorem frun_pure {α : Type} (a : α) (i : Nat) : frun (pure a : P α) i = .ok (a, i) := rfl

theorem frun_map {α β : Type} (f : α → β) (m : P α) (i : Nat) :
    frun (f <$> m) i = (match frun m i with
      | .ok (a, j) => .ok (f a, j)
      | .error e => .error e) := by
  simp only [frun, StateT.run, Functor.map, StateT.map]
  cases m i <;> rfl

theorem getElem_of_drop {ts : Array LToken} {i k : Nat} {l : List Token} {t : Token}
    (h : (KL ts).drop i = l) (hk : l[k]? = some t) : ∃ lt, ts[i + k]? = some lt ∧ lt.tok = t := by
  have : (KL ts)[i + k]? = some t := by rw [← List.getElem?_drop, h, hk]
  simp only [KL, List.getElem?_map, Array.getElem?_toList] at this
  cases hts : ts[i + k]? with
  | none => rw [hts] at this; cases this
  | some lt => rw [hts] at this; exact ⟨lt, rfl, Option.some.inj this⟩

theorem frun_peekAt_some {ts : Array LToken} {k i : Nat} {lt : LToken} (h : ts[i + k]? = some lt) :
    frun (peekAt ts k) i = .ok (lt, i) := by
  simp only [frun, peekAt, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Except.bind, pure, Except.pure]
  simp only [h]
  rfl

theorem frun_tokAt {ts : Array LToken} {i k : Nat} {l : List Token} {t : Token}
    (h : (KL ts).drop i = l) (hk : l[k]? = some t) :
    ∃ lt, frun (peekAt ts k) i = .ok (lt, i) ∧ lt.tok = t := by
  obtain ⟨lt, h1, h2⟩ := getElem_of_drop h hk
  exact ⟨lt, frun_peekAt_some h1, h2⟩

theorem frun_peek {ts : Array LToken} {i : Nat} {t : Token} {r : List Token}
    (h : (KL ts).drop i = t :: r) : frun (peek ts) i = .ok (t, i) := by
  obtain ⟨lt, h1, h2⟩ := frun_tokAt (k := 0) h rfl
  simp only [peek, frun_bind, h1, frun_pure, h2]

theorem frun_peek2 {ts : Array LToken} {i : Nat} {t u : Token} {r : List Token}
    (h : (KL ts).drop i = t :: u :: r) : frun (peek2 ts) i = .ok (u, i) := by
  obtain ⟨lt, h1, h2⟩ := frun_tokAt (k := 1) h rfl
  simp only [peek2, frun_bind, h1, frun_pure, h2]

theorem frun_advance {ts : Array LToken} {i : Nat} {t : Token} {r : List Token}
    (h : (KL ts).drop i = t :: r) : ∃ lt, frun (advance ts) i = .ok (lt, i + 1) ∧ lt.tok = t := by
  obtain ⟨lt, h1, h2⟩ := frun_tokAt (k := 0) h rfl
  refine ⟨lt, ?_, h2⟩
  simp only [advance, frun_bind, h1]
  rfl

theorem fdrop_add {ts : Array LToken} {i : Nat} {l r : List Token} (h : (KL ts).drop i = l ++ r) :
    (KL ts).drop (i + l.length) = r := by
  rw [← List.drop_drop, h]; simp

theorem fdrop_succ {ts : Array LToken} {i : Nat} {t : Token} {r : List Token}
    (h : (KL ts).drop i = t :: r) : (KL ts).drop (i + 1) = r := by
  rw [← List.drop_drop, h]; rfl

end GL

namespace GL

theorem frun_accept_yes {ts : Array LToken} {i : Nat} {t : Token} {r : List Token}
    (h : (KL ts).drop i = t :: r) : frun (accept ts t) i = .ok (true, i + 1) := by
  obtain ⟨lt, ha, _⟩ := frun_advance h
  simp only [accept, frun_bind, frun_peek h, beq_self_eq_true, ↓reduceIte, ha, frun_pure]

theorem frun_accept_no {ts : Array LToken} {i : Nat} {t u : Token} {r : List Token}
    (h : (KL ts).drop i = t :: r) (hne : t ≠ u) : frun (accept ts u) i = .ok (false, i) := by
  have : (t == u) = false := by simpa using hne
  simp only [accept, frun_bind, frun_peek h, this, Bool.false_eq_true, ↓reduceIte, frun_pure]

theorem frun_expect {ts : Array LToken} {i : Nat} {t : Token} {r : List Token} {w : String}
    (h : (KL ts).drop i = t :: r) : ∃ lt, frun (expect ts t w) i = .ok (lt, i + 1) := by
  obtain ⟨lt, ha, _⟩ := frun_advance h
  exact ⟨lt, by simp only [expect, frun_bind, frun_peek h, beq_self_eq_true, ↓reduceIte, ha]⟩

theorem frun_ident {ts : Array LToken} {i : Nat} {x : String} {r : List Token}
    (h : (KL ts).drop i = .ident x :: r) : ∃ l, frun (Silmaril.Wasm.Wax.Full.Parse.ident ts) i = .ok (⟨x, l⟩, i + 1) := by
  obtain ⟨lt, h1, h2⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨lt', ha, _⟩ := frun_advance h
  refine ⟨lt.loc, ?_⟩
  simp only [Silmaril.Wasm.Wax.Full.Parse.ident, frun_bind, h1]
  cases lt with
  | mk tok loc =>
    simp only at h2; subst h2
    simp only [frun_bind, ha, frun_pure]

theorem frun_peekAt_any (ts : Array LToken) (k i : Nat) : ∃ lt, frun (peekAt ts k) i = .ok (lt, i) := by
  cases h : ts[i + k]? with
  | some lt => exact ⟨lt, frun_peekAt_some h⟩
  | none =>
    refine ⟨⟨.eof, ⟨ts.back?.map (·.loc.stop) |>.getD 0, ts.back?.map (·.loc.stop) |>.getD 0⟩⟩, ?_⟩
    simp only [frun, peekAt, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      Except.bind, pure, Except.pure]
    simp only [h]
    rfl

theorem frun_startPos (ts : Array LToken) (i : Nat) : ∃ n, frun (startPos ts) i = .ok (n, i) := by
  obtain ⟨lt, h⟩ := frun_peekAt_any ts 0 i
  exact ⟨lt.loc.start, by simp only [startPos, frun_bind, h, frun_pure]⟩

theorem frun_lastStop (ts : Array LToken) (i : Nat) : ∃ n, frun (lastStop ts) i = .ok (n, i) := by
  cases i with
  | zero => exact ⟨0, rfl⟩
  | succ q => exact ⟨_, rfl⟩

theorem frun_spanFrom (ts : Array LToken) (s i : Nat) : ∃ l, frun (spanFrom ts s) i = .ok (l, i) := by
  obtain ⟨n, h⟩ := frun_lastStop ts i
  exact ⟨⟨s, n⟩, by simp only [spanFrom, frun_bind, h, frun_pure]⟩

end GL

namespace GL

inductive SType where
  | i32 | i64 | f32 | f64
  deriving DecidableEq, Repr

def SType.name : SType → String
  | .i32 => "i32" | .i64 => "i64" | .f32 => "f32" | .f64 => "f64"

def SType.full : SType → ValType
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64

theorem frun_valType {ts : Array LToken} {i : Nat} {t : SType} {r : List Token}
    (h : (KL ts).drop i = .ident t.name :: r) : frun (valType ts) i = .ok (t.full, i + 1) := by
  obtain ⟨l, hi⟩ := frun_ident h
  cases t <;> simp only [valType, frun_bind, frun_peek h, hi, frun_pure, SType.name] <;> rfl

structure SParam where
  name : String
  type : SType

def SParam.toks (p : SParam) : List Token := [.ident p.name, .colon, .ident p.type.name]

def paramsToks : List SParam → List Token
  | [] => []
  | [p] => p.toks
  | p :: q :: rest => p.toks ++ .comma :: paramsToks (q :: rest)

/-- What the retraction reads of a parsed parameter. -/
def pview (lp : Located (Option Ident × ValType)) : Option String × ValType :=
  (lp.desc.1.map (·.desc), lp.desc.2)

def SParam.view (p : SParam) : Option String × ValType := (some p.name, p.type.full)

theorem frun_funcParam {ts : Array LToken} {i : Nat} {p : SParam} {r : List Token}
    (h : (KL ts).drop i = p.toks ++ r) :
    ∃ lp, frun (funcParam ts) i = .ok (lp, i + 3) ∧ pview lp = p.view := by
  have h0 : (KL ts).drop i = .ident p.name :: .colon :: .ident p.type.name :: r := by rw [h]; rfl
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨l, hi⟩ := frun_ident h0
  obtain ⟨lt, ha, _⟩ := frun_advance (fdrop_succ h0)
  have hv := frun_valType (fdrop_succ (fdrop_succ h0))
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1)
  refine ⟨⟨(some ⟨p.name, l⟩, p.type.full), sp⟩, ?_, rfl⟩
  simp only [funcParam, frun_bind, hs, frun_peek h0, frun_peek2 h0, hi, ha, hv, hsp, frun_pure]

end GL

namespace GL

abbrev PArr := Array (Located (Option Ident × ValType))

/-- The loop body of `funcType`. -/
def ftBody (ts : Array LToken) : Nat → PArr → P (ForInStep PArr) :=
  fun _ ps => do
    let a ← accept ts .rparen
    if a = true then pure (ForInStep.done ps)
    else do
      let p ← funcParam ts
      let ps := ps.push p
      let c ← accept ts .comma
      if (!c) = true then do
        let _ ← expect ts .rparen "',' or ')'"
        pure (ForInStep.done ps)
      else pure (ForInStep.yield ps)

theorem frun_forIn_cons {β : Type} (f : Nat → β → P (ForInStep β)) (a : Nat) (L : List Nat) (b : β) (i : Nat) :
    frun (forIn (a :: L) b f) i = (match frun (f a b) i with
      | .ok (.done b', j) => .ok (b', j)
      | .ok (.yield b', j) => frun (forIn L b' f) j
      | .error e => .error e) := by
  rw [List.forIn_cons, frun_bind]
  cases frun (f a b) i with
  | error e => rfl
  | ok v => obtain ⟨s, j⟩ := v; cases s <;> rfl

theorem params_loop {ts : Array LToken} : ∀ (ps : List SParam) (acc : PArr) (i : Nat) (L : List Nat)
    (r : List Token), (KL ts).drop i = paramsToks ps ++ .rparen :: r → ps.length < L.length →
    ∃ acc', frun (forIn L acc (ftBody ts)) i = .ok (acc', i + (paramsToks ps).length + 1) ∧
      acc'.toList.map pview = acc.toList.map pview ++ ps.map SParam.view
  | [], acc, i, a :: L, r, h, _ => by
    refine ⟨acc, ?_, by simp⟩
    simp only [paramsToks, List.nil_append] at h
    rw [frun_forIn_cons]
    simp only [ftBody, frun_bind, frun_accept_yes h, ↓reduceIte, frun_pure, paramsToks, List.length_nil]
  | [p], acc, i, a :: L, r, h, _ => by
    have h' : (KL ts).drop i = p.toks ++ .rparen :: r := by simpa [paramsToks] using h
    have hp0 : (KL ts).drop i = .ident p.name :: (.colon :: .ident p.type.name :: .rparen :: r) := by
      rw [h']; rfl
    obtain ⟨lp, hfp, hv⟩ := frun_funcParam h'
    have h3 : (KL ts).drop (i + 3) = .rparen :: r := by
      rw [← List.drop_drop, h']; simp [SParam.toks]
    obtain ⟨lt, he⟩ := frun_expect (w := "',' or ')'") h3
    refine ⟨acc.push lp, ?_, by simp [hv]⟩
    rw [frun_forIn_cons]
    simp only [ftBody, frun_bind, frun_accept_no (u := .rparen) hp0 (by simp), Bool.false_eq_true, ↓reduceIte, hfp,
      frun_accept_no (u := .comma) h3 (by simp), Bool.not_false, he, frun_pure]
    simp [paramsToks, SParam.toks]
  | p :: q :: rest, acc, i, a :: L, r, h, hl => by
    have h' : (KL ts).drop i = p.toks ++ (.comma :: (paramsToks (q :: rest) ++ .rparen :: r)) := by
      simpa [paramsToks] using h
    have hp0 : (KL ts).drop i = .ident p.name :: (.colon :: .ident p.type.name :: .comma ::
        (paramsToks (q :: rest) ++ .rparen :: r)) := by rw [h']; rfl
    obtain ⟨lp, hfp, hv⟩ := frun_funcParam h'
    have h3 : (KL ts).drop (i + 3) = .comma :: (paramsToks (q :: rest) ++ .rparen :: r) := by
      rw [← List.drop_drop, h']; simp [SParam.toks]
    obtain ⟨acc', hrec, hacc⟩ := params_loop (q :: rest) (acc.push lp) (i + 3 + 1) L r (fdrop_succ h3)
      (by simp at hl ⊢; omega)
    refine ⟨acc', ?_, by rw [hacc]; simp [hv]⟩
    rw [frun_forIn_cons]
    simp only [ftBody, frun_bind, frun_accept_no (u := .rparen) hp0 (by simp), Bool.false_eq_true, ↓reduceIte, hfp,
      frun_accept_yes h3, Bool.not_true, frun_pure, hrec]
    simp [paramsToks, SParam.toks]; omega

end GL

namespace GL

theorem funcType_eq (ts : Array LToken) : funcType ts = (do
    let _ ← expect ts .lparen "'('"
    let s ← forIn [:ts.size + 1] (#[] : PArr) (ftBody ts)
    let a ← accept ts .arrow
    if a = true then do
      let results ← resultType ts
      pure { params := s.toList, results := results }
    else pure { params := s.toList, results := [] }) := by
  unfold funcType
  rfl

def resToks : Option SType → List Token
  | some t => [.arrow, .ident t.name]
  | none => []

theorem frun_funcType {ts : Array LToken} {i : Nat} {ps : List SParam} {res : Option SType} {r : List Token}
    (h : (KL ts).drop i = .lparen :: (paramsToks ps ++ .rparen :: (resToks res ++ .lbrace :: r))) :
    ∃ ft, frun (funcType ts) i = .ok (ft, i + 1 + (paramsToks ps).length + 1 + (resToks res).length) ∧
      ft.params.map pview = ps.map SParam.view ∧ ft.results = res.toList.map SType.full := by
  obtain ⟨lt, he⟩ := frun_expect (w := "'('") h
  have h1 := fdrop_succ h
  have hsz : ps.length < ts.size + 1 := by
    have := congrArg List.length h
    simp only [List.length_drop, KL, List.length_map, Array.length_toList, List.length_cons,
      List.length_append] at this
    have : ps.length ≤ (paramsToks ps).length := by
      clear this h h1 he
      induction ps with
      | nil => simp [paramsToks]
      | cons p rest ih =>
        cases rest with
        | nil => simp [paramsToks, SParam.toks]
        | cons q rest' => simp only [paramsToks, List.length_append, List.length_cons, SParam.toks] at ih ⊢; omega
    omega
  obtain ⟨acc, hloop, hacc⟩ := params_loop ps #[] (i + 1) (List.range' 0 (ts.size + 1)) _ h1
    (by simp; omega)
  have h2 : (KL ts).drop (i + 1 + (paramsToks ps).length + 1) = resToks res ++ .lbrace :: r := by
    have := fdrop_add (l := paramsToks ps ++ [.rparen]) (r := resToks res ++ .lbrace :: r)
      (by rw [h1]; simp)
    simpa [Nat.add_assoc] using this
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  rw [funcType_eq]
  cases res with
  | none =>
    refine ⟨{ params := acc.toList, results := [] }, ?_, by simpa using hacc, rfl⟩
    simp only [resToks, List.nil_append] at h2
    simp only [frun_bind, he, Std.Legacy.Range.forIn_eq_forIn_range', hrs, hloop,
      frun_accept_no (u := .arrow) h2 (by simp), Bool.false_eq_true, ↓reduceIte, frun_pure, resToks,
      List.length_nil, Nat.add_zero]
  | some t =>
    simp only [resToks, List.cons_append] at h2
    have h3 := fdrop_succ h2
    have hv := frun_valType h3
    refine ⟨{ params := acc.toList, results := [t.full] }, ?_, by simpa using hacc, rfl⟩
    simp only [frun_bind, he, Std.Legacy.Range.forIn_eq_forIn_range', hrs, hloop,
      frun_accept_yes h2, ↓reduceIte, resultType, frun_peek h3,
      show (Token.ident t.name == Token.lparen) = false by simp, Bool.false_eq_true, hv, frun_pure]
    simp [resToks]

end GL

namespace GL

theorem frun_stmtList_rbrace {ts : Array LToken} {i n : Nat} {r : List Token}
    (h : (KL ts).drop i = .rbrace :: r) : frun (stmtList ts (n + 1)) i = .ok ([], i) := by
  have hsz : 1 ≤ ts.size := by
    have := congrArg List.length h
    simp only [List.length_drop, KL, List.length_map, Array.length_toList, List.length_cons] at this; omega
  obtain ⟨m, hm⟩ : ∃ m, ts.size = m + 1 := ⟨ts.size - 1, by omega⟩
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by simp [Std.Legacy.Range.size]
  simp only [stmtList, frun_bind, Std.Legacy.Range.forIn_eq_forIn_range', hrs]
  rw [hm]
  simp only [List.range'_succ, frun_forIn_cons]
  simp [frun_bind, frun_peek h, frun_pure, startsBlockInstr, startsExpr, liftE, processStmts]
  rfl

end GL

namespace GL

/-- The full-side view of a function signature: name, parameters and results as the
retraction reads them. -/
structure SSig where
  name : String
  params : List SParam
  result : Option SType

def SSig.tail (f : SSig) : List Token :=
  .lparen :: (paramsToks f.params ++ .rparen :: (resToks f.result ++ [.lbrace, .rbrace]))

def SSig.toks (f : SSig) : List Token := .fn :: .ident f.name :: f.tail

theorem frun_funDecl {ts : Array LToken} {i s : Nat} {f : SSig} {r : List Token}
    (h : (KL ts).drop i = .ident f.name :: (f.tail ++ r)) :
    ∃ nm ft, frun (funDecl ts s) i = .ok ((nm, none, some ft, false),
        i + 1 + 1 + (paramsToks f.params).length + 1 + (resToks f.result).length) ∧
      nm.desc = f.name ∧ ft.params.map pview = f.params.map SParam.view ∧
      ft.results = f.result.toList.map SType.full := by
  obtain ⟨l, hi⟩ := frun_ident h
  have h1 := fdrop_succ h
  have h1' : (KL ts).drop (i + 1) = .lparen :: (paramsToks f.params ++ .rparen ::
      (resToks f.result ++ .lbrace :: (.rbrace :: r))) := by rw [h1]; simp [SSig.tail]
  obtain ⟨ft, hft, hp, hr⟩ := frun_funcType h1'
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + (paramsToks f.params).length + 1 + (resToks f.result).length)
  refine ⟨⟨f.name, l⟩, ft, ?_, rfl, hp, hr⟩
  simp only [funDecl, frun_bind, hi, frun_accept_no (u := .bang) h1' (by simp),
    frun_accept_no (u := .colon) h1' (by simp), Bool.false_eq_true, ↓reduceIte, frun_pure,
    frun_peek h1', beq_self_eq_true, frun_map, hft, hsp, Bool.and_false, declSign, liftE, Bool.or_false]

theorem frun_attrList_none {ts : Array LToken} {i n : Nat} {t : Token} {r : List Token}
    (h : (KL ts).drop i = t :: r) (ht : t ≠ .sharp) : frun (attrList ts (n + 1)) i = .ok ([], i) := by
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by simp [Std.Legacy.Range.size]
  have hne : (t != Token.sharp) = true := by simpa using ht
  simp only [attrList, frun_bind, Std.Legacy.Range.forIn_eq_forIn_range', hrs, List.range'_succ,
    frun_forIn_cons]
  simp [frun_peek h, hne, frun_pure]

end GL

namespace GL

/-- What the retraction must read from a parsed signature field. -/
def SigView (f : SSig) (fld : ModuleField Loc) : Prop :=
  ∃ nm ft, fld = .func nm none (some ft) (none, []) [] ∧ nm.desc = f.name ∧
    ft.params.map pview = f.params.map SParam.view ∧ ft.results = f.result.toList.map SType.full

theorem frun_definition {ts : Array LToken} {i n s : Nat} {f : SSig} {r : List Token}
    (h : (KL ts).drop i = f.toks ++ r) :
    ∃ lf, frun (definition ts (n + 1 + 1) s []) i = .ok (lf, i + f.toks.length) ∧ SigView f lf.desc := by
  have h0 : (KL ts).drop i = .fn :: (.ident f.name :: (f.tail ++ r)) := by rw [h]; rfl
  obtain ⟨ds, hds⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h0 rfl
  obtain ⟨lt', ha, _⟩ := frun_advance h0
  obtain ⟨nm, ft, hfd, hn, hp, hr⟩ := frun_funDecl (s := ds) (fdrop_succ h0)
  obtain ⟨j, hj⟩ : ∃ j, j = i + 1 + 1 + 1 + (paramsToks f.params).length + 1 + (resToks f.result).length :=
    ⟨_, rfl⟩
  have hb : (KL ts).drop j = .lbrace :: .rbrace :: r := by
    have := fdrop_add (l := [.fn, .ident f.name, .lparen] ++ paramsToks f.params ++ [.rparen] ++
      resToks f.result) (r := .lbrace :: .rbrace :: r) (by rw [h0]; simp [SSig.tail])
    rw [← this]; congr 1; simp [hj]; omega
  obtain ⟨l1, he1⟩ := frun_expect (w := "'{'") hb
  have hb1 := fdrop_succ hb
  obtain ⟨l2, he2⟩ := frun_expect (w := "'}'") hb1
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts ds (j + 1 + 1)
  refine ⟨⟨.func nm none (some ft) (none, []) [], sp⟩, ?_, ⟨nm, ft, rfl, hn, hp, hr⟩⟩
  have hjlen : j + 1 + 1 = i + f.toks.length := by
    simp [hj, SSig.toks, SSig.tail]; omega
  have hfd' : frun (funDecl ts ds) (i + 1) = .ok ((nm, none, some ft, false), j) := by
    rw [hfd, hj]
  rw [← hjlen]
  simp only [definition, frun_bind, hds, hpk, htok, ha, hfd', frun_peek hb,
    show (Token.lbrace == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte, frun_pure,
    he1, frun_stmtList_rbrace hb1, he2, List.isEmpty_nil, hsp]

end GL

namespace GL

theorem frun_moduleField {ts : Array LToken} {i k : Nat} {f : SSig} {r : List Token}
    (h : (KL ts).drop i = f.toks ++ r) :
    ∃ lf, frun (moduleField ts (k + 1 + 1 + 1)) i = .ok (.plain lf, i + f.toks.length) ∧
      SigView f lf.desc := by
  have h0 : (KL ts).drop i = .fn :: .ident f.name :: .lparen :: (paramsToks f.params ++ .rparen ::
      (resToks f.result ++ .lbrace :: .rbrace :: r)) := by rw [h]; simp [SSig.toks, SSig.tail]
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h0 rfl
  obtain ⟨lf, hdef, hv⟩ := frun_definition (n := k) (s := s) h
  refine ⟨lf, ?_, hv⟩
  simp only [moduleField, frun_bind, hs, frun_peek h0, frun_peek2 h0, hpk2,
    frun_attrList_none (n := k + 1) h0 (by simp), hdef, frun_pure]

/-- The loop body of `fieldList`. -/
def flBody (ts : Array LToken) (n : Nat) : Nat → Array RawField → P (ForInStep (Array RawField)) :=
  fun _ raw => do
    let t ← peek ts
    if (t == Token.semi) = true then do
      let _ ← advance ts
      pure (ForInStep.yield raw)
    else if startsField? t = true then do
      let f ← moduleField ts n
      pure (ForInStep.yield (raw.push f))
    else pure (ForInStep.done raw)

theorem fieldList_eq (ts : Array LToken) (n : Nat) : fieldList ts (n + 1) = (do
    let raw ← forIn [:ts.size + 1] (#[] : Array RawField) (flBody ts n)
    liftE (lowerFields raw.toList)) := by
  simp only [fieldList]
  rfl

/-- Pointwise relation of two lists. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a b as bs} : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

def sigsToks (fs : List SSig) : List Token := fs.flatMap SSig.toks

theorem fields_loop {ts : Array LToken} {k : Nat} : ∀ (fs : List SSig) (acc : Array RawField) (i : Nat)
    (L : List Nat), (KL ts).drop i = sigsToks fs ++ [.eof] → fs.length < L.length →
    ∃ acc' j, frun (forIn L acc (flBody ts (k + 1 + 1 + 1))) i = .ok (acc', j) ∧
      (KL ts).drop j = [.eof] ∧ ∃ lfs : List (Located (ModuleField Loc)),
        acc'.toList = acc.toList ++ lfs.map RawField.plain ∧ All2 (fun f lf => SigView f lf.desc) fs lfs
  | [], acc, i, a :: L, h, _ => by
    simp only [sigsToks, List.flatMap_nil, List.nil_append] at h
    refine ⟨acc, i, ?_, h, [], by simp, .nil⟩
    rw [frun_forIn_cons]
    simp [flBody, frun_bind, frun_peek h, startsField?, frun_pure]
  | f :: fs, acc, i, a :: L, h, hl => by
    have h' : (KL ts).drop i = f.toks ++ (sigsToks fs ++ [.eof]) := by simp [sigsToks, h]
    have h0 : (KL ts).drop i = .fn :: (.ident f.name :: (f.tail ++ (sigsToks fs ++ [.eof]))) := by
      rw [h']; rfl
    obtain ⟨lf, hmf, hv⟩ := frun_moduleField (k := k) h'
    obtain ⟨acc', j, hrec, hj, lfs, hacc, hall⟩ := fields_loop (k := k) fs (acc.push (.plain lf)) (i + f.toks.length) L
      (fdrop_add h') (by simp at hl ⊢; omega)
    refine ⟨acc', j, ?_, hj, lf :: lfs, by rw [hacc]; simp, .cons hv hall⟩
    rw [frun_forIn_cons]
    simp only [flBody, frun_bind, frun_peek h0, show (Token.fn == Token.semi) = false by decide,
      Bool.false_eq_true, ↓reduceIte, show startsField? Token.fn = true by decide, hmf, frun_pure, hrec]

end GL

namespace GL

theorem lowerFields_go_plain : ∀ (l acc : List (Located (ModuleField Loc))),
    lowerFields.go (l.map RawField.plain) acc = .ok (acc.reverse ++ l)
  | [], acc => by simp [lowerFields.go]
  | f :: l, acc => by
    simp only [List.map_cons, lowerFields.go]
    rw [lowerFields_go_plain l (f :: acc)]
    simp

theorem parseTokens_sigs {ts : Array LToken} {fs : List SSig} (h : KL ts = sigsToks fs ++ [.eof]) :
    ∃ y, parseTokens ts = .ok y ∧ All2 (fun f lf => SigView f lf.desc) fs y := by
  have hlen : fs.length < ts.size + 1 := by
    have h1 := congrArg List.length h
    simp only [KL, List.length_map, Array.length_toList, List.length_append, List.length_singleton] at h1
    have : fs.length ≤ (sigsToks fs).length := by
      clear h h1
      induction fs with
      | nil => simp [sigsToks]
      | cons f fs ih => simp only [sigsToks, List.flatMap_cons, List.length_append, List.length_cons,
          SSig.toks] at ih ⊢; omega
    omega
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by simp [Std.Legacy.Range.size]
  obtain ⟨acc', j, hloop, hj, lfs, hacc, hall⟩ := fields_loop (ts := ts) (k := 64 * ts.size + 60) fs #[] 0
    (List.range' 0 (ts.size + 1)) (by simp [h]) (by simp; omega)
  obtain ⟨lt, he⟩ := frun_expect (w := "a module field or the end of the file") hj
  refine ⟨lfs, ?_, hall⟩
  have hfl : 64 * (ts.size + 1) = 64 * ts.size + 60 + 1 + 1 + 1 + 1 := by omega
  have hrun : frun (parseModule ts) 0 = .ok (lfs, j + 1) := by
    simp only [parseModule, frun_bind, hfl, fieldList_eq, Std.Legacy.Range.forIn_eq_forIn_range', hrs,
      hloop, liftE, hacc, List.nil_append, lowerFields, lowerFields_go_plain,
      List.reverse_nil, he, frun_pure]
  show (parseModule ts).run' 0 = _
  have : (parseModule ts).run' 0 = (frun (parseModule ts) 0).map Prod.fst := rfl
  rw [this, hrun]; rfl

end GL
end GLsec



namespace Link

open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile

def tyF : SigType → GF.SType
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64

def tyL : SigType → GL.SType
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64

def pF (p : SigParam) : GF.SParam := ⟨p.name, tyF p.type⟩
def pL (p : SigParam) : GL.SParam := ⟨p.name, tyL p.type⟩

def toGF (f : SigFun) : GF.SSig := ⟨f.name, f.params.map pF, f.result.map tyF⟩
def toGL (f : SigFun) : GL.SSig := ⟨f.name, f.params.map pL, f.result.map tyL⟩

theorem tyF_name (t : SigType) : (tyF t).name = t.name := by cases t <;> rfl
theorem tyL_name (t : SigType) : (tyL t).name = t.name := by cases t <;> rfl
theorem tyF_wax (t : SigType) : (tyF t).wax = t.wax := by cases t <;> rfl

theorem fw_colon : fragWord ":" = .sym ":" := by decide
theorem fw_comma : fragWord "," = .sym "," := by decide
theorem fw_lp : fragWord "(" = .sym "(" := by decide
theorem fw_rp : fragWord ")" = .sym ")" := by decide
theorem fw_arrow : fragWord "->" = .sym "->" := by decide
theorem fw_lb : fragWord "{" = .sym "{" := by decide
theorem fw_rb : fragWord "}" = .sym "}" := by decide
theorem fw_fn : fragWord "fn" = .kw "fn" := by decide

theorem lw_colon : (Lex.fixedTokens.lookup ":").getD Token.eof = .colon := by decide
theorem lw_comma : (Lex.fixedTokens.lookup ",").getD Token.eof = .comma := by decide
theorem lw_lp : (Lex.fixedTokens.lookup "(").getD Token.eof = .lparen := by decide
theorem lw_rp : (Lex.fixedTokens.lookup ")").getD Token.eof = .rparen := by decide
theorem lw_arrow : (Lex.fixedTokens.lookup "->").getD Token.eof = .arrow := by decide
theorem lw_lb : (Lex.fixedTokens.lookup "{").getD Token.eof = .lbrace := by decide
theorem lw_rb : (Lex.fixedTokens.lookup "}").getD Token.eof = .rbrace := by decide
theorem lw_fn : (Lex.fixedTokens.lookup "fn").getD Token.eof = .fn := by decide

theorem frag_params : ∀ ps : List SigParam, (paramsPToks ps).map PTok.frag = GF.paramsToks (ps.map pF)
  | [] => rfl
  | [p] => by simp [paramsPToks, GF.paramsToks, SigParam.ptoks, GF.SParam.toks, PTok.frag, fw_colon, pF, tyF_name]
  | p :: q :: rest => by
    have ih := frag_params (q :: rest)
    simp only [paramsPToks, List.map_append, ih, List.map, GF.paramsToks]
    simp [SigParam.ptoks, GF.SParam.toks, PTok.frag, fw_colon, fw_comma, pF, tyF_name]

theorem full_params : ∀ ps : List SigParam, (paramsPToks ps).map PTok.full = GL.paramsToks (ps.map pL)
  | [] => rfl
  | [p] => by simp [paramsPToks, GL.paramsToks, SigParam.ptoks, GL.SParam.toks, PTok.full, lw_colon, pL, tyL_name]
  | p :: q :: rest => by
    have ih := full_params (q :: rest)
    simp only [paramsPToks, List.map_append, ih, List.map, GL.paramsToks]
    simp [SigParam.ptoks, GL.SParam.toks, PTok.full, lw_colon, lw_comma, pL, tyL_name]

theorem frag_sig (f : SigFun) : f.ptoks.map PTok.frag = (toGF f).toks := by
  cases hr : f.result <;>
  simp [SigFun.ptoks, GF.SSig.toks, toGF, hr, resultPToks, GF.SSig.resToks, PTok.frag, fw_fn, fw_lp,
    fw_rp, fw_arrow, fw_lb, fw_rb, frag_params, tyF_name]

theorem full_sig (f : SigFun) : f.ptoks.map PTok.full = (toGL f).toks := by
  cases hr : f.result <;>
  simp [SigFun.ptoks, GL.SSig.toks, GL.SSig.tail, toGL, hr, resultPToks, GL.resToks, PTok.full, lw_fn,
    lw_lp, lw_rp, lw_arrow, lw_lb, lw_rb, full_params, tyL_name]

theorem frag_sigs (fs : List SigFun) : (sigsPToks fs).map PTok.frag = GF.modToks (fs.map toGF) := by
  simp [sigsPToks, GF.modToks, List.map_flatMap, frag_sig, List.flatMap_map]

theorem full_sigs (fs : List SigFun) : (sigsPToks fs).map PTok.full = GL.sigsToks (fs.map toGL) := by
  simp [sigsPToks, GL.sigsToks, List.map_flatMap, full_sig, List.flatMap_map]

theorem toGF_wax (f : SigFun) : (toGF f).wax = f.wax := by
  simp [GF.SSig.wax, SigFun.wax, toGF, pF, GF.SParam.wax, tyF_wax, Function.comp_def]
  cases f.result <;> simp [tyF_wax]

theorem retract_full (t : SigType) : retractValType (tyL t).full = some t.wax := by cases t <;> rfl

theorem retract_params : ∀ (ps : List SigParam) (lps : List (Located (Option Ident × ValType))),
    lps.map GL.pview = (ps.map pL).map GL.SParam.view →
    lps.mapM (fun p => (retractValType p.desc.2).map fun t => (p.desc.1.map (·.desc), t)) =
      some (ps.map fun p => (some p.name, p.type.wax))
  | [], [], _ => rfl
  | p :: ps, lp :: lps, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [List.mapM_cons, List.map_cons]
    have e1 : lp.desc.2 = (tyL p.type).full := congrArg Prod.snd h1
    have e2 : lp.desc.1.map (·.desc) = some p.name := congrArg Prod.fst h1
    rw [e1, retract_full, e2, retract_params ps lps h2]
    rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem retract_view (f : SigFun) (fld : ModuleField Loc) (h : GL.SigView (toGL f) fld) :
    retractField fld = some f.wax := by
  obtain ⟨nm, ft, rfl, hn, hp, hr⟩ := h
  have hps := retract_params f.params ft.params (by simpa [toGL] using hp)
  have hrs : ft.results.mapM retractValType = some (f.result.toList.map SigType.wax) := by
    rw [hr]; simp only [toGL]; cases f.result <;> simp [retract_full]
  have hft : retractFuncType ft = some ⟨f.params.map (fun p => (some p.name, p.type.wax)),
      f.result.toList.map SigType.wax⟩ := by
    unfold retractFuncType
    rw [hps, hrs]; rfl
  have hri : retractInstrs [] = some [] := by
    unfold retractInstrs; rfl
  simp only [retractField, Option.mapM_some, hft, hri, List.mapM_nil]
  simp [SigFun.wax, hn, toGL]

theorem retract_all : ∀ (fs : List SigFun) (y : Module Loc),
    GL.All2 (fun f lf => GL.SigView f lf.desc) (fs.map toGL) y →
    retractModule y = some (fs.map SigFun.wax)
  | [], [], _ => rfl
  | f :: fs, lf :: y, h => by
    cases h with
    | cons hv hrest =>
      have := retract_all fs y hrest
      simp only [retractModule, List.mapM_cons, retract_view f lf.desc hv] at this ⊢
      rw [this]; rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem norm_sigs (fs : List SigFun) : normModule (fs.map SigFun.wax) = fs.map SigFun.wax := by
  simp [normModule, normField, SigFun.wax, normInstrs]

theorem word_valid : ["fn", "(", ")", ":", ",", "->", "{", "}"].all (fun w => (PTok.word w).valid) = true := by
  decide

theorem types_valid (t : SigType) : (PTok.ident t.name).valid = true := by cases t <;> decide

theorem quoteSafe_noQuote : ∀ ts : List PTok, (∀ t ∈ ts, t ≠ .word "'") → quoteSafe ts = true
  | [], _ => rfl
  | [_], _ => rfl
  | t :: u :: rest, h => by
    simp only [quoteSafe, Bool.and_eq_true]
    refine ⟨?_, quoteSafe_noQuote (u :: rest) (fun v hv => h v (by simp_all))⟩
    have := h t (by simp)
    simp [this]

theorem params_valid : ∀ ps : List SigParam, ps.all (validName ·.name) = true →
    ∀ t ∈ paramsPToks ps, t.valid = true ∧ t ≠ .word "'"
  | [], _ => by simp [paramsPToks]
  | [p], h => by
    simp only [List.all_cons, List.all_nil, Bool.and_true] at h
    intro t ht
    simp only [paramsPToks, SigParam.ptoks, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by simpa [PTok.valid, validName] using h, by simp⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨types_valid _, by simp⟩
  | p :: q :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    intro t ht
    simp only [paramsPToks, SigParam.ptoks, List.cons_append, List.nil_append, List.mem_cons] at ht
    rcases ht with rfl | rfl | rfl | rfl | ht
    · exact ⟨by simpa [PTok.valid, validName] using h.1, by simp⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨types_valid _, by simp⟩
    · exact ⟨by decide, by decide⟩
    · exact params_valid (q :: rest) (by simp [h.2]) t ht

theorem sig_valid (f : SigFun) (hv : f.valid = true) : ∀ t ∈ f.ptoks, t.valid = true ∧ t ≠ .word "'" := by
  simp only [SigFun.valid, Bool.and_eq_true] at hv
  intro t ht
  simp only [SigFun.ptoks, List.mem_append] at ht
  rcases ht with (((h1 | h2) | h3) | h4) | h5
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1
    rcases h1 with rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by simpa [PTok.valid, validName] using hv.1, by simp⟩
    · exact ⟨by decide, by decide⟩
  · exact params_valid f.params hv.2 t h2
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h3
    subst h3; exact ⟨by decide, by decide⟩
  · cases hr : f.result with
    | none => simp [hr, resultPToks] at h4
    | some ty =>
      simp only [hr, resultPToks, List.mem_cons, List.mem_nil_iff, or_false] at h4
      rcases h4 with rfl | rfl
      · exact ⟨by decide, by decide⟩
      · exact ⟨types_valid _, by simp⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h5
    rcases h5 with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩

theorem inProfile_sigs (fs : List SigFun) (hv : fs.all SigFun.valid = true) :
    InProfile (sigsPToks fs) = true := by
  have hall : ∀ t ∈ sigsPToks fs, t.valid = true ∧ t ≠ .word "'" := by
    intro t ht
    simp only [sigsPToks, List.mem_flatMap] at ht
    obtain ⟨f, hf, ht⟩ := ht
    exact sig_valid f (List.all_eq_true.mp hv f hf) t ht
  simp only [InProfile, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun t ht => (hall t ht).1, quoteSafe_noQuote _ (fun t ht => (hall t ht).2)⟩

/-- The legacy fragment parser on a module of signatures. -/
theorem fragment_parse (fs : List SigFun) (hv : fs.all SigFun.valid = true) :
    Silmaril.Wasm.Wax.parseString (spell (sigsPToks fs)) = .ok (fs.map SigFun.wax) := by
  obtain ⟨fts, hl, hk⟩ := frag_lex (inProfile_sigs fs hv)
  have hK : GF.K fts = GF.modToks (fs.map toGF) ++ [.eof] := by
    simp only [GF.K]; rw [hk, frag_sigs]
  have hp := GF.parseTokens_sigs hK
  simp only [List.map_map, Function.comp_def, toGF_wax] at hp
  simp only [Silmaril.Wasm.Wax.parseString, hl, bind, Except.bind, hp]

/-- The full parser on a module of signatures, up to the retraction. -/
theorem full_parse (fs : List SigFun) (hv : fs.all SigFun.valid = true) :
    ∃ y, parseString (spell (sigsPToks fs)) = .ok y ∧ retractModule y = some (fs.map SigFun.wax) := by
  obtain ⟨lts, hl, hk⟩ := full_lex (inProfile_sigs fs hv)
  have hK : GL.KL lts = GL.sigsToks (fs.map toGL) ++ [.eof] := by
    simp only [GL.KL]; rw [hk, full_sigs]
  obtain ⟨y, hp, hall⟩ := GL.parseTokens_sigs hK
  refine ⟨y, ?_, retract_all fs y hall⟩
  simp only [lexString] at hl
  simp only [parseString, parseBytes, hl, hp]

theorem parserAgreesOn_sigs (fs : List SigFun) (hv : fs.all SigFun.valid = true) :
    ParserAgreesOn (spell (sigsPToks fs)) := by
  intro m hm
  rw [fragment_parse fs hv] at hm
  cases hm
  obtain ⟨y, hp, hr⟩ := full_parse fs hv
  exact ⟨y, hp, by rw [hr, norm_sigs]⟩

end Link

end Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs
