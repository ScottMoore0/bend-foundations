namespace BendCore.SupGen.MDL

abbrev Name := Nat

inductive PrimOp where
  | add
  | sub
  | mul
  | eq
  | lt
deriving DecidableEq, Repr

inductive LExpr where
  | var (idx : Nat)
  | const (val : Nat)
  | prim (op : PrimOp) (lhs rhs : LExpr)
  | lam (body : LExpr)
  | app (fn arg : LExpr)
  | ite (cond thn els : LExpr)
  | libRef (name : Name)
deriving DecidableEq, Repr

def LExpr.size : LExpr → Nat
  | .var _ => 1
  | .const _ => 1
  | .prim _ a b => 1 + a.size + b.size
  | .lam b => 1 + b.size
  | .app f a => 1 + f.size + a.size
  | .ite c t e => 1 + c.size + t.size + e.size
  | .libRef _ => 1

def encodeNat : Nat → List Bool
  | 0 => [false]
  | n + 1 => true :: encodeNat n

def decodeNat : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
    match decodeNat rest with
    | some (n, r) => some (n + 1, r)
    | none => none

theorem decodeNat_encodeNat (n : Nat) (rest : List Bool) :
    decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [encodeNat, decodeNat, ih]

def encodePrim : PrimOp → List Bool
  | .add => [false, false]
  | .sub => [false, true]
  | .mul => [true, false]
  | .eq  => [true, true, false]
  | .lt  => [true, true, true]

def decodePrim : List Bool → Option (PrimOp × List Bool)
  | false :: false :: rest => some (.add, rest)
  | false :: true  :: rest => some (.sub, rest)
  | true  :: false :: rest => some (.mul, rest)
  | true  :: true  :: false :: rest => some (.eq, rest)
  | true  :: true  :: true  :: rest => some (.lt, rest)
  | _ => none

theorem decodePrim_encodePrim (op : PrimOp) (rest : List Bool) :
    decodePrim (encodePrim op ++ rest) = some (op, rest) := by
  cases op <;> rfl

def encode : LExpr → List Bool
  | .var i => false :: false :: false :: encodeNat i
  | .const n => false :: false :: true :: encodeNat n
  | .prim op a b => false :: true :: false :: (encodePrim op ++ encode a ++ encode b)
  | .lam b => false :: true :: true :: encode b
  | .app f a => true :: false :: false :: (encode f ++ encode a)
  | .ite c t e => true :: false :: true :: (encode c ++ encode t ++ encode e)
  | .libRef n => true :: true :: false :: encodeNat n

def decodeFuel : Nat → List Bool → Option (LExpr × List Bool)
  | 0, _ => none
  | fuel + 1, bs =>
    match bs with
    | false :: false :: false :: rest =>
      match decodeNat rest with
      | some (i, r) => some (.var i, r)
      | none => none
    | false :: false :: true :: rest =>
      match decodeNat rest with
      | some (n, r) => some (.const n, r)
      | none => none
    | false :: true :: false :: rest =>
      match decodePrim rest with
      | some (op, r1) =>
        match decodeFuel fuel r1 with
        | some (a, r2) =>
          match decodeFuel fuel r2 with
          | some (b, r3) => some (.prim op a b, r3)
          | none => none
        | none => none
      | none => none
    | false :: true :: true :: rest =>
      match decodeFuel fuel rest with
      | some (b, r) => some (.lam b, r)
      | none => none
    | true :: false :: false :: rest =>
      match decodeFuel fuel rest with
      | some (f, r1) =>
        match decodeFuel fuel r1 with
        | some (a, r2) => some (.app f a, r2)
        | none => none
      | none => none
    | true :: false :: true :: rest =>
      match decodeFuel fuel rest with
      | some (c, r1) =>
        match decodeFuel fuel r1 with
        | some (t, r2) =>
          match decodeFuel fuel r2 with
          | some (e, r3) => some (.ite c t e, r3)
          | none => none
        | none => none
      | none => none
    | true :: true :: false :: rest =>
      match decodeNat rest with
      | some (n, r) => some (.libRef n, r)
      | none => none
    | _ => none

def decode (bs : List Bool) : Option (LExpr × List Bool) :=
  decodeFuel bs.length bs

theorem encode_len_pos (e : LExpr) : 0 < (encode e).length := by
  cases e <;> simp [encode]

theorem decodeFuel_encode (e : LExpr) (rest : List Bool) (fuel : Nat)
    (hf : (encode e).length ≤ fuel) :
    decodeFuel fuel (encode e ++ rest) = some (e, rest) := by
  induction e generalizing rest fuel with
  | var i =>
    cases fuel with
    | zero => simp [encode] at hf
    | succ fuel' => simp [encode, decodeFuel, decodeNat_encodeNat]
  | const n =>
    cases fuel with
    | zero => simp [encode] at hf
    | succ fuel' => simp [encode, decodeFuel, decodeNat_encodeNat]
  | prim op a b iha ihb =>
    cases fuel with
    | zero => simp [encode] at hf
    | succ fuel' =>
      have hlen : (encode (.prim op a b)).length =
          3 + (encodePrim op).length + (encode a).length + (encode b).length := by
        simp [encode, List.length_append]; omega
      have ha : (encode a).length ≤ fuel' := by omega
      have hb : (encode b).length ≤ fuel' := by omega
      simp only [encode, List.cons_append, decodeFuel, List.append_assoc, decodePrim_encodePrim,
        iha (encode b ++ rest) fuel' ha, ihb rest fuel' hb]
  | lam b ihb =>
    cases fuel with
    | zero => simp [encode] at hf
    | succ fuel' =>
      have hb : (encode b).length ≤ fuel' := by simp [encode] at hf; omega
      simp only [encode, List.cons_append, decodeFuel]
      rw [ihb rest fuel' hb]
  | app f a ihf iha =>
    cases fuel with
    | zero => simp [encode] at hf
    | succ fuel' =>
      have hlen : (encode (.app f a)).length = 3 + (encode f).length + (encode a).length := by
        simp [encode, List.length_append]; omega
      have hf' : (encode f).length ≤ fuel' := by omega
      have ha' : (encode a).length ≤ fuel' := by omega
      simp only [encode, List.cons_append, decodeFuel, List.append_assoc,
        ihf (encode a ++ rest) fuel' hf', iha rest fuel' ha']
  | ite c t e ihc iht ihe =>
    cases fuel with
    | zero => simp [encode] at hf
    | succ fuel' =>
      have hlen : (encode (.ite c t e)).length =
          3 + (encode c).length + (encode t).length + (encode e).length := by
        simp [encode, List.length_append]; omega
      have hc' : (encode c).length ≤ fuel' := by omega
      have ht' : (encode t).length ≤ fuel' := by omega
      have he' : (encode e).length ≤ fuel' := by omega
      simp only [encode, List.cons_append, decodeFuel, List.append_assoc,
        ihc (encode t ++ (encode e ++ rest)) fuel' hc',
        iht (encode e ++ rest) fuel' ht', ihe rest fuel' he']
  | libRef n =>
    cases fuel with
    | zero => simp [encode] at hf
    | succ fuel' => simp [encode, decodeFuel, decodeNat_encodeNat]

theorem decode_encode_roundtrip (e : LExpr) (rest : List Bool) :
    decode (encode e ++ rest) = some (e, rest) := by
  unfold decode
  apply decodeFuel_encode
  simp [List.length_append]

theorem encode_prefix_free (e1 e2 : LExpr) (rest : List Bool)
    (h : encode e1 ++ rest = encode e2) : e1 = e2 := by
  have h1 := decode_encode_roundtrip e1 rest
  have h2 := decode_encode_roundtrip e2 []
  rw [h] at h1
  rw [List.append_nil] at h2
  rw [h1] at h2
  injection h2 with hpair
  exact congrArg Prod.fst hpair

theorem encode_isPrefix_eq (e1 e2 : LExpr) (h : encode e1 <+: encode e2) : e1 = e2 := by
  rcases h with ⟨rest, hrest⟩
  exact encode_prefix_free e1 e2 rest hrest

def PrefixFree (cs : List (List Bool)) : Prop :=
  cs.Pairwise (fun x y => ¬ (x <+: y) ∧ ¬ (y <+: x))

def kraftWeight (M : Nat) : List (List Bool) → Nat
  | [] => 0
  | c :: cs => 2 ^ (M - c.length) + kraftWeight M cs

private def splitBit (b : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | [] :: cs => splitBit b cs
  | (x :: t) :: cs => if x = b then t :: splitBit b cs else splitBit b cs

private theorem splitBit_mem {b : Bool} {t : List Bool} {cs : List (List Bool)}
    (h : t ∈ splitBit b cs) : (b :: t) ∈ cs := by
  induction cs with
  | nil => simp [splitBit] at h
  | cons c cs ih =>
    cases c with
    | nil =>
      simp only [splitBit] at h
      exact List.mem_cons_of_mem _ (ih h)
    | cons x xs =>
      simp only [splitBit] at h
      split at h
      · rename_i hxb
        subst hxb
        rcases List.mem_cons.mp h with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hmem)
      · exact List.mem_cons_of_mem _ (ih h)

private theorem splitBit_len {b : Bool} {M : Nat} {cs : List (List Bool)}
    (hlen : ∀ c ∈ cs, c.length ≤ M + 1) :
    ∀ t ∈ splitBit b cs, t.length ≤ M := by
  intro t ht
  have hmem := splitBit_mem ht
  have h := hlen (b :: t) hmem
  simp at h
  omega

private theorem cons_prefix_of_prefix {b : Bool} {x y : List Bool}
    (h : x <+: y) : (b :: x) <+: (b :: y) := by
  rcases h with ⟨r, hr⟩
  exact ⟨r, by simp [hr]⟩

private theorem splitBit_prefixFree {b : Bool} {cs : List (List Bool)}
    (hpf : PrefixFree cs) : PrefixFree (splitBit b cs) := by
  induction cs with
  | nil => exact List.Pairwise.nil
  | cons c cs ih =>
    rcases List.pairwise_cons.mp hpf with ⟨hc, hcs⟩
    cases c with
    | nil => exact ih hcs
    | cons x xs =>
      simp only [splitBit]
      split
      · rename_i hxb
        subst hxb
        apply List.pairwise_cons.mpr
        refine ⟨?_, ih hcs⟩
        intro y hy
        have hmem := splitBit_mem hy
        have ⟨h1, h2⟩ := hc (x :: y) hmem
        exact ⟨fun hp => h1 (cons_prefix_of_prefix hp), fun hp => h2 (cons_prefix_of_prefix hp)⟩
      · exact ih hcs

private theorem kraftWeight_split (M : Nat) (cs : List (List Bool))
    (hne : ∀ c ∈ cs, c ≠ []) :
    kraftWeight (M + 1) cs = kraftWeight M (splitBit false cs) + kraftWeight M (splitBit true cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : c ≠ [] := hne c List.mem_cons_self
    have hcs : ∀ x ∈ cs, x ≠ [] := fun x hx => hne x (List.mem_cons_of_mem _ hx)
    cases c with
    | nil => exact absurd rfl hc
    | cons x xs =>
      have ih' := ih hcs
      cases x <;> simp [kraftWeight, splitBit, ih'] <;> omega

private theorem nil_mem_prefixFree_singleton {cs : List (List Bool)}
    (hpf : PrefixFree cs) (hnil : [] ∈ cs) : cs = [[]] := by
  cases cs with
  | nil => cases hnil
  | cons c cs =>
    rcases List.pairwise_cons.mp hpf with ⟨hc, _⟩
    rcases List.mem_cons.mp hnil with rfl | hmem
    · cases cs with
      | nil => rfl
      | cons d ds =>
        have ⟨h1, _⟩ := hc d List.mem_cons_self
        exact absurd ⟨d, rfl⟩ h1
    · have ⟨_, h2⟩ := hc [] hmem
      exact absurd ⟨c, rfl⟩ h2

theorem kraft_sum_le_one (M : Nat) (cs : List (List Bool))
    (hpf : PrefixFree cs) (hlen : ∀ c ∈ cs, c.length ≤ M) :
    kraftWeight M cs ≤ 2 ^ M := by
  induction M generalizing cs with
  | zero =>
    cases cs with
    | nil => simp [kraftWeight]
    | cons c cs =>
      have hc0 : c = [] := by
        have h := hlen c List.mem_cons_self
        cases c with
        | nil => rfl
        | cons _ _ => simp at h
      subst hc0
      have hsing := nil_mem_prefixFree_singleton hpf List.mem_cons_self
      rw [hsing]
      simp [kraftWeight]
  | succ M ih =>
    by_cases hnil : [] ∈ cs
    · have hsing := nil_mem_prefixFree_singleton hpf hnil
      rw [hsing]
      simp [kraftWeight]
    · have hne : ∀ c ∈ cs, c ≠ [] := fun c hc hEq => hnil (hEq ▸ hc)
      rw [kraftWeight_split M cs hne]
      have h0 := ih (splitBit false cs) (splitBit_prefixFree hpf) (splitBit_len hlen)
      have h1 := ih (splitBit true cs) (splitBit_prefixFree hpf) (splitBit_len hlen)
      have hpow : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by rw [Nat.pow_succ]; omega
      omega

theorem prefixFree_encode_map (es : List LExpr) (hnd : es.Nodup) :
    PrefixFree (es.map encode) := by
  induction es with
  | nil => exact List.Pairwise.nil
  | cons e es ih =>
    rcases List.pairwise_cons.mp hnd with ⟨he, hes⟩
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih hes⟩
    intro c hc
    rcases List.mem_map.mp hc with ⟨e', he', rfl⟩
    have hneq : e ≠ e' := he e' he'
    exact ⟨fun hp => hneq (encode_isPrefix_eq e e' hp),
           fun hp => hneq (encode_isPrefix_eq e' e hp).symm⟩

theorem kraft_lexpr_sum_le_one (M : Nat) (es : List LExpr)
    (hnd : es.Nodup) (hlen : ∀ e ∈ es, (encode e).length ≤ M) :
    kraftWeight M (es.map encode) ≤ 2 ^ M := by
  apply kraft_sum_le_one M (es.map encode) (prefixFree_encode_map es hnd)
  intro c hc
  rcases List.mem_map.mp hc with ⟨e, he, rfl⟩
  exact hlen e he

inductive LVal where
  | nat (n : Nat)
  | clo (env : List LVal) (body : LExpr)
deriving Repr

def evalPrim : PrimOp → Nat → Nat → Nat
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .eq,  a, b => if a = b then 1 else 0
  | .lt,  a, b => if a < b then 1 else 0

def LVal.toNat : LVal → Nat
  | .nat n => n
  | .clo _ _ => 0

def evalFuel : Nat → List LVal → LExpr → LVal
  | 0, _, _ => .nat 0
  | fuel + 1, env, e =>
    match e with
    | .var i => env.getD i (.nat 0)
    | .const n => .nat n
    | .prim op a b =>
      let va := (evalFuel fuel env a).toNat
      let vb := (evalFuel fuel env b).toNat
      .nat (evalPrim op va vb)
    | .lam body => .clo env body
    | .app f a =>
      let va := evalFuel fuel env a
      match evalFuel fuel env f with
      | .clo cenv body => evalFuel fuel (va :: cenv) body
      | .nat n => .nat n
    | .ite c t f =>
      match evalFuel fuel env c with
      | .nat 0 => evalFuel fuel env f
      | _ => evalFuel fuel env t
    | .libRef _ => .nat 0

inductive EvalRel : Nat → List LVal → LExpr → LVal → Prop where
  | zero (env : List LVal) (e : LExpr) : EvalRel 0 env e (.nat 0)
  | var (k : Nat) (env : List LVal) (i : Nat) :
      EvalRel (k + 1) env (.var i) (env.getD i (.nat 0))
  | const (k : Nat) (env : List LVal) (n : Nat) :
      EvalRel (k + 1) env (.const n) (.nat n)
  | prim (k : Nat) (env : List LVal) (op : PrimOp) (a b : LExpr) (va vb : LVal) :
      EvalRel k env a va → EvalRel k env b vb →
      EvalRel (k + 1) env (.prim op a b) (.nat (evalPrim op va.toNat vb.toNat))
  | lam (k : Nat) (env : List LVal) (body : LExpr) :
      EvalRel (k + 1) env (.lam body) (.clo env body)
  | appClo (k : Nat) (env cenv : List LVal) (f a body : LExpr) (va vr : LVal) :
      EvalRel k env a va → EvalRel k env f (.clo cenv body) →
      EvalRel k (va :: cenv) body vr →
      EvalRel (k + 1) env (.app f a) vr
  | appNat (k : Nat) (env : List LVal) (f a : LExpr) (va : LVal) (n : Nat) :
      EvalRel k env a va → EvalRel k env f (.nat n) →
      EvalRel (k + 1) env (.app f a) (.nat n)
  | iteZero (k : Nat) (env : List LVal) (c t e : LExpr) (ve : LVal) :
      EvalRel k env c (.nat 0) → EvalRel k env e ve →
      EvalRel (k + 1) env (.ite c t e) ve
  | iteNz (k : Nat) (env : List LVal) (c t e : LExpr) (vc vt : LVal) :
      EvalRel k env c vc → vc ≠ .nat 0 → EvalRel k env t vt →
      EvalRel (k + 1) env (.ite c t e) vt
  | libRef (k : Nat) (env : List LVal) (n : Name) :
      EvalRel (k + 1) env (.libRef n) (.nat 0)

theorem evalFuel_spec (fuel : Nat) (env : List LVal) (e : LExpr) :
    EvalRel fuel env e (evalFuel fuel env e) := by
  induction fuel generalizing env e with
  | zero => exact EvalRel.zero env e
  | succ k ih =>
    cases e with
    | var i => exact EvalRel.var k env i
    | const n => exact EvalRel.const k env n
    | prim op a b => exact EvalRel.prim k env op a b _ _ (ih env a) (ih env b)
    | lam body => exact EvalRel.lam k env body
    | app f a =>
      simp only [evalFuel]
      have ha := ih env a
      have hf := ih env f
      cases hfv : evalFuel k env f with
      | nat n =>
        rw [hfv] at hf
        exact EvalRel.appNat k env f a _ n ha hf
      | clo cenv body =>
        rw [hfv] at hf
        exact EvalRel.appClo k env cenv f a body _ _ ha hf (ih (evalFuel k env a :: cenv) body)
    | ite c t e =>
      simp only [evalFuel]
      have hc := ih env c
      cases hcv : evalFuel k env c with
      | nat n =>
        cases n with
        | zero =>
          rw [hcv] at hc
          exact EvalRel.iteZero k env c t e _ hc (ih env e)
        | succ m =>
          rw [hcv] at hc
          exact EvalRel.iteNz k env c t e _ _ hc (by intro h; cases h) (ih env t)
      | clo cenv body =>
        rw [hcv] at hc
        exact EvalRel.iteNz k env c t e _ _ hc (by intro h; cases h) (ih env t)
    | libRef n => exact EvalRel.libRef k env n

theorem evalRel_det {fuel : Nat} {env : List LVal} {e : LExpr} {v1 v2 : LVal}
    (h1 : EvalRel fuel env e v1) (h2 : EvalRel fuel env e v2) : v1 = v2 := by
  induction h1 generalizing v2 with
  | zero => cases h2; rfl
  | var => cases h2; rfl
  | const => cases h2; rfl
  | prim _ _ _ _ _ _ _ _ _ iha ihb =>
    cases h2 with
    | prim _ _ _ _ _ _ _ ha2 hb2 =>
      rw [iha ha2, ihb hb2]
  | lam => cases h2; rfl
  | appClo _ _ _ _ _ _ _ _ _ _ _ iha ihf ihr =>
    cases h2 with
    | appClo _ _ _ _ _ _ _ _ ha2 hf2 hr2 =>
      have hfeq := ihf hf2
      injection hfeq with hcenv hbody
      subst hcenv; subst hbody
      rw [← iha ha2] at hr2
      exact ihr hr2
    | appNat _ _ _ _ _ _ _ hf2 =>
      exact absurd (ihf hf2) (by intro h; cases h)
  | appNat _ _ _ _ _ _ _ _ _ ihf =>
    cases h2 with
    | appNat _ _ _ _ _ _ _ hf2 =>
      have hfeq := ihf hf2
      injection hfeq with hn
      rw [hn]
    | appClo _ _ _ _ _ _ _ _ _ hf2 _ =>
      exact absurd (ihf hf2) (by intro h; cases h)
  | iteZero _ _ _ _ _ _ _ _ ihc ihe =>
    cases h2 with
    | iteZero _ _ _ _ _ _ _ he2 => exact ihe he2
    | iteNz _ _ _ _ _ _ _ hc2 hnz _ =>
      exact absurd (ihc hc2).symm hnz
  | iteNz _ _ _ _ _ _ _ _ hnz _ ihc iht =>
    cases h2 with
    | iteNz _ _ _ _ _ _ _ _ _ ht2 => exact iht ht2
    | iteZero _ _ _ _ _ _ hc2 _ => exact absurd (ihc hc2) hnz
  | libRef => cases h2; rfl

def ealBudget (e : LExpr) : Nat := e.size + 8

def evalTotal (e : LExpr) : LVal := evalFuel (ealBudget e) [] e

theorem eal_synthesis_total (e : LExpr) :
    ∃ v : LVal, evalTotal e = v ∧ EvalRel (ealBudget e) [] e v :=
  ⟨evalTotal e, rfl, evalFuel_spec (ealBudget e) [] e⟩

theorem eal_encoded_synthesis_total (e : LExpr) :
    decode (encode e) = some (e, []) ∧
    ∃ v : LVal, evalTotal e = v ∧ EvalRel (ealBudget e) [] e v := by
  refine ⟨?_, eal_synthesis_total e⟩
  simpa using decode_encode_roundtrip e []

abbrev Dataset := List (Nat × Nat)

def runProg (fuel : Nat) (prog : LExpr) (x : Nat) : Nat :=
  (evalFuel fuel [] (.app prog (.const x))).toNat

def residualBits (fuel : Nat) (prog : LExpr) : Dataset → Nat
  | [] => 0
  | (x, y) :: rest =>
    (if runProg fuel prog x = y then 0 else (encodeNat y).length) + residualBits fuel prog rest

def mdlScore (fuel : Nat) (prog : LExpr) (data : Dataset) : Nat :=
  (encode prog).length + residualBits fuel prog data

theorem residualBits_eq_zero {fuel : Nat} {prog : LExpr} {data : Dataset}
    (hfit : ∀ p ∈ data, runProg fuel prog p.1 = p.2) :
    residualBits fuel prog data = 0 := by
  induction data with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    have hp : runProg fuel prog x = y := hfit (x, y) List.mem_cons_self
    have hrest : ∀ q ∈ rest, runProg fuel prog q.1 = q.2 :=
      fun q hq => hfit q (List.mem_cons_of_mem _ hq)
    simp [residualBits, hp, ih hrest]

theorem mdl_score_sound (fuel : Nat) (prog : LExpr) (data : Dataset)
    (hfit : ∀ p ∈ data, runProg fuel prog p.1 = p.2) :
    mdlScore fuel prog data = (encode prog).length ∧
    decode (encode prog) = some (prog, []) ∧
    ∀ p ∈ data, runProg fuel prog p.1 = p.2 := by
  refine ⟨?_, ?_, hfit⟩
  · unfold mdlScore
    rw [residualBits_eq_zero hfit, Nat.add_zero]
  · simpa using decode_encode_roundtrip prog []

def linearLaw (a b : Nat) : LExpr :=
  .lam (.prim .add (.prim .mul (.const a) (.var 0)) (.const b))

def linearData (a b N : Nat) : Dataset :=
  (List.range N).map (fun x => (x, a * x + b))

theorem runProg_linearLaw (a b x fuel : Nat) (hf : 5 ≤ fuel) :
    runProg fuel (linearLaw a b) x = a * x + b := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 5 := ⟨fuel - 5, by omega⟩
  simp [runProg, linearLaw, evalFuel, evalPrim, LVal.toNat]

theorem mdl_general_law_constant (a b N fuel : Nat) (hf : 5 ≤ fuel) :
    mdlScore fuel (linearLaw a b) (linearData a b N) = (encode (linearLaw a b)).length := by
  have hfit : ∀ p ∈ linearData a b N, runProg fuel (linearLaw a b) p.1 = p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨x, _, rfl⟩
    exact runProg_linearLaw a b x fuel hf
  exact (mdl_score_sound fuel (linearLaw a b) (linearData a b N) hfit).1

def lookupBody : Dataset → LExpr
  | [] => .const 0
  | (x, y) :: rest =>
    .ite (.prim .eq (.var 0) (.const x)) (.const y) (lookupBody rest)

def lookupTable (data : Dataset) : LExpr := .lam (lookupBody data)

theorem encodeNat_len_pos (n : Nat) : 1 ≤ (encodeNat n).length := by
  cases n <;> simp [encodeNat]

theorem lookupBody_bitlen_ge (data : Dataset) :
    16 * data.length ≤ (encode (lookupBody data)).length := by
  induction data with
  | nil => simp [lookupBody, encode]
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    have hx := encodeNat_len_pos x
    have hy := encodeNat_len_pos y
    simp only [lookupBody, encode, encodePrim, List.length_cons, List.length_append, encodeNat]
    omega

theorem lookupTable_bitlen_omega_N (data : Dataset) :
    16 * data.length ≤ (encode (lookupTable data)).length := by
  have h := lookupBody_bitlen_ge data
  simp only [lookupTable, encode, List.length_cons]
  omega

theorem mdl_prefers_general_law (a b fuel : Nat) (hf : 5 ≤ fuel) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      mdlScore fuel (linearLaw a b) (linearData a b N) <
      mdlScore fuel (lookupTable (linearData a b N)) (linearData a b N) := by
  refine ⟨(encode (linearLaw a b)).length + 1, ?_⟩
  intro N hN
  rw [mdl_general_law_constant a b N fuel hf]
  have htab := lookupTable_bitlen_omega_N (linearData a b N)
  have hlen : (linearData a b N).length = N := by simp [linearData]
  rw [hlen] at htab
  unfold mdlScore
  omega

theorem mdl_prefers_general_law_any_table (a b fuel : Nat) (hf : 5 ≤ fuel) :
    ∃ C : Nat, ∀ (N : Nat) (mem : LExpr), C < (encode mem).length →
      mdlScore fuel (linearLaw a b) (linearData a b N) <
      mdlScore fuel mem (linearData a b N) := by
  refine ⟨(encode (linearLaw a b)).length, ?_⟩
  intro N mem hmem
  rw [mdl_general_law_constant a b N fuel hf]
  unfold mdlScore
  omega

end BendCore.SupGen.MDL
