import BendCore.Termination.LexGuard

open Quan Term

-- Reduction
-- ---------

def Term.Closed (t : Term) : Prop :=
  ∀ s : Subst, Term.sub s t = t

-- every def's body is closed
def Book.Closed (bk : Book) : Prop :=
  ∀ k d, Book.get bk k = some d → Term.Closed d.v

-- δ unfolds only a closed body, so Par commutes with substitution
inductive Par (bk : Book) : Term → Term → Prop
  | var   : Par bk (Var i) (Var i)
  | ref   : Par bk (Ref k) (Ref k)
  | ann   : Par bk x x' → Par bk T T' → Par bk (Ann x T) (Ann x' T')
  | lett  : Par bk v v' → Par bk f f' → Par bk (Let q v f) (Let q v' f')
  | typ   : Par bk q q' → Par bk (Typ q) (Typ q')
  | min   : Par bk a a' → Par bk b b' → Par bk (Min a b) (Min a' b')
  | all   : Par bk A A' → Par bk B B' → Par bk (All q A B) (All q A' B')
  | lam   : Par bk f f' → (p = q ∨ p = q.lin) → Par bk (Lam q f) (Lam p f')
  | app   : Par bk f f' → Par bk x x' → Par bk (App q f x) (App q f' x')
  | sig   : Par bk A A' → Par bk B B' → Par bk (Sig q A B) (Sig q A' B')
  | tup   : Par bk a a' → Par bk b b' → Par bk (Tup q a b) (Tup q a' b')
  | prj   : Par bk h h' → Par bk (Prj h) (Prj h')
  | enu   : Par bk (Enu ks) (Enu ks)
  | lab   : Par bk (Lab k) (Lab k)
  | mat   : Par bk h h' → Par bk m m' → Par bk (Mat k h m) (Mat k h' m')
  | efq   : Par bk Efq Efq
  | eql   : Par bk a a' → Par bk b b' → Par bk T T' →
            Par bk (Eql a b T) (Eql a' b' T')
  | rfl   : Par bk Rfl Rfl
  | rwt   : Par bk e e' → Par bk P P' → Par bk f f' →
            Par bk (Rwt e P f) (Rwt e' P' f')
  | delta : Book.get bk k = some d → Term.Closed d.v → Par bk (Ref k) d.v
  | unann : Par bk x x' → Par bk (Ann x T) x'
  | unlet : Par bk v v' → Par bk f f' → Par bk (Let q v f) (Term.inst f' v')
  | beta  : Par bk f f' → Par bk x x' →
            Par bk (App q (Lam p f) x) (Term.inst f' x')
  | split : Par bk h h' → Par bk a a' → Par bk b b' →
            Par bk (App q (Prj h) (Tup r a b))
              (App q (App (Quan.fld r q) h' a') b')
  | hit   : Par bk h h' → Par bk (App q (Mat k h m) (Lab k)) h'
  | miss  : j ≠ k → Par bk m m' →
            Par bk (App q (Mat k h m) (Lab j)) (App q m' (Lab j))
  | cast  : Par bk f f' → Par bk (Rwt Rfl P f) f'
  | meet  : Par bk a a' → Par bk b b' → Par bk (Min a b) (Term.qmin a' b')

inductive Pars (bk : Book) : Term → Term → Prop
  | refl : Pars bk t t
  | step : Par bk t u → Pars bk u v → Pars bk t v

def Conv (bk : Book) (a b : Term) : Prop :=
  ∃ c, Pars bk a c ∧ Pars bk b c

-- U fits T: they convert; or they are kinds *(g) and *(h), and g is .Q2
-- wherever h is; or enums, U's labels among T's; or ∀s at one quantity,
-- T's domain fitting U's and U's codomain T's; or by a term between
inductive Fits (bk : Book) : Term → Term → Prop
  | conv  : Conv bk U T → Fits bk U T
  | typ   : (∀ σ, Conv bk (Term.sub σ h) (Lab "Q2") → Conv bk (Term.sub σ g) (Lab "Q2")) →
            Fits bk (Typ g) (Typ h)
  | enu   : ks ⊆ js → Fits bk (Enu ks) (Enu js)
  | all   : Fits bk C A → Fits bk B D → Fits bk (All q A B) (All q C D)
  | trans : Fits bk U M → Fits bk M T → Fits bk U T

-- Typing
-- ------

inductive Typed (bk : Book) : List Term → Term → Term → Prop
  | var  : Γ[i]? = some A → Typed bk Γ (Var i) (Term.ren (· + (i + 1)) A)
  -- any instance of a def's type: a checked def's type is closed
  | ref  : Book.get bk k = some d → Typed bk Γ (Ref k) (Term.sub σ d.T)
  | ann  : Typed bk Γ T T1 → Typed bk Γ x T → Typed bk Γ (Ann x T) T
  | lett : Typed bk Γ v V → (q = Q2 → Typed bk Γ V T2) →
           Typed bk Γ (Term.inst f v) T → Typed bk Γ (Let q v f) T
  | typ  : Typed bk Γ q (Enu QS) → Typed bk Γ (Typ q) T1
  | min  : Typed bk Γ a (Enu QS) → Typed bk Γ b (Enu QS) → Typed bk Γ (Min a b) (Enu QS)
  | all  : Typed bk Γ A (Term.kindof q T1) → Typed bk (A :: Γ) B T1 →
           Typed bk Γ (All q A B) T1
  | lam  : p.live = q.live → (q = Q2 → Typed bk Γ A T2) →
           Typed bk (A :: Γ) f B → Typed bk Γ (Lam q f) (All p A B)
  | app  : Typed bk Γ f (All q A B) → Typed bk Γ x A →
           Typed bk Γ (App q f x) (Term.inst B x)
  | sig  : Typed bk Γ A (Term.kindof q (Typ g)) → Typed bk (A :: Γ) B (Typ (Term.ren Nat.succ g)) →
           Typed bk Γ (Sig q A B) (Typ g)
  | tup  : Typed bk Γ a A → Typed bk Γ b (Term.inst B a) →
           Typed bk Γ (Tup q a b) (Sig q A B)
  | prj  : q.live = true →
           Typed bk Γ h
             (All (Quan.fld r q) A (All q B (Term.sub (Subst.tup r) P))) →
           Typed bk Γ (Prj h) (All q (Sig r A B) P)
  | enu  : Typed bk Γ (Enu ks) T2
  | lab  : k ∈ ks → Typed bk Γ (Lab k) (Enu ks)
  | mat  : q.live = true → k ∈ ks → Typed bk Γ h (Term.inst P (Lab k)) →
           Typed bk Γ m (All q (Enu (ks.erase k)) P) →
           Typed bk Γ (Mat k h m) (All q (Enu ks) P)
  | efq  : q.live = true → Typed bk Γ Efq (All q (Enu []) P)
  | eql  : Typed bk Γ T T1 → Typed bk Γ a T → Typed bk Γ b T →
           Typed bk Γ (Eql a b T) T2
  | rfl  : Conv bk a b → Typed bk Γ Rfl (Eql a b T)
  | rwt  : Typed bk Γ e (Eql a b A) →
           Typed bk (Eql (Term.ren Nat.succ a) (Var 0) (Term.ren Nat.succ A) :: A :: Γ) P T1 →
           Fits bk (Term.inst (Term.inst P (Term.ren Nat.succ e)) b) T →
           Typed bk Γ f (Term.inst (Term.inst P Rfl) a) → Typed bk Γ (Rwt e P f) T
  | conv : Typed bk Γ t U → Fits bk U T → Typed bk Γ t T

-- every def's type is a type and its closed body has it
def Book.WellTyped (bk : Book) : Prop :=
  ∀ k d, Book.get bk k = some d →
    Typed bk [] d.T T1 ∧ Typed bk [] d.v d.T ∧ Term.Closed d.v

-- every def is closed, and its case tree passed the live check at its
-- index
def Book.Live (bk : Book) : Prop :=
  Book.Closed bk ∧ ∀ k i d, Book.index bk k = some i → Book.get bk k = some d →
    Term.tree ⟨bk, i, [], [], []⟩ [] d.v = true

-- a live term outside the book: it may call any def
def Term.Live (bk : Book) (t : Term) : Prop :=
  Term.live ⟨bk, bk.length, [], [], []⟩ true t = true

-- Evaluation
-- ----------

-- Data: the live part holds labels, proofs and pairs, no λ, no call
inductive Data : Term → Prop
  | lab : Data (Lab k)
  | rfl : Data Rfl
  | tup : (q.live = true → Data a) → Data b → Data (Tup q a b)

-- a def's case tree walked on a spine, with an environment e for the
-- variables its λs bind: some leaf (under e, on the rest of the spine)
-- when it leaves the tree, none when it needs more arguments; the
-- walk never enters a substituted term, and never runs a dead part
inductive Walk (bk : Book) : Term → Env → List Arg → Option Term → Prop
  | lam  : p.live = q.live → (p = Q2 → Data x) →
           Walk bk f (x :: e) xs o → Walk bk (Lam p f) e ((q, x) :: xs) o
  | prj  : q.live = true →
           Walk bk h e ((Quan.fld r q, a) :: (q, b) :: xs) o →
           Walk bk (Prj h) e ((q, Tup r a b) :: xs) o
  | hit  : q.live = true → Walk bk h e xs o →
           Walk bk (Mat k h m) e ((q, Lab k) :: xs) o
  | miss : q.live = true → j ≠ k → Walk bk m e ((q, Lab j) :: xs) o →
           Walk bk (Mat k h m) e ((q, Lab j) :: xs) o
  | app  : Term.node (App q f (Var v)) = true →
           Walk bk f e ((q, Env.sub e v) :: xs) o →
           Walk bk (App q f (Var v)) e xs o
  | need : Term.takes t = true → Walk bk t e [] none
  | done : Term.node t = false →
           Walk bk t e xs (some (Term.spine (Term.sub (Env.sub e) t) xs))

mutual

inductive Value (bk : Book) : Term → Prop
  | lam  : Value bk (Lam q f)
  | prj  : Value bk (Prj h)
  | mat  : Value bk (Mat k h m)
  | efq  : Value bk Efq
  | lab  : Value bk (Lab k)
  | rfl  : Value bk Rfl
  | typ  : Value bk (Typ q)
  | all  : Value bk (All q A B)
  | sig  : Value bk (Sig q A B)
  | enu  : Value bk (Enu ks)
  | eql  : Value bk (Eql a b T)
  | tup  : (q.live = true → Value bk a) → Value bk b → Value bk (Tup q a b)
  | call : Book.get bk k = some d → Values bk xs → Walk bk d.v [] xs none →
           Value bk (Term.spine (Ref k) xs)

-- every live argument is a value
inductive Values (bk : Book) : List Arg → Prop
  | nil  : Values bk []
  | cons : (q.live = true → Value bk x) → Values bk xs →
           Values bk ((q, x) :: xs)

end

-- call-by-value evaluation of the live part
inductive Eval (bk : Book) : Term → Term → Prop
  | ann   : Eval bk (Ann x T) x
  | app_f : Eval bk f f' → Eval bk (App q f x) (App q f' x)
  | app_x : Value bk f → q.live = true → Eval bk x x' →
            Eval bk (App q f x) (App q f x')
  | beta  : p.live = q.live → (q.live = true → Value bk x) →
            (p = Q2 → Data x) → Eval bk (App q (Lam p f) x) (Term.inst f x)
  | split : q.live = true → Value bk (Tup r a b) →
            Eval bk (App q (Prj h) (Tup r a b))
              (App q (App (Quan.fld r q) h a) b)
  | hit   : q.live = true → Eval bk (App q (Mat k h m) (Lab k)) h
  | miss  : q.live = true → j ≠ k →
            Eval bk (App q (Mat k h m) (Lab j)) (App q m (Lab j))
  | call  : Book.get bk k = some d → Values bk xs → Walk bk d.v [] xs (some t) →
            Eval bk (Term.spine (Ref k) xs) t
  | lett  : q.live = true → Eval bk v v' → Eval bk (Let q v f) (Let q v' f)
  | unlet : (q.live = true → Value bk v) → (q = Q2 → Data v) →
            Eval bk (Let q v f) (Term.inst f v)
  | tup_a : q.live = true → Eval bk a a' → Eval bk (Tup q a b) (Tup q a' b)
  | tup_b : (q.live = true → Value bk a) → Eval bk b b' →
            Eval bk (Tup q a b) (Tup q a b')
  | rwt   : Eval bk e e' → Eval bk (Rwt e P f) (Rwt e' P f)
  | cast  : Eval bk (Rwt Rfl P f) f
  | min_a : Eval bk a a' → Eval bk (Min a b) (Min a' b)
  | min_b : Value bk a → Eval bk b b' → Eval bk (Min a b) (Min a b')
  | meet  : i ∈ QS → j ∈ QS → Eval bk (Min (Lab i) (Lab j)) (Term.qmin (Lab i) (Lab j))

-- Claims
-- ------

-- The main claim: no def of a checked book has type Empty (<>), even
-- up to conversion, so no checked def proves False. The claims below
-- are the steps of its proof.
def Claim.consistent : Prop :=
  ∀ bk k d, Book.check bk = .ok () → Book.get bk k = some d →
    ¬ Conv bk d.T (Enu [])

-- the checker is sound for the declarative theory and the live check
def Claim.sound : Prop :=
  ∀ bk, Book.check bk = .ok () → Book.WellTyped bk ∧ Book.Live bk

-- parallel reduction is confluent (Takahashi)
def Claim.confluent : Prop :=
  ∀ bk a b c, Pars bk a b → Pars bk a c → ∃ d, Pars bk b d ∧ Pars bk c d

-- subject reduction, anywhere, dead parts included
def Claim.sr : Prop :=
  ∀ bk Γ t u T, Book.WellTyped bk → Typed bk Γ t T → Par bk t u → Typed bk Γ u T

-- a closed typed term is a value, or it steps
def Claim.progress : Prop :=
  ∀ bk t T, Book.WellTyped bk → Book.Live bk → Typed bk [] t T →
    Value bk t ∨ ∃ u, Eval bk t u

-- live evaluation terminates; no types needed
def Claim.halts : Prop :=
  ∀ bk t, Book.Live bk → Term.Closed t → Term.Live bk t →
    Acc (fun u t => Eval bk t u) t

-- no value has type <>
def Claim.empty : Prop :=
  ∀ bk t, Book.WellTyped bk → Value bk t → ¬ Typed bk [] t (Enu [])

-- a closed live term typed at {a == b} has convertible sides: a checked
-- law's proof on closed values makes its sides convert, in Part 2's
-- theory, where opaque defs unfold to their models
def Claim.adequate : Prop :=
  ∀ bk t T a b A, Book.check bk = .ok () → Term.Closed t → Term.Live bk t →
    Typed bk [] t T → Conv bk T (Eql a b A) → Conv bk a b
