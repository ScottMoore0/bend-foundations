namespace SupGen.Superposition

abbrev Label := Nat

inductive STerm where
  | var (idx : Nat)
  | lit (n : Nat)
  | nil
  | lam (body : STerm)
  | add (a b : STerm)
  | sub (a b : STerm)
  | cons (h t : STerm)
  | app (f a : STerm)
  | ifz (c t e : STerm)
  | matchList (xs nCase cCase : STerm)
  deriving DecidableEq, Repr

inductive SupTerm where
  | var (idx : Nat)
  | lit (n : Nat)
  | nil
  | lam (body : SupTerm)
  | add (a b : SupTerm)
  | sub (a b : SupTerm)
  | cons (h t : SupTerm)
  | app (f a : SupTerm)
  | ifz (c t e : SupTerm)
  | matchList (xs nCase cCase : SupTerm)
  | sup (l : Label) (a b : SupTerm)
  deriving DecidableEq, Repr

inductive Val where
  | nat (n : Nat)
  | nil
  | cons (h t : Val)
  | clos (env : List Val) (body : STerm)
  | err
  deriving Repr

inductive SupVal where
  | nat (n : Nat)
  | nil
  | cons (h t : SupVal)
  | clos (env : List SupVal) (body : SupTerm)
  | sup (l : Label) (a b : SupVal)
  | err
  deriving Repr

mutual
def Val.decEq : (a b : Val) → Decidable (a = b)
  | .nat m, .nat n =>
      if h : m = n then isTrue (h ▸ rfl)
      else isFalse (fun heq => h (Val.nat.inj heq))
  | .nil, .nil => isTrue rfl
  | .cons h1 t1, .cons h2 t2 =>
      match Val.decEq h1 h2, Val.decEq t1 t2 with
      | isTrue hh, isTrue ht => isTrue (hh ▸ ht ▸ rfl)
      | isFalse hh, _ => isFalse (fun heq => hh (Val.cons.inj heq).1)
      | _, isFalse ht => isFalse (fun heq => ht (Val.cons.inj heq).2)
  | .clos e1 b1, .clos e2 b2 =>
      match Val.decEqList e1 e2, _root_.decEq b1 b2 with
      | isTrue he, isTrue hb => isTrue (he ▸ hb ▸ rfl)
      | isFalse he, _ => isFalse (fun heq => he (Val.clos.inj heq).1)
      | _, isFalse hb => isFalse (fun heq => hb (Val.clos.inj heq).2)
  | .err, .err => isTrue rfl
  | .nat _, .nil | .nat _, .cons _ _ | .nat _, .clos _ _ | .nat _, .err
  | .nil, .nat _ | .nil, .cons _ _ | .nil, .clos _ _ | .nil, .err
  | .cons _ _, .nat _ | .cons _ _, .nil | .cons _ _, .clos _ _ | .cons _ _, .err
  | .clos _ _, .nat _ | .clos _ _, .nil | .clos _ _, .cons _ _ | .clos _ _, .err
  | .err, .nat _ | .err, .nil | .err, .cons _ _ | .err, .clos _ _ =>
      isFalse (fun h => nomatch h)

def Val.decEqList : (xs ys : List Val) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
      match Val.decEq x y, Val.decEqList xs ys with
      | isTrue hx, isTrue hxs => isTrue (hx ▸ hxs ▸ rfl)
      | isFalse hx, _ => isFalse (fun heq => hx (List.cons.inj heq).1)
      | _, isFalse hxs => isFalse (fun heq => hxs (List.cons.inj heq).2)
  | [], _ :: _ => isFalse (fun h => nomatch h)
  | _ :: _, [] => isFalse (fun h => nomatch h)
end

instance : DecidableEq Val := Val.decEq

abbrev Env := List Val
abbrev SupEnv := List SupVal

def project (choice : Label → Bool) : SupTerm → STerm
  | .var i              => .var i
  | .lit n              => .lit n
  | .nil                => .nil
  | .lam body           => .lam (project choice body)
  | .add a b            => .add (project choice a) (project choice b)
  | .sub a b            => .sub (project choice a) (project choice b)
  | .cons h t           => .cons (project choice h) (project choice t)
  | .app f a            => .app (project choice f) (project choice a)
  | .ifz c t e          => .ifz (project choice c) (project choice t) (project choice e)
  | .matchList xs nc cc => .matchList (project choice xs) (project choice nc) (project choice cc)
  | .sup l a b          => if choice l then project choice b else project choice a

mutual
def valProject (choice : Label → Bool) : SupVal → Val
  | .nat n          => .nat n
  | .nil            => .nil
  | .cons h t       => .cons (valProject choice h) (valProject choice t)
  | .clos env body  => .clos (valProjectList choice env) (project choice body)
  | .sup l a b      => if choice l then valProject choice b else valProject choice a
  | .err            => .err

def valProjectList (choice : Label → Bool) : List SupVal → List Val
  | []      => []
  | v :: vs => valProject choice v :: valProjectList choice vs
end

theorem valProjectList_eq_map (choice : Label → Bool) :
    ∀ env : SupEnv, valProjectList choice env = env.map (valProject choice)
  | []      => rfl
  | v :: vs => congrArg (valProject choice v :: ·) (valProjectList_eq_map choice vs)

def liftTerm : STerm → SupTerm
  | .var i              => .var i
  | .lit n              => .lit n
  | .nil                => .nil
  | .lam body           => .lam (liftTerm body)
  | .add a b            => .add (liftTerm a) (liftTerm b)
  | .sub a b            => .sub (liftTerm a) (liftTerm b)
  | .cons h t           => .cons (liftTerm h) (liftTerm t)
  | .app f a            => .app (liftTerm f) (liftTerm a)
  | .ifz c t e          => .ifz (liftTerm c) (liftTerm t) (liftTerm e)
  | .matchList xs nc cc => .matchList (liftTerm xs) (liftTerm nc) (liftTerm cc)

mutual
def liftVal : Val → SupVal
  | .nat n         => .nat n
  | .nil           => .nil
  | .cons h t      => .cons (liftVal h) (liftVal t)
  | .clos env body => .clos (liftValList env) (liftTerm body)
  | .err           => .err

def liftValList : List Val → List SupVal
  | []      => []
  | v :: vs => liftVal v :: liftValList vs
end

def liftEnv (env : Env) : SupEnv := env.map liftVal

def evalBinOp (op : Nat → Nat → Nat) : Val → Val → Val
  | .nat m, .nat n => .nat (op m n)
  | _, _           => .err

def evalIfz (ft fe : Unit → Val) : Val → Val
  | .nat 0       => ft ()
  | .nat (_ + 1) => fe ()
  | _            => .err

def evalMatchList (fn : Unit → Val) (fc : Val → Val → Val) : Val → Val
  | .nil      => fn ()
  | .cons h t => fc h t
  | _         => .err

def evalAux (applyFn : Val → Val → Val) (env : Env) : STerm → Val
  | .var i              => env.getD i .err
  | .lit n              => .nat n
  | .nil                => .nil
  | .lam body           => .clos env body
  | .add a b            => evalBinOp (· + ·) (evalAux applyFn env a) (evalAux applyFn env b)
  | .sub a b            => evalBinOp (· - ·) (evalAux applyFn env a) (evalAux applyFn env b)
  | .cons h t           => .cons (evalAux applyFn env h) (evalAux applyFn env t)
  | .app f a            => applyFn (evalAux applyFn env f) (evalAux applyFn env a)
  | .ifz c t e          =>
      evalIfz (fun _ => evalAux applyFn env t) (fun _ => evalAux applyFn env e)
        (evalAux applyFn env c)
  | .matchList xs nc cc =>
      evalMatchList (fun _ => evalAux applyFn env nc)
        (fun h t => evalAux applyFn (h :: t :: env) cc)
        (evalAux applyFn env xs)

def applyAux (evalNext : Env → STerm → Val) : Val → Val → Val
  | .clos cenv body, arg => evalNext (arg :: cenv) body
  | _, _                 => .err

def eval : Nat → Env → STerm → Val
  | 0        => evalAux (fun _ _ => .err)
  | fuel + 1 => evalAux (applyAux (eval fuel))

def supBinOp (op : Nat → Nat → Nat) : SupVal → SupVal → SupVal
  | .sup l1 x1 x2, .sup l2 y1 y2 =>
      if l1 == l2 then
        .sup l1 (supBinOp op x1 y1) (supBinOp op x2 y2)
      else
        .sup l1 (supBinOp op x1 (.sup l2 y1 y2)) (supBinOp op x2 (.sup l2 y1 y2))
  | .sup l x1 x2, y => .sup l (supBinOp op x1 y) (supBinOp op x2 y)
  | x, .sup l y1 y2 => .sup l (supBinOp op x y1) (supBinOp op x y2)
  | .nat m, .nat n  => .nat (op m n)
  | _, _            => .err
termination_by x y => sizeOf x + sizeOf y

def supIfz (ft fe : Unit → SupVal) : SupVal → SupVal
  | .nat 0       => ft ()
  | .nat (_ + 1) => fe ()
  | .sup l v1 v2 => .sup l (supIfz ft fe v1) (supIfz ft fe v2)
  | _            => .err

def supMatchList (fn : Unit → SupVal) (fc : SupVal → SupVal → SupVal) : SupVal → SupVal
  | .nil         => fn ()
  | .cons h t    => fc h t
  | .sup l v1 v2 => .sup l (supMatchList fn fc v1) (supMatchList fn fc v2)
  | _            => .err

def supEvalAux (applyFn : SupVal → SupVal → SupVal) (env : SupEnv) : SupTerm → SupVal
  | .var i              => env.getD i .err
  | .lit n              => .nat n
  | .nil                => .nil
  | .lam body           => .clos env body
  | .add a b            => supBinOp (· + ·) (supEvalAux applyFn env a) (supEvalAux applyFn env b)
  | .sub a b            => supBinOp (· - ·) (supEvalAux applyFn env a) (supEvalAux applyFn env b)
  | .cons h t           => .cons (supEvalAux applyFn env h) (supEvalAux applyFn env t)
  | .app f a            => applyFn (supEvalAux applyFn env f) (supEvalAux applyFn env a)
  | .ifz c t e          =>
      supIfz (fun _ => supEvalAux applyFn env t) (fun _ => supEvalAux applyFn env e)
        (supEvalAux applyFn env c)
  | .matchList xs nc cc =>
      supMatchList (fun _ => supEvalAux applyFn env nc)
        (fun h t => supEvalAux applyFn (h :: t :: env) cc)
        (supEvalAux applyFn env xs)
  | .sup l a b          => .sup l (supEvalAux applyFn env a) (supEvalAux applyFn env b)

def supApplyAux (evalNext : SupEnv → SupTerm → SupVal) : SupVal → SupVal → SupVal
  | .sup l1 f1 f2, .sup l2 a1 a2 =>
      if l1 == l2 then
        .sup l1 (supApplyAux evalNext f1 a1) (supApplyAux evalNext f2 a2)
      else
        .sup l1 (supApplyAux evalNext f1 (.sup l2 a1 a2)) (supApplyAux evalNext f2 (.sup l2 a1 a2))
  | .sup l f1 f2, a => .sup l (supApplyAux evalNext f1 a) (supApplyAux evalNext f2 a)
  | f, .sup l a1 a2 => .sup l (supApplyAux evalNext f a1) (supApplyAux evalNext f a2)
  | .clos cenv body, arg => evalNext (arg :: cenv) body
  | _, _                 => .err
termination_by f a => sizeOf f + sizeOf a

def supEval : Nat → SupEnv → SupTerm → SupVal
  | 0        => supEvalAux (fun _ _ => .err)
  | fuel + 1 => supEvalAux (supApplyAux (supEval fuel))

def commute : SupTerm → SupTerm
  | .app (.sup l f1 f2) a => .sup l (.app f1 a) (.app f2 a)
  | .app f (.sup l a1 a2) => .sup l (.app f a1) (.app f a2)
  | t                     => t

def annihilate (l : Label) (f1 f2 a1 a2 : SupTerm) : SupTerm :=
  .sup l (.app f1 a1) (.app f2 a2)

theorem sup_commute_sound (choice : Label → Bool) (t : SupTerm) :
    project choice (commute t) = project choice t := by
  cases t with
  | app f a =>
    cases f with
    | sup l f1 f2 =>
      simp only [commute, project]
      cases choice l <;> rfl
    | _ =>
      cases a with
      | sup l a1 a2 =>
        simp only [commute, project]
        cases choice l <;> rfl
      | _ => rfl
  | _ => rfl

theorem sup_annihilate_sound (choice : Label → Bool) (l : Label) (f1 f2 a1 a2 : SupTerm) :
    project choice (annihilate l f1 f2 a1 a2) =
    project choice (.app (.sup l f1 f2) (.sup l a1 a2)) := by
  simp only [annihilate, project]
  cases choice l <;> rfl

theorem getD_map_valProject (choice : Label → Bool) :
    ∀ (env : SupEnv) (i : Nat),
      valProject choice (env.getD i .err) = (env.map (valProject choice)).getD i .err
  | [], _          => rfl
  | _ :: _, 0      => rfl
  | _ :: tl, i + 1 => getD_map_valProject choice tl i

theorem valProject_supBinOp (choice : Label → Bool) (op : Nat → Nat → Nat) :
    ∀ (x y : SupVal),
      valProject choice (supBinOp op x y) =
      evalBinOp op (valProject choice x) (valProject choice y) := by
  intro x y
  fun_induction supBinOp op x y with
  | case1 l1 x1 x2 l2 y1 y2 heq ih1 ih2 =>
    have h : l1 = l2 := beq_iff_eq.mp heq
    subst h
    cases hch : choice l1 <;> simp [valProject, hch, ih1, ih2]
  | case2 l1 x1 x2 l2 y1 y2 _ ih1 ih2 =>
    cases hch : choice l1 <;> simp [valProject, hch, ih1, ih2]
  | case3 l x1 x2 y _ ih1 ih2 =>
    cases hch : choice l <;> simp [valProject, hch, ih1, ih2]
  | case4 x l y1 y2 _ ih1 ih2 =>
    cases hch : choice l <;> simp [valProject, hch, ih1, ih2]
  | case5 m n => rfl
  | case6 x y h1 h2 h3 h4 =>
    cases x <;> cases y <;> simp_all [valProject, evalBinOp]

theorem valProject_supIfz (choice : Label → Bool) (ft fe : Unit → SupVal) (ft' fe' : Unit → Val)
    (ht : valProject choice (ft ()) = ft' ())
    (he : valProject choice (fe ()) = fe' ()) :
    ∀ (vc : SupVal),
      valProject choice (supIfz ft fe vc) = evalIfz ft' fe' (valProject choice vc)
  | .nat 0       => ht
  | .nat (_ + 1) => he
  | .sup l v1 v2 => by
      simp only [supIfz, valProject]
      cases choice l with
      | false => exact valProject_supIfz choice ft fe ft' fe' ht he v1
      | true  => exact valProject_supIfz choice ft fe ft' fe' ht he v2
  | .nil | .cons _ _ | .clos _ _ | .err => rfl

theorem valProject_supMatchList (choice : Label → Bool)
    (fn : Unit → SupVal) (fc : SupVal → SupVal → SupVal)
    (fn' : Unit → Val) (fc' : Val → Val → Val)
    (hn : valProject choice (fn ()) = fn' ())
    (hc : ∀ h t, valProject choice (fc h t) = fc' (valProject choice h) (valProject choice t)) :
    ∀ (vxs : SupVal),
      valProject choice (supMatchList fn fc vxs) = evalMatchList fn' fc' (valProject choice vxs)
  | .nil         => hn
  | .cons h t    => hc h t
  | .sup l v1 v2 => by
      simp only [supMatchList, valProject]
      cases choice l with
      | false => exact valProject_supMatchList choice fn fc fn' fc' hn hc v1
      | true  => exact valProject_supMatchList choice fn fc fn' fc' hn hc v2
  | .nat _ | .clos _ _ | .err => rfl

theorem valProject_supApplyAux (choice : Label → Bool)
    (supNext : SupEnv → SupTerm → SupVal) (evalNext : Env → STerm → Val)
    (hNext : ∀ env s, valProject choice (supNext env s) =
        evalNext (env.map (valProject choice)) (project choice s)) :
    ∀ (f a : SupVal),
      valProject choice (supApplyAux supNext f a) =
      applyAux evalNext (valProject choice f) (valProject choice a) := by
  intro f a
  fun_induction supApplyAux supNext f a with
  | case1 l1 f1 f2 l2 a1 a2 heq ih1 ih2 =>
    have h : l1 = l2 := beq_iff_eq.mp heq
    subst h
    cases hch : choice l1 <;> simp [valProject, hch, ih1, ih2]
  | case2 l1 f1 f2 l2 a1 a2 _ ih1 ih2 =>
    cases hch : choice l1 <;> simp [valProject, hch, ih1, ih2]
  | case3 l f1 f2 a _ ih1 ih2 =>
    cases hch : choice l <;> simp [valProject, hch, ih1, ih2]
  | case4 f l a1 a2 _ ih1 ih2 =>
    cases hch : choice l <;> simp [valProject, hch, ih1, ih2]
  | case5 cenv body arg _ =>
    simpa [valProject, valProjectList_eq_map, applyAux] using hNext (arg :: cenv) body
  | case6 f a h1 h2 h3 h4 =>
    cases f <;> cases a <;> simp_all [valProject, applyAux]

theorem valProject_supEvalAux (choice : Label → Bool)
    (supApp : SupVal → SupVal → SupVal) (evalApp : Val → Val → Val)
    (hApp : ∀ f a, valProject choice (supApp f a) = evalApp (valProject choice f) (valProject choice a)) :
    ∀ (env : SupEnv) (s : SupTerm),
      valProject choice (supEvalAux supApp env s) =
      evalAux evalApp (env.map (valProject choice)) (project choice s)
  | env, .var i => getD_map_valProject choice env i
  | _, .lit _ => rfl
  | _, .nil => rfl
  | env, .lam body => by
      simp only [supEvalAux, project, evalAux, valProject, valProjectList_eq_map]
  | env, .add a b => by
      simp only [supEvalAux, project, evalAux]
      rw [valProject_supBinOp, valProject_supEvalAux choice supApp evalApp hApp env a,
          valProject_supEvalAux choice supApp evalApp hApp env b]
  | env, .sub a b => by
      simp only [supEvalAux, project, evalAux]
      rw [valProject_supBinOp, valProject_supEvalAux choice supApp evalApp hApp env a,
          valProject_supEvalAux choice supApp evalApp hApp env b]
  | env, .cons h t => by
      simp only [supEvalAux, project, evalAux, valProject]
      rw [valProject_supEvalAux choice supApp evalApp hApp env h,
          valProject_supEvalAux choice supApp evalApp hApp env t]
  | env, .app f a => by
      simp only [supEvalAux, project, evalAux]
      rw [hApp, valProject_supEvalAux choice supApp evalApp hApp env f,
          valProject_supEvalAux choice supApp evalApp hApp env a]
  | env, .ifz c t e => by
      simp only [supEvalAux, project, evalAux]
      have hif := valProject_supIfz choice
        (fun _ => supEvalAux supApp env t) (fun _ => supEvalAux supApp env e)
        (fun _ => evalAux evalApp (env.map (valProject choice)) (project choice t))
        (fun _ => evalAux evalApp (env.map (valProject choice)) (project choice e))
        (valProject_supEvalAux choice supApp evalApp hApp env t)
        (valProject_supEvalAux choice supApp evalApp hApp env e)
        (supEvalAux supApp env c)
      rw [hif, valProject_supEvalAux choice supApp evalApp hApp env c]
  | env, .matchList xs nc cc => by
      simp only [supEvalAux, project, evalAux]
      have hml := valProject_supMatchList choice
        (fun _ => supEvalAux supApp env nc)
        (fun h t => supEvalAux supApp (h :: t :: env) cc)
        (fun _ => evalAux evalApp (env.map (valProject choice)) (project choice nc))
        (fun h t => evalAux evalApp (h :: t :: env.map (valProject choice)) (project choice cc))
        (valProject_supEvalAux choice supApp evalApp hApp env nc)
        (fun h t => by
          simpa [List.map_cons] using valProject_supEvalAux choice supApp evalApp hApp (h :: t :: env) cc)
        (supEvalAux supApp env xs)
      rw [hml, valProject_supEvalAux choice supApp evalApp hApp env xs]
  | env, .sup l a b => by
      simp only [supEvalAux, project, valProject]
      cases choice l with
      | false => exact valProject_supEvalAux choice supApp evalApp hApp env a
      | true  => exact valProject_supEvalAux choice supApp evalApp hApp env b

theorem supEval_project_commutes (fuel : Nat) (choice : Label → Bool)
    (env : SupEnv) (s : SupTerm) :
    valProject choice (supEval fuel env s) =
    eval fuel (env.map (valProject choice)) (project choice s) := by
  induction fuel generalizing env s with
  | zero =>
    exact valProject_supEvalAux choice (fun _ _ => .err) (fun _ _ => .err)
      (fun _ _ => rfl) env s
  | succ fuel ih =>
    exact valProject_supEvalAux choice (supApplyAux (supEval fuel)) (applyAux (eval fuel))
      (valProject_supApplyAux choice (supEval fuel) (eval fuel) ih) env s

theorem project_liftTerm (choice : Label → Bool) :
    ∀ (t : STerm), project choice (liftTerm t) = t
  | .var _              => rfl
  | .lit _              => rfl
  | .nil                => rfl
  | .lam body           => by simp [liftTerm, project, project_liftTerm choice body]
  | .add a b            => by simp [liftTerm, project, project_liftTerm choice a, project_liftTerm choice b]
  | .sub a b            => by simp [liftTerm, project, project_liftTerm choice a, project_liftTerm choice b]
  | .cons h t           => by simp [liftTerm, project, project_liftTerm choice h, project_liftTerm choice t]
  | .app f a            => by simp [liftTerm, project, project_liftTerm choice f, project_liftTerm choice a]
  | .ifz c t e          => by simp [liftTerm, project, project_liftTerm choice c, project_liftTerm choice t, project_liftTerm choice e]
  | .matchList xs nc cc => by simp [liftTerm, project, project_liftTerm choice xs, project_liftTerm choice nc, project_liftTerm choice cc]

mutual
theorem valProject_liftVal (choice : Label → Bool) :
    ∀ (v : Val), valProject choice (liftVal v) = v
  | .nat _         => rfl
  | .nil           => rfl
  | .cons h t      => by simp [liftVal, valProject, valProject_liftVal choice h, valProject_liftVal choice t]
  | .clos env body => by simp [liftVal, valProject, valProjectList_liftValList choice env, project_liftTerm choice body]
  | .err           => rfl

theorem valProjectList_liftValList (choice : Label → Bool) :
    ∀ (env : Env), valProjectList choice (liftValList env) = env
  | []      => rfl
  | v :: vs => by simp [liftValList, valProjectList, valProject_liftVal choice v, valProjectList_liftValList choice vs]
end

theorem supEval_project_commutes_concrete (fuel : Nat) (choice : Label → Bool)
    (env : Env) (s : SupTerm) :
    valProject choice (supEval fuel (liftEnv env) s) =
    eval fuel env (project choice s) := by
  rw [supEval_project_commutes]
  have h : (liftEnv env).map (valProject choice) = env := by
    simp only [liftEnv, List.map_map]
    have hf : (valProject choice ∘ liftVal) = id := funext (valProject_liftVal choice)
    simp [hf]
  rw [h]

def supSize : SupTerm → Nat
  | .var _              => 1
  | .lit _              => 1
  | .nil                => 1
  | .lam body           => 1 + supSize body
  | .add a b            => 1 + supSize a + supSize b
  | .sub a b            => 1 + supSize a + supSize b
  | .cons h t           => 1 + supSize h + supSize t
  | .app f a            => 1 + supSize f + supSize a
  | .ifz c t e          => 1 + supSize c + supSize t + supSize e
  | .matchList xs nc cc => 1 + supSize xs + supSize nc + supSize cc
  | .sup _ a b          => 1 + supSize a + supSize b

def expSupBits : Nat → SupTerm
  | 0     => .lit 0
  | n + 1 => .add (.sup n (.lit 0) (.lit (2 ^ n))) (expSupBits n)

def expLamFamily (n : Nat) : SupTerm :=
  .lam (.add (.var 0) (expSupBits n))

def choiceOfFin {n : Nat} (k : Fin (2 ^ n)) : Label → Bool :=
  fun i => Nat.testBit k.val i

theorem supSize_expSupBits : ∀ n, supSize (expSupBits n) = 4 * n + 1
  | 0     => rfl
  | n + 1 => by
      simp only [expSupBits, supSize, supSize_expSupBits n]
      omega

theorem supSize_expLamFamily (n : Nat) : supSize (expLamFamily n) = 4 * n + 4 := by
  simp only [expLamFamily, supSize, supSize_expSupBits]
  omega

private theorem mod_pow_succ_eq (m n : Nat) :
    m % 2 ^ (n + 1) = (m / 2 ^ n % 2) * 2 ^ n + m % 2 ^ n := by
  have h1 : m = 2 ^ n * (m / 2 ^ n) + m % 2 ^ n := (Nat.div_add_mod m (2 ^ n)).symm
  have h2 : m / 2 ^ n = 2 * ((m / 2 ^ n) / 2) + (m / 2 ^ n) % 2 :=
    (Nat.div_add_mod (m / 2 ^ n) 2).symm
  have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
  have hrem1 : m % 2 ^ n < 2 ^ n := Nat.mod_lt m hpos
  have hrem2 : m / 2 ^ n % 2 < 2 := Nat.mod_lt _ (by omega)
  have hlt : (m / 2 ^ n % 2) * 2 ^ n + m % 2 ^ n < 2 ^ (n + 1) := by
    rw [hpow]
    have : (m / 2 ^ n % 2) * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
    omega
  have hm : m = 2 ^ (n + 1) * ((m / 2 ^ n) / 2) + ((m / 2 ^ n % 2) * 2 ^ n + m % 2 ^ n) := by
    calc m = 2 ^ n * (m / 2 ^ n) + m % 2 ^ n := h1
      _ = 2 ^ n * (2 * ((m / 2 ^ n) / 2) + (m / 2 ^ n) % 2) + m % 2 ^ n := by rw [← h2]
      _ = 2 ^ (n + 1) * ((m / 2 ^ n) / 2) + ((m / 2 ^ n % 2) * 2 ^ n + m % 2 ^ n) := by
            rw [hpow, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ n) (m / 2 ^ n % 2)]
            omega
  calc m % 2 ^ (n + 1)
      = (2 ^ (n + 1) * ((m / 2 ^ n) / 2) + ((m / 2 ^ n % 2) * 2 ^ n + m % 2 ^ n)) % 2 ^ (n + 1) :=
          congrArg (· % 2 ^ (n + 1)) hm
    _ = (m / 2 ^ n % 2) * 2 ^ n + m % 2 ^ n := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem testBit_val_mul_pow (m n : Nat) :
    (if Nat.testBit m n then 2 ^ n else 0) + m % 2 ^ n = m % 2 ^ (n + 1) := by
  have htb : Nat.testBit m n = ((m / 2 ^ n) % 2 == 1) := by
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [htb, mod_pow_succ_eq]
  have hlt : m / 2 ^ n % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h1 : (m / 2 ^ n) % 2 = 1
  · simp [h1]
  · have h0 : (m / 2 ^ n) % 2 = 0 := by omega
    simp [h0]

theorem eval_project_expSupBits (fuel : Nat) (env : Env) (m : Nat) :
    ∀ n, eval fuel env (project (fun i => Nat.testBit m i) (expSupBits n)) =
      .nat (m % 2 ^ n)
  | 0 => by
      cases fuel <;> simp [expSupBits, project, eval, evalAux, Nat.mod_one]
  | n + 1 => by
      have ih := eval_project_expSupBits fuel env m n
      cases fuel with
      | zero =>
        simp only [expSupBits, project, eval, evalAux] at ih ⊢
        rw [ih]
        by_cases htb : Nat.testBit m n = true
        · simp [htb, evalAux, evalBinOp, ← testBit_val_mul_pow]
        · simp [htb, evalAux, evalBinOp, ← testBit_val_mul_pow]
      | succ f =>
        simp only [expSupBits, project, eval, evalAux] at ih ⊢
        rw [ih]
        by_cases htb : Nat.testBit m n = true
        · simp [htb, evalAux, evalBinOp, ← testBit_val_mul_pow]
        · simp [htb, evalAux, evalBinOp, ← testBit_val_mul_pow]

theorem sup_exponential_compression (n : Nat) :
    supSize (expLamFamily n) = 4 * n + 4 ∧
    (∀ k : Fin (2 ^ n),
      valProject (choiceOfFin k) (supEval 1 [] (.app (expLamFamily n) (.lit 0))) = .nat k.val) ∧
    (∀ k1 k2 : Fin (2 ^ n),
      project (choiceOfFin k1) (expLamFamily n) =
      project (choiceOfFin k2) (expLamFamily n) → k1 = k2) := by
  have hEval : ∀ k : Fin (2 ^ n),
      eval 1 [] (.app (project (choiceOfFin k) (expLamFamily n)) (.lit 0)) = .nat k.val := by
    intro k
    simp only [expLamFamily, project, eval, evalAux, applyAux]
    have hbits := eval_project_expSupBits 0 [.nat 0] k.val n
    simp only [eval] at hbits
    change evalBinOp (· + ·) ([Val.nat 0].getD 0 Val.err)
      (evalAux (fun _ _ => Val.err) [Val.nat 0]
        (project (fun i => Nat.testBit k.val i) (expSupBits n))) = Val.nat k.val
    rw [hbits, Nat.mod_eq_of_lt k.isLt]
    simp [evalBinOp]
  refine ⟨supSize_expLamFamily n, ?_, ?_⟩
  · intro k
    have hcomm := supEval_project_commutes 1 (choiceOfFin k) [] (.app (expLamFamily n) (.lit 0))
    simpa [project] using hcomm.trans (hEval k)
  · intro k1 k2 hproj
    have h1 := hEval k1
    have h2 := hEval k2
    rw [hproj] at h1
    have hval : Val.nat k1.val = Val.nat k2.val := h1.symm.trans h2
    exact Fin.ext (Val.nat.inj hval)

end SupGen.Superposition
