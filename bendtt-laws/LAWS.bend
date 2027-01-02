import Base
import ./Core.bend as Core

# Law 1 (Termination): every closed live well-typed term genuinely halts
# with a concrete value and finite small-step derivation.
law law_1_termination:
  for +t: Core.Term
  for +ty: Core.Ty
  for +ht: Core.HasType(Nil{}, t, ty)
  for +lv: {Core.live(t) == True{} : Bool}
  Core.Halts<t>

# Law 2 (Consistency): no closed live well-typed term has type Empty.
law law_2_consistency:
  for +t: Core.Term
  for +ht: Core.HasType(Nil{}, t, Core.TEmpty{})
  for +lv: {Core.live(t) == True{} : Bool}
  Empty

# Law 3 (Correctness): compiled flat stackless machine agrees with core interpreter.
law law_3_compiler_agrees:
  for +t: Core.Term
  for +ty: Core.Ty
  for +ht: Core.HasType(Nil{}, t, ty)
  for +lv: {Core.live(t) == True{} : Bool}
  {Core.mrun(Core.compile(t)) == Core.eval(t) : Maybe<&2, Core.Term>}
