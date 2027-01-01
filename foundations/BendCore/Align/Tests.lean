import BendCore.Align.Elaborate

open Quan Term Align

-- Executable & kernel regression tests for Step 3 (Core-Surface Alignment).
namespace Align.Tests

-- 1. η-conversion: `f` converts with `λx => f x` under `Align.Eta.Term.convEta`.
private def etaBook : Book := Book.of []
#guard (Eta.Term.convEta etaBook false 16 (Var 0) (Eta.etaExpand Q1 (Var 0))).1 == true
#guard (Eta.Term.convEta etaBook false 16 (Eta.etaExpand Q1 (Var 0)) (Var 0)).1 == true
#guard (Eta.Term.convEta etaBook false 16 (Var 0) (Eta.etaExpand Q2 (Var 0))).1 == true
#guard (Eta.Term.convEta etaBook false 16 (Lam Q2 (Var 0)) (Lam Q1 (Var 0))).1 == true

-- 2. Opaque handles (#825): distinct handles never unify, never equal `<()>`, never fit `*2`,
--    and installing them passes `SCT.checkBook` cleanly!
private def hFile : Handles.HandleSpec := ⟨"File"⟩
private def hSock : Handles.HandleSpec := ⟨"Socket"⟩
private def handleBook : Book := Handles.installHandles [hFile, hSock] (Book.of [])

#guard (Term.conv handleBook false 16 (Ref "File") (Ref "Socket")).1 == false
#guard (Term.conv handleBook false 16 (Ref "File") (Enu ["()"])).1 == false
#guard (Term.fits handleBook false 16 T1 T2).1 == false
#guard (match SCT.checkBook handleBook with | .ok () => true | .error _ => false)

-- 3. Canonical NaN & F32/F64 cross-lane determinism (#872, #1017, #1120):
--    C negative qNaN (0xffc00001) and JS positive qNaN (0x7fc00000) produce IDENTICAL canonical bits & BendTT terms!
private def cNaN  : UInt32 := 0xffc00001
private def jsNaN : UInt32 := 0x7fc00000

example : Primitives.canonF32 cNaN = Primitives.canonF32 jsNaN := by decide
example : (Primitives.CanonF32.ofBits cNaN).toTerm = (Primitives.CanonF32.ofBits jsNaN).toTerm := by decide
example : (Primitives.CanonF32.ofBits cNaN).ieeeEq (Primitives.CanonF32.ofBits jsNaN) = false := by decide
example : (Primitives.CanonF32.ofBits 0x00000000).ieeeEq (Primitives.CanonF32.ofBits 0x80000000) = true := by decide
example : Primitives.canonF64 0xfff8000000000001 = Primitives.canonF64 0x7ff8000000000000 := by decide

-- 4. Surface-to-BendTT ADT & Handle Book Elaboration passes `SCT.checkBook` cleanly!
private def boolADT : Elaborate.SurfADT :=
  ⟨"Bool", T2, [⟨"False", []⟩, ⟨"True", []⟩]⟩

private def sampleSurfBook : Elaborate.SurfBook :=
  ⟨[hFile], [boolADT], []⟩

#guard (match SCT.checkBook (Elaborate.elabBook sampleSurfBook) with | .ok () => true | .error _ => false)

end Align.Tests
