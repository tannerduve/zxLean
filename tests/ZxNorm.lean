import ZxCalculus.SingleQubit.ZxNorm

open SingleQubit ZxEquiv

-- Simple fusion
example : (.Z 2 ; .Z 3 : ZxDiagram true true) ≈ .Z 5 := by
  zx_norm

-- Identity elimination
example : (.Z 0 : ZxDiagram true true) ≈ .id := by zx_norm

-- H;H cancellation
example : (.H ; .H : ZxDiagram true true) ≈ .id := by zx_norm

-- Fusion to zero = identity
example : (.Z 3 ; .Z 5 : ZxDiagram true true) ≈ .id := by
  zx_norm

-- X fusion
example : (.X 1 ; .X 3 : ZxDiagram true true) ≈ .X 4 := by
  zx_norm

-- Congruence: fusion inside left subterm
example :
    (.Z 1 ; .Z 2 ; .X 3 : ZxDiagram true true) ≈
    .Z 3 ; .X 3 := by
  zx_norm

-- Identity elimination inside composition
example :
    (.X 0 ; .Z 2 : ZxDiagram true true) ≈ .Z 2 := by
  zx_norm

-- Pi-copy
example :
    (.Z 4 ; .X 3 : ZxDiagram true true) ≈
    .X 5 ; .Z 4 := by
  zx_norm

-- Deep: reassociate then fuse
example :
    ((.Z 1 ; .Z 2) ; (.Z 3 ; .X 4) :
      ZxDiagram true true) ≈
    .Z 6 ; .X 4 := by
  zx_norm

-- Three-way fusion (left-associated)
example :
    (.Z 1 ; .Z 2 ; .Z 3 : ZxDiagram true true) ≈
    .Z 6 := by
  zx_norm

-- Color change: H ; Z α ; H ≈ X α
example :
    (.H ; .Z 3 ; .H : ZxDiagram true true) ≈ .X 3 := by
  zx_norm

-- Color change: H ; X α ; H ≈ Z α
example :
    (.H ; .X 5 ; .H : ZxDiagram true true) ≈ .Z 5 := by
  zx_norm

-- Euler decomposition
example :
    (.H : ZxDiagram true true) ≈
    .Z 2 ; .X 2 ; .Z 2 := by
  zx_norm

-- Color change derived: H ; Z ≈ X ; H
example : (.H ; .Z 3 : ZxDiagram true true) ≈
    .X 3 ; .H := by zx_norm

-- Color change derived: Z ; H ≈ H ; X
example : (.Z 2 ; .H : ZxDiagram true true) ≈
    .H ; .X 2 := by zx_norm
