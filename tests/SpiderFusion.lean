import ZxCalculus.MultiQubit.SpiderFusion

set_option autoImplicit true

open ZxTerm

/-! ### Soundness: every result carries a ZxEquiv proof -/

/-- Z-spider fusion produces an equivalence proof. -/
example : ZxEquiv (Z 2 1 1 ; Z 3 1 1) (spiderFuse (Z 2 1 1 ; Z 3 1 1)).val :=
  (spiderFuse (Z 2 1 1 ; Z 3 1 1)).property

/-- X-spider fusion produces an equivalence proof. -/
example : ZxEquiv (X 1 1 1 ; X 2 1 1) (spiderFuse (X 1 1 1 ; X 2 1 1)).val :=
  (spiderFuse (X 1 1 1 ; X 2 1 1)).property

/-- Multi-qubit Z-spider fusion. -/
example : ZxEquiv (Z 1 2 3 ; Z 4 3 1) (spiderFuse (Z 1 2 3 ; Z 4 3 1)).val :=
  (spiderFuse (Z 1 2 3 ; Z 4 3 1)).property

/-- Left-associated chain. -/
example : ZxEquiv
    ((Z 1 1 1 ; Z 2 1 1) ; Z 3 1 1)
    (spiderFuse ((Z 1 1 1 ; Z 2 1 1) ; Z 3 1 1)).val :=
  (spiderFuse ((Z 1 1 1 ; Z 2 1 1) ; Z 3 1 1)).property

/-- Right-associated chain. -/
example : ZxEquiv
    (Z 1 1 1 ; (Z 2 1 1 ; Z 3 1 1))
    (spiderFuse (Z 1 1 1 ; (Z 2 1 1 ; Z 3 1 1))).val :=
  (spiderFuse (Z 1 1 1 ; (Z 2 1 1 ; Z 3 1 1))).property

/-- Tensor propagation. -/
example : ZxEquiv
    ((Z 1 1 1 ; Z 2 1 1) ⊗' (X 3 1 1 ; X 4 1 1))
    (spiderFuse ((Z 1 1 1 ; Z 2 1 1) ⊗' (X 3 1 1 ; X 4 1 1))).val :=
  (spiderFuse ((Z 1 1 1 ; Z 2 1 1) ⊗' (X 3 1 1 ; X 4 1 1))).property

/-- Cancelling phases. -/
example : ZxEquiv
    (Z 3 1 1 ; Z 5 1 1)
    (spiderFuse (Z 3 1 1 ; Z 5 1 1)).val :=
  (spiderFuse (Z 3 1 1 ; Z 5 1 1)).property

/-! ### Reduction: #reduce to inspect output -/

#reduce (spiderFuse (Z 2 1 1 ; Z 3 1 1)).val
#reduce (spiderFuse (Z 3 1 1 ; Z 5 1 1)).val
#reduce (spiderFuse ((Z 1 1 1 ; Z 2 1 1) ; Z 3 1 1)).val
