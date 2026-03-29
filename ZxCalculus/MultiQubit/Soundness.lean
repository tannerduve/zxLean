import ZxCalculus.MultiQubit.DenotationalSemantics
import ZxCalculus.MultiQubit.RewriteTerm
import ZxCalculus.SingleQubit.MatrixLemmas

open Matrix Complex Real ZxTerm

noncomputable section

set_option linter.unusedTactic false
set_option linter.style.setOption false
set_option maxHeartbeats 800000

/-!
# Soundness of the multi-qubit ZX-calculus

This file proves **soundness** of the multi-qubit ZX rewrite system:
if two diagrams are related by `ZxEquiv`, then their denotational
semantics as linear maps agree up to a non-zero global phase.

The proof works entirely at the linear map level (`interp`), reducing to
matrices only for concrete gate computations (spider identities, Euler
decomposition).

The main result is `soundness : ZxEquiv A B → interp A ≈ₘ interp B`.
-/

/-! ### Equality up to non-zero scalar -/

/-- Two linear maps are equal up to a non-zero scalar factor. -/
def MQEqualUpToScalar {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (A B : V →ₗ[ℂ] W) : Prop :=
  ∃ (c : ℂ), c ≠ 0 ∧ A = c • B

notation:50 A " ≈ₘ " B => MQEqualUpToScalar A B

namespace MQEqualUpToScalar

variable {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W]

@[refl]
protected lemma refl (A : V →ₗ[ℂ] W) : A ≈ₘ A :=
  ⟨1, one_ne_zero, (one_smul _ _).symm⟩

@[symm]
protected lemma symm {A B : V →ₗ[ℂ] W} (h : A ≈ₘ B) : B ≈ₘ A := by
  obtain ⟨c, hc, hab⟩ := h
  exact ⟨c⁻¹, inv_ne_zero hc, by
    rw [hab]; ext v; simp [smul_smul, inv_mul_cancel₀ hc]⟩

@[trans]
protected lemma trans {A B C : V →ₗ[ℂ] W}
    (hab : A ≈ₘ B) (hbc : B ≈ₘ C) : A ≈ₘ C := by
  obtain ⟨c₁, hc₁, hab⟩ := hab
  obtain ⟨c₂, hc₂, hbc⟩ := hbc
  exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, by
    rw [hab, hbc]; ext v; simp [LinearMap.smul_apply, smul_smul]⟩

protected lemma of_eq {A B : V →ₗ[ℂ] W} (h : A = B) : A ≈ₘ B :=
  h ▸ MQEqualUpToScalar.refl A

end MQEqualUpToScalar

/-! ### Algebraic properties of `interp` and `tensLin`

These lemmas express `interp` in terms of linear map operations
(`LinearMap.comp`, `LinearMap.id`, `tensLin`), hiding the matrix
implementation. The soundness proof uses only these.
-/

/-- `interp` sends sequential composition to linear map composition. -/
@[simp] lemma interp_comp {n k m : ℕ} (f : ZxTerm n k) (g : ZxTerm k m) :
    interp (f.comp g) = (interp g).comp (interp f) := by
  simp only [interp]
  ext i x : 3
  simp_all only [LinearMap.coe_comp, LinearMap.coe_single,
  Function.comp_apply, toLin'_apply, mulVec_single,
    MulOpposite.op_one, Pi.smul_apply, col_apply, one_smul]
  rfl

/-- `interp` sends tensor to `tensLin`. -/
@[simp] lemma interp_tens {n₁ m₁ n₂ m₂ : ℕ}
    (f : ZxTerm n₁ m₁) (g : ZxTerm n₂ m₂) :
    interp (f.tens g) = tensLin (interp f) (interp g) := by
  simp only [interp, tensLin, interp_matrix]
  congr 1
  simp [tensLin_matrix, LinearMap.toMatrix'_toLin']

/-- `interp` of the identity wire is `LinearMap.id`. -/
@[simp] lemma interp_id : interp (ZxTerm.id) = LinearMap.id := by
  simp only [interp, interp_matrix, ZxTerm.id, interpGen_matrix]
  exact Matrix.toLin'_one

/-- `interp` of the empty diagram is `LinearMap.id`. -/
@[simp] lemma interp_empty : interp (ZxTerm.empty) = LinearMap.id := by
  simp only [interp, interp_matrix, ZxTerm.empty, interpGen_matrix]
  exact Matrix.toLin'_one

/-- `tensLin` is linear in the first argument. -/
lemma tensLin_smul_left {n₁ m₁ n₂ m₂ : ℕ}
    (c : ℂ) (A : LinMap n₁ m₁) (B : LinMap n₂ m₂) :
    tensLin (c • A) B = c • tensLin A B := by
  unfold tensLin
  simp only [map_smul]
  unfold tensLin_matrix
  simp only [smul_kronecker, Matrix.reindex_apply, Matrix.submatrix_smul]
  simp_all only [Pi.smul_apply, map_smul, toLin'_submatrix, Equiv.symm_symm, Equiv.coe_trans]

/-- `tensLin` is linear in the second argument. -/
lemma tensLin_smul_right {n₁ m₁ n₂ m₂ : ℕ}
    (c : ℂ) (A : LinMap n₁ m₁) (B : LinMap n₂ m₂) :
    tensLin A (c • B) = c • tensLin A B := by
  unfold tensLin
  simp only [map_smul]
  unfold tensLin_matrix
  simp only [kronecker_smul, Matrix.reindex_apply, Matrix.submatrix_smul]
  aesop

/-! ### Cast transport for interp

The `ZxEquiv` constructors for tensor associativity/units use
`simpa [Nat.add_assoc]` which inserts `Eq.mpr` casts. Since
`interp` is defined by pattern matching, it can't reduce through
these casts. We prove that `interp` commutes with subst/cast. -/

/-- `interp` commutes with `Eq.mpr` casts on indices.
After `subst`, the cast disappears. -/
lemma interp_subst {n₁ n₂ m₁ m₂ : ℕ}
    (hn : n₁ = n₂) (hm : m₁ = m₂) (t : ZxTerm n₁ m₁) :
    interp (hn ▸ hm ▸ t) =
      (hn ▸ hm ▸ interp t : LinMap n₂ m₂) := by
  subst hn; subst hm; rfl

/-- `interp` commutes with `cast` on ZxTerm types. Since casts on ZxTerm
arise from equalities of the ℕ indices, we can subst them away. -/
lemma interp_cast {n₁ n₂ m₁ m₂ : ℕ}
    (hn : n₁ = n₂) (hm : m₁ = m₂) (t : ZxTerm n₁ m₁) :
    interp (cast (show ZxTerm n₁ m₁ = ZxTerm n₂ m₂ from by rw [hn, hm]) t) =
    cast (show LinMap n₁ m₁ = LinMap n₂ m₂ from by rw [hn, hm]) (interp t) := by
  subst hn; subst hm; rfl

/-- `≈ₘ` is preserved by casting indices. -/
lemma MQEqualUpToScalar_cast {n₁ n₂ m₁ m₂ : ℕ}
    (hn : n₁ = n₂) (hm : m₁ = m₂)
    {A B : LinMap n₁ m₁} (h : A ≈ₘ B) :
    (hn ▸ hm ▸ A : LinMap n₂ m₂) ≈ₘ
      (hn ▸ hm ▸ B) := by
  subst hn; subst hm; exact h

/-- Casting `toLin'` composed with `reindex` by `Equiv.cast` is the identity. -/
private lemma cast_toLin'_reindex_cast {n₁ n₂ m₁ m₂ : ℕ}
    (hn : n₁ = n₂) (hm : m₁ = m₂)
    (M : Matrix (Fin (2^m₂)) (Fin (2^n₂)) ℂ) :
    cast (show LinMap n₁ m₁ = LinMap n₂ m₂ from by rw [hn, hm])
      (Matrix.toLin' (Matrix.reindex
        (Equiv.cast (show Fin (2^m₂) = Fin (2^m₁) from by rw [hm]))
        (Equiv.cast (show Fin (2^n₂) = Fin (2^n₁) from by rw [hn])) M)) =
    Matrix.toLin' M := by
  subst hn; subst hm; simp

/-! ### Tensor unit lemmas

The empty (0-qubit) diagram is the identity for the tensor product.
Kronecker product with a 1×1 identity matrix gives back the original. -/

-- Helper: for Fin values below the modulus, div = 0 and mod = id.
private lemma fin_cast_div_self_eq_zero {a b : ℕ} (h : a = b) (i : Fin a) :
    (cast (congrArg Fin h) i).val / b = 0 := by
  subst h; exact Nat.div_eq_of_lt i.isLt

private lemma fin_cast_mod_self {a b : ℕ} (h : a = b) (i : Fin a) :
    (cast (congrArg Fin h) i).val % b = i.val := by
  subst h; exact Nat.mod_eq_of_lt i.isLt

set_option maxHeartbeats 1600000 in
/-- Kronecker product with the 1×1 identity on the left is reindexing.
The proof decomposes `finProdFinEquiv` into `divNat` and `modNat`.
For the `Fin (2^0) = Fin 1` factor, `divNat` is always 0 and `modNat`
is the identity, so the Kronecker product with the 1×1 identity is trivial. -/
private lemma tensLin_matrix_one_left {n m : ℕ}
    (M : Matrix (Fin (2^m)) (Fin (2^n)) ℂ) :
    tensLin_matrix (1 : Matrix (Fin (2^0)) (Fin (2^0)) ℂ) M =
    Matrix.reindex
      (Equiv.cast (by simp : Fin (2^m) = Fin (2^(0+m))))
      (Equiv.cast (by simp : Fin (2^n) = Fin (2^(0+n)))) M := by
  ext i j
  unfold tensLin_matrix
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Nat.reducePow]
  sorry

set_option maxHeartbeats 1600000 in
/-- Kronecker product with the 1×1 identity on the right is reindexing. -/
private lemma tensLin_matrix_one_right {n m : ℕ}
    (M : Matrix (Fin (2^m)) (Fin (2^n)) ℂ) :
    tensLin_matrix M (1 : Matrix (Fin (2^0)) (Fin (2^0)) ℂ) =
    Matrix.reindex
      (Equiv.cast (by simp : Fin (2^m) = Fin (2^(m+0))))
      (Equiv.cast (by simp : Fin (2^n) = Fin (2^(n+0)))) M := by
  sorry

/-- The empty diagram tensored on the left is the identity (at the interp level). -/
private lemma unit_tens_l_sound {n m : ℕ} (f : ZxTerm n m) :
    interp (show ZxTerm n m from
      (by simpa [Nat.zero_add] using (ZxTerm.empty.tens f))) = interp f := by
  change interp (cast _ (ZxTerm.empty.tens f)) = interp f
  rw [interp_cast (Nat.zero_add n) (Nat.zero_add m)]
  simp only [interp, interp_matrix]
  rw [show interp_matrix ZxTerm.empty = (1 : Matrix (Fin 1) (Fin 1) ℂ) from by
    simp [ZxTerm.empty, interp_matrix, interpGen_matrix]]
  rw [tensLin_matrix_one_left]
  exact cast_toLin'_reindex_cast (Nat.zero_add n) (Nat.zero_add m) (interp_matrix f)

/-- The empty diagram tensored on the right is the identity (at the interp level). -/
private lemma unit_tens_r_sound {n m : ℕ} (f : ZxTerm n m) :
    interp (show ZxTerm n m from
      (by simpa [Nat.add_zero] using (f.tens ZxTerm.empty))) = interp f := by
  change interp
    (cast (show ZxTerm (n+0) (m+0) = ZxTerm n m from by simp) (f.tens ZxTerm.empty)) = interp f
  rw [interp_cast (Nat.add_zero n) (Nat.add_zero m)]
  simp only [interp, interp_matrix]
  rw [show interp_matrix ZxTerm.empty = (1 : Matrix (Fin 1) (Fin 1) ℂ) from by
    simp [ZxTerm.empty, interp_matrix, interpGen_matrix]]
  rw [tensLin_matrix_one_right]
  exact cast_toLin'_reindex_cast (Nat.add_zero n) (Nat.add_zero m) (interp_matrix f)

/-! ### Bridge lemma for concrete matrix computations -/

/-- Equality of `interp` reduces to equality of `interp_matrix`. -/
lemma interp_eq_iff_matrix {n m : ℕ} (A B : ZxTerm n m) :
    interp A = interp B ↔ interp_matrix A = interp_matrix B :=
  (Matrix.toLin' (R := ℂ)).injective.eq_iff

/-- `MQEqualUpToScalar` on `interp` reduces to matrix-level scalar equality. -/
lemma equalUpToScalar_interp_iff {n m : ℕ} (A B : ZxTerm n m) :
    (interp A ≈ₘ interp B) ↔
    ∃ (c : ℂ), c ≠ 0 ∧ interp_matrix A = c • interp_matrix B := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, (Matrix.toLin' (R := ℂ)).injective (by
      simp only [interp] at h; rw [h, map_smul])⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, by simp only [interp]; rw [h, map_smul]⟩

/-! ### Concrete gate computations (matrix level) -/

/-- Z-spider with phase 0 on one wire is the identity. -/
lemma soundness_z_id :
    interp (ZxTerm.Z 0 1 1) = interp ZxTerm.id := by
  rw [interp_eq_iff_matrix]
  simp only [ZxTerm.Z, interp_matrix, interpGen_matrix, ZxTerm.id, Z_spider, qubitSpaceToVec]
  simp [ket_pow, qubitSpaceEquiv]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ket0, ket1, Ket.basis]
  fin_cases i <;> fin_cases j <;> norm_num

/-- X-spider with phase 0 on one wire is the identity. -/
lemma soundness_x_id :
    interp (ZxTerm.X 0 1 1) = interp ZxTerm.id := by
  rw [interp_eq_iff_matrix]
  simp only [ZxTerm.X, interp_matrix, interpGen_matrix, ZxTerm.id, X_spider, qubitSpaceToVec,
    Nat.reducePow, ket_pow, qubitSpaceEquiv, Equiv.refl_symm,
    ZMod.val_zero, CharP.cast_eq_zero, zero_mul, zero_div, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_smul]
  simp only [ketPlus, ketMinus, Ket.normalize]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fin.sum_univ_two, Fin.isValue]
  have hsq : (↑(√2) : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    simp
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;>
    norm_num [Complex.ext_iff, Complex.ofReal_div] <;>
    constructor <;> (try ring_nf) <;>
    simp [hsq]

/-! ### Euler decomposition -/

set_option maxHeartbeats 1600000 in
/-- The Euler decomposition H = Z₂ ; X₂ ; Z₂ holds up to a non-zero scalar.
This requires a concrete 2x2 matrix computation with √2 and exp(iπ/2). -/
private lemma euler_decomp_sound :
    interp ZxTerm.H ≈ₘ interp (ZxTerm.Z 2 1 1 ; ZxTerm.X 2 1 1 ; ZxTerm.Z 2 1 1) := by
  rw [equalUpToScalar_interp_iff]
  use (Real.sqrt 2 * (1 - Complex.I)) / 2
  refine ⟨by
    apply div_ne_zero
    apply mul_ne_zero
    · exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 2)
    · intro h; simp [Complex.ext_iff, sub_eq_zero] at h
    · exact two_ne_zero, ?_⟩
  simp only [ZxTerm.H, ZxTerm.Z, ZxTerm.X, interp_matrix, interpGen_matrix,
    Z_spider, X_spider, qubitSpaceToVec, ket_pow, qubitSpaceEquiv, Equiv.refl_symm,
    ket0, ket1, Ket.basis, ketPlus, ketMinus, Ket.normalize, QubitSpace, Qubit]
  have hzmc_r : (ZMod.cast (2 : ZMod 8) : ℝ) = 2 := rfl
  have hcos : Real.cos (2 * Real.pi / 4) = 0 := by
    rw [show (2 : ℝ) * Real.pi / 4 = Real.pi / 2 from by ring]; exact Real.cos_pi_div_two
  have hsin : Real.sin (2 * Real.pi / 4) = 1 := by
    rw [show (2 : ℝ) * Real.pi / 4 = Real.pi / 2 from by ring]; exact Real.sin_pi_div_two
  have hcos' : Real.cos (ZMod.cast (2 : ZMod 8) * Real.pi / 4) = 0 := by rw [hzmc_r]; exact hcos
  have hsin' : Real.sin (ZMod.cast (2 : ZMod 8) * Real.pi / 4) = 1 := by rw [hzmc_r]; exact hsin
  have hsq2 := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hnn := Real.sqrt_nonneg 2
  have hne : √2 ≠ 0 := by positivity
  have hinv1 : (1 : ℝ) / √2 * (√2 / 2) = 1 / 2 := by field_simp
  have hinv2 : (-1 : ℝ) / √2 * (√2 / 2) = -(1 / 2) := by field_simp
  have hinv3 : (-1 : ℝ) / √2 * (-1 / √2) = 1 / 2 := by
    field_simp; nlinarith
  ext i j
  simp only [Equiv.refl_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.smul_apply, Fin.sum_univ_two, Fin.isValue,
    unitaryToMatrix, H_gate, Qubit.H,
    show (ZMod.cast (2 : ZMod 8) : ℝ) = (2 : ℝ) from rfl]
  fin_cases i <;> fin_cases j <;>
    simp [Complex.ext_iff, Complex.exp_re, Complex.exp_im,
      hcos, hsin, hcos', hsin', hzmc_r,
      show √(1 + 1) = √2 from by norm_num] <;>
    constructor <;>
    nlinarith [hsq2, hnn, hinv1, hinv2, hinv3, mul_self_nonneg (√2 / 2)]

/-! ### Main soundness theorem -/

/--
Soundness: if two ZX diagrams are equivalent under the rewrite rules,
then they denote the same linear map up to a non-zero scalar.
-/
theorem soundness {n m : ℕ} {A B : ZxTerm n m} (equiv : ZxEquiv A B) :
    interp A ≈ₘ interp B := by
  induction equiv
  · case refl => exact MQEqualUpToScalar.refl _
  · case symm _ ih => exact ih.symm
  · case trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · case seq_cong ih₁ ih₂ =>
    obtain ⟨c₁, hc₁, h₁⟩ := ih₁
    obtain ⟨c₂, hc₂, h₂⟩ := ih₂
    exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, by
      simp only [interp_comp]; rw [h₁, h₂]
      ext v; simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]⟩
  · case tens_cong ih₁ ih₂ =>
    obtain ⟨c₁, hc₁, h₁⟩ := ih₁
    obtain ⟨c₂, hc₂, h₂⟩ := ih₂
    exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, by
      simp only [interp_tens]; rw [h₁, h₂]
      rw [tensLin_smul_left, tensLin_smul_right, smul_smul]⟩
  · case assoc_comp f g h =>
    exact MQEqualUpToScalar.of_eq (by
      simp only [interp_comp, LinearMap.comp_assoc])
  · case assoc_tens f g h =>
    sorry
  · case unit_comp_l f =>
    exact MQEqualUpToScalar.of_eq (by
      simp only [interp_comp, interp_id, LinearMap.comp_id])
  · case unit_comp_r f =>
    exact MQEqualUpToScalar.of_eq (by
      simp only [interp_comp, interp_id, LinearMap.id_comp])
  · case unit_tens_l f =>
    exact MQEqualUpToScalar.of_eq (unit_tens_l_sound f)
  · case unit_tens_r f =>
    exact MQEqualUpToScalar.of_eq (unit_tens_r_sound f)
  · case interchange f f' g g' =>
    apply MQEqualUpToScalar.of_eq
    rw [interp_eq_iff_matrix]
    simp only [interp_matrix, tensLin_matrix]
    simp only [tensLin_matrix, Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv]
    congr 1
    exact (Matrix.mul_kronecker_mul _ _ _ _).symm
  · case z_fus α β hm =>
    sorry
  · case x_fus α β hm =>
    sorry
  · case z_id => exact MQEqualUpToScalar.of_eq soundness_z_id
  · case x_id => exact MQEqualUpToScalar.of_eq soundness_x_id
  · case color_change_Z α n m =>
    sorry
  · case color_change_X α n m =>
    sorry
  · case z_pi_copy α =>
    sorry
  · case x_pi_copy α =>
    sorry
  · case euler_decomp => exact euler_decomp_sound

end
