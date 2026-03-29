import QuantumInfo.Finite.Braket
import QuantumInfo.Finite.Qubit.Basic
import QuantumInfo.ForMathlib.Matrix
import ZxCalculus.MultiQubit.AST
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Denotational semantics for the ZX-calculus

This file interprets ZX diagrams with `n` inputs and `m` outputs as linear maps
between \(2^n\)- and \(2^m\)-dimensional complex vector spaces. It uses the
`QuantumInfo` library for kets, bras and standard single–qubit gates, together
with Mathlib's matrix, Kronecker product, and `Matrix.toLin'` infrastructure.

Multi–qubit systems are modelled as tensor powers of the single–qubit space,
and the basic ZX generators (spiders, swap, cup, cap, …) are given their usual
linear map semantics.
-/

open Matrix Complex Real
open Braket -- For ket/bra notation

noncomputable section

/-! ### Type definitions -/

/-- Linear maps between `n`-qubit and `m`-qubit spaces. -/
abbrev LinMap (n m : ℕ) := (Fin (2^n) → ℂ) →ₗ[ℂ] (Fin (2^m) → ℂ)

/-! ### Converting between kets and matrices -/

/-- Convert a Ket to a column vector (matrix representation) -/
def ketToVec {d : Type*} [Fintype d] (ψ : Ket d) : Matrix d (Fin 1) ℂ :=
  Matrix.of fun i _ => ψ i

/-- Convert a Bra to a row vector -/
def braToVec {d : Type*} [Fintype d] (ψ : Bra d) : Matrix (Fin 1) d ℂ :=
  Matrix.of fun _ j => ψ.vec j

/-! ### Basic single–qubit states -/

/-- Single–qubit state \`∣0⟩\` in the computational basis. -/
def ket0 : Ket (Fin 2) := Ket.basis 0

/-- Single–qubit state \`∣1⟩\` in the computational basis. -/
def ket1 : Ket (Fin 2) := Ket.basis 1

/-- As column vectors -/
def ket0_vec : Matrix (Fin 2) (Fin 1) ℂ := ketToVec ket0
def ket1_vec : Matrix (Fin 2) (Fin 1) ℂ := ketToVec ket1

/-- \`∣+⟩\`, the uniform superposition state. -/
def ketPlus : Ket (Fin 2) := Ket.normalize (fun _ => 1) ⟨0, by norm_num⟩

/-- \`∣-⟩\`, the orthogonal superposition state. -/
def ketMinus : Ket (Fin 2) :=
  Ket.normalize (fun i => if i = 0 then 1 else -1) ⟨0, by norm_num⟩

/-- As column vectors -/
def ketPlus_vec : Matrix (Fin 2) (Fin 1) ℂ := ketToVec ketPlus
def ketMinus_vec : Matrix (Fin 2) (Fin 1) ℂ := ketToVec ketMinus

/-! ### Tensor products for multi–qubit states -/

/-- Type-level function sending `n` to the type of an `n`-qubit system. -/
@[simp] def QubitSpace : ℕ → Type
  | 0 => Unit
  | 1 => Qubit
  | n + 2 => Qubit × QubitSpace (n + 1)

/-- `Fintype` instance for `QubitSpace`. -/
instance instFintypeQubitSpace : (n : ℕ) → Fintype (QubitSpace n)
  | 0 => show Fintype Unit from inferInstance
  | 1 => show Fintype Qubit from inferInstance
  | n + 2 => @instFintypeProd _ _ _ (instFintypeQubitSpace (n + 1))

/-- Tensor power \`∣ψ⟩^{⊗ n}\`. -/
def ket_pow (ψ : Ket Qubit) : (n : ℕ) → Ket (QubitSpace n)
  | 0 => Ket.basis ()
  | 1 => ψ
  | n + 2 => Ket.prod ψ (ket_pow ψ (n + 1))

/-- Equivalence between `QubitSpace n` and `Fin (2^n)`,
used to pass between product and flat indexing. -/
def qubitSpaceEquiv : (n : ℕ) → QubitSpace n ≃ Fin (2^n)
  | 0 => {
      toFun := fun _ => 0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun i => Fin.eq_of_val_eq (by simp)
    }
  | 1 => Equiv.refl _
  | n + 2 =>
      let rec_equiv := qubitSpaceEquiv (n + 1)
      -- QubitSpace (n+2) = Qubit × QubitSpace (n+1) ≃ Fin 2 × Fin (2^(n+1)) ≃ Fin (2^(n+2))
      (Equiv.prodCongr (Equiv.refl Qubit) rec_equiv).trans
        (finProdFinEquiv.trans (Equiv.cast (by ring_nf)))

/-- Convert a ket on `QubitSpace n` to a column vector with `Fin (2^n)` indexing. -/
def qubitSpaceToVec {n : ℕ} (ψ : Ket (QubitSpace n)) : Matrix (Fin (2^n)) (Fin 1) ℂ :=
  Matrix.of fun i _ => ψ.vec ((qubitSpaceEquiv n).symm i)

/-! ### Bell states -/

/-- Two–qubit basis state \`∣00⟩\`. -/
def ket00 : Ket (Fin 2 × Fin 2) := ket0 ⊗ ket0

/-- Two–qubit basis state \`∣11⟩\`. -/
def ket11 : Ket (Fin 2 × Fin 2) := ket1 ⊗ ket1

/-! ### Single–qubit gates -/

/-- Hadamard gate. -/
def H_gate : 𝐔[Fin 2] := Qubit.H

/-- Pauli `X` gate. -/
def X_gate : 𝐔[Fin 2] := Qubit.X

/-- Pauli `Z` gate. -/
def Z_gate : 𝐔[Fin 2] := Qubit.Z

def S_gate : 𝐔[Fin 2] := Qubit.S

def T_gate : 𝐔[Fin 2] := Qubit.T

/-- Extract the underlying matrix from a unitary. -/
def unitaryToMatrix {d : Type*} [Fintype d] [DecidableEq d] (U : 𝐔[d]) : Matrix d d ℂ :=
  U.val

/-- Controlled-NOT gate on two qubits.

The first qubit is the control and the second qubit is the target. -/
def CNOT_gate : 𝐔[Fin 2 × Fin 2] :=
  Qubit.controllize Qubit.X

def CNOT_matrix := Matrix.reindex finProdFinEquiv finProdFinEquiv (CNOT_gate.val)

/-- The matrix representation of CNOT is the standard 4×4 permutation matrix. -/
lemma CNOT_gate_matrix :
    CNOT_matrix =
      ![![(1:ℂ), 0, 0, 0],
        ![0, 1, 0, 0],
        ![0, 0, 0, 1],
        ![0, 0, 1, 0]] := by
        ext i j
        simp only [CNOT_matrix, CNOT_gate, Qubit.X, reindex_apply]
        fin_cases i <;> fin_cases j <;> rfl

/-! ### Spider operators (matrix form) -/

/-- Z-spider matrix with phase `α * π`, with `n` inputs and `m` outputs.

Matrix: \`∣0⟩^{⊗ m} ⟨0∣^{⊗ n} + e^{i α π} ∣1⟩^{⊗ m} ⟨1∣^{⊗ n}\`. -/
def Z_spider (α : ZMod 8) (n m : ℕ) : Matrix (Fin (2^m)) (Fin (2^n)) ℂ :=
  let phase := ((α.val : ℝ) * π) / 4
  -- Build |0⟩^⊗m and |1⟩^⊗m using ket_pow
  let ket0_m := ket_pow ket0 m
  let ket1_m := ket_pow ket1 m
  let ket0_n := ket_pow ket0 n
  let ket1_n := ket_pow ket1 n
  -- Convert to matrices with Fin (2^n) indexing
  let mat0_m := qubitSpaceToVec ket0_m
  let mat1_m := qubitSpaceToVec ket1_m
  let mat0_n := (qubitSpaceToVec ket0_n)ᴴ
  let mat1_n := (qubitSpaceToVec ket1_n)ᴴ
  -- Outer products: |0⟩^⊗m ⟨0|^⊗n + e^(iαπ) |1⟩^⊗m ⟨1|^⊗n
  mat0_m * mat0_n + (Complex.exp (Complex.I * phase) • (mat1_m * mat1_n))

/-- X-spider matrix with phase `α * π`.

Matrix: \`∣+⟩^{⊗ m} ⟨+∣^{⊗ n} + e^{i α π} ∣-⟩^{⊗ m} ⟨-∣^{⊗ n}\`. -/
def X_spider (α : ZMod 8) (n m : ℕ) : Matrix (Fin (2^m)) (Fin (2^n)) ℂ :=
  let phase := ((α.val : ℝ) * π) / 4
  let ketPlus_m := ket_pow ketPlus m
  let ketMinus_m := ket_pow ketMinus m
  let ketPlus_n := ket_pow ketPlus n
  let ketMinus_n := ket_pow ketMinus n
  let matPlus_m := qubitSpaceToVec ketPlus_m
  let matMinus_m := qubitSpaceToVec ketMinus_m
  let matPlus_n := (qubitSpaceToVec ketPlus_n)ᴴ
  let matMinus_n := (qubitSpaceToVec ketMinus_n)ᴴ
  matPlus_m * matPlus_n + (Complex.exp (Complex.I * phase) • (matMinus_m * matMinus_n))

/-! ### Swap Generator

The swap exchanges two subsystems: swap(|a⟩ₙ ⊗ |b⟩ₘ) = |b⟩ₘ ⊗ |a⟩ₙ

Equivalently: |00⟩⟨00| + |01⟩⟨10| + |10⟩⟨01| + |11⟩⟨11|
-/

def swap_matrix (n m : ℕ) : Matrix (Fin (2^(m+n))) (Fin (2^(n+m))) ℂ :=
  Matrix.of fun (i : Fin (2^(m+n))) (j : Fin (2^(n+m))) =>
    -- Decompose indices: i corresponds to output (m qubits then n qubits)
    --                    j corresponds to input (n qubits then m qubits)
    let m_out := i.val / (2^n)  -- First m qubits of output
    let n_out := i.val % (2^n)  -- Last n qubits of output
    let n_in := j.val / (2^m)   -- First n qubits of input
    let m_in := j.val % (2^m)   -- Last m qubits of input
    -- Swap connects input |n_in, m_in⟩ to output |m_in, n_in⟩
    if m_out = m_in && n_out = n_in then 1 else 0

/-! ### Matrix-level Generator Interpretation -/

/-- Interpret primitive ZX generators as matrices. -/
def interpGen_matrix {n m : ℕ} (g : Generator n m) : Matrix (Fin (2^m)) (Fin (2^n)) ℂ :=
  match g with
  | .empty => 1
  | .id => 1
  | .H => unitaryToMatrix H_gate
  | .Z α n m => Z_spider α n m
  | .X α n m => X_spider α n m
  | .cup =>
    -- Bell pair (|00⟩ + |11⟩) / √2
    let vec00 := ketToVec ket00
    let vec11 := ketToVec ket11
    Matrix.reindex finProdFinEquiv (Equiv.refl _) (vec00 + vec11)
  | .cap =>
    -- Bell measurement (⟨00| + ⟨11|) / √2
    let vec00 := ketToVec ket00
    let vec11 := ketToVec ket11
    Matrix.reindex (Equiv.refl _) finProdFinEquiv ((vec00 + vec11)ᴴ)

/-! ### Tensor Product for Matrices -/

open Kronecker

def tensLin_matrix {n₁ m₁ n₂ m₂}
  (A : Matrix (Fin (2 ^ m₁)) (Fin (2 ^ n₁)) ℂ)
  (B : Matrix (Fin (2 ^ m₂)) (Fin (2 ^ n₂)) ℂ) :
  Matrix (Fin (2^(m₁+m₂))) (Fin (2^(n₁+n₂))) ℂ :=
  Matrix.reindex
    (finProdFinEquiv.trans (Equiv.cast (by ring_nf)))
    (finProdFinEquiv.trans (Equiv.cast (by ring_nf)))
    (A ⊗ₖ B)

/-! ### Matrix-level interpretation -/

/-- Interpret ZX diagrams as matrices. -/
def interp_matrix {n m : ℕ} : ZxTerm n m → Matrix (Fin (2^m)) (Fin (2^n)) ℂ
  | .gen g => interpGen_matrix g
  | .comp f g => interp_matrix g * interp_matrix f
  | .tens f g => tensLin_matrix (interp_matrix f) (interp_matrix g)
  | .swap n m => swap_matrix n m

/-! ### Linear Map Interpretation -/

/-- Interpret primitive ZX generators as linear maps. -/
def interpGen {n m : ℕ} (g : Generator n m) : LinMap n m :=
  Matrix.toLin' (interpGen_matrix g)

/-- Tensor product of linear maps between qubit spaces. -/
def tensLin {n₁ m₁ n₂ m₂}
  (A : LinMap n₁ m₁) (B : LinMap n₂ m₂) : LinMap (n₁ + n₂) (m₁ + m₂) :=
  Matrix.toLin' (tensLin_matrix (LinearMap.toMatrix' A) (LinearMap.toMatrix' B))

namespace ZxCalcNotation
scoped[Zx] infixl:70 " ⊗ₗ " => tensLin
end ZxCalcNotation
open scoped Zx

/-- Interpret ZX diagrams as linear maps, using QuantumInfo infrastructure. -/
def interp {n m : ℕ} (t : ZxTerm n m) : LinMap n m :=
  Matrix.toLin' (interp_matrix t)

/-! ### Bridge lemmas between linear map and matrix interpretations -/

@[simp] lemma interp_eq_toLin'_matrix {n m : ℕ} (t : ZxTerm n m) :
    interp t = Matrix.toLin' (interp_matrix t) := rfl

@[simp] lemma interpGen_eq_toLin'_matrix {n m : ℕ} (g : Generator n m) :
    interpGen g = Matrix.toLin' (interpGen_matrix g) := rfl

end
