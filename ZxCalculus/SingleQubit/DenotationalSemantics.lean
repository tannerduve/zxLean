import ZxCalculus.SingleQubit.AST
import ZxCalculus.SingleQubit.Gates
import QuantumInfo.Finite.Braket
import QuantumInfo.Finite.Qubit.Basic
import QuantumInfo.ForMathlib.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Denotational semantics for single-qubit ZX diagrams

This file interprets single-qubit ZX diagrams as 2×2 complex matrices
(or scalars for 0→0 diagrams).

Single-qubit spiders have a particularly simple form:
- Z(α): |0⟩⟨0| + e^(iα·π/4) |1⟩⟨1| (diagonal in computational basis)
- X(α): |+⟩⟨+| + e^(iα·π/4) |-⟩⟨-| (diagonal in Hadamard basis)
-/

namespace SingleQubit

open Matrix Complex Real
open Braket SingleQubit

noncomputable section

/-! ### Type definitions -/

/-- Linear maps for single-qubit diagrams (2×2 complex matrices). -/
abbrev LinMap := Matrix (Fin 2) (Fin 2) ℂ

/-! ### Converting between kets and matrices -/

/-- Convert a Ket to a column vector (matrix representation) -/
def ketToVec {d : Type*} [Fintype d] (ψ : Ket d) : Matrix d (Fin 1) ℂ :=
  Matrix.of fun i _ => ψ i

/-- Convert a Bra to a row vector -/
def braToVec {d : Type*} [Fintype d] (ψ : Bra d) : Matrix (Fin 1) d ℂ :=
  Matrix.of fun _ j => ψ.vec j


/-! ### Spider operators -/

/--
Z-spider with phase `α * π/4` (1 → 1).

Matrix: `|0⟩⟨0| + e^(i·α·π/4) |1⟩⟨1|`, diagonal in the computational basis.
-/
def Z_spider (α : ZMod 8) : LinMap :=
  let phase := Complex.exp (Complex.I * ((α.val : ℝ) * π) / 4)
  ![![(1 : ℂ), (0 : ℂ)], ![(0 : ℂ), phase]]

/--
X-spider with phase `α * π/4` (1 → 1).
-/
def X_spider (α : ZMod 8) : LinMap :=
  let phase := Complex.exp (Complex.I * ((α.val : ℝ) * π) / 4)
  ![![(1 + phase) / 2, (1 - phase) / 2],
    ![(1 - phase) / 2, (1 + phase) / 2]]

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

/-- Extract the underlying matrix from a unitary. -/
def unitaryToMatrix {d : Type*} [Fintype d] [DecidableEq d] (U : 𝐔[d]) : Matrix d d ℂ :=
  U.val

-- Interpret a single-qubit ZX diagram as a 2×2 complex matrix.
def interp {n m : Bool} (z : ZxDiagram n m) : LinMap :=
match z with
| .empty => 1
| .id => 1
| .Z α => Z_spider α
| .X α => X_spider α
| .H => H_gate.val
| .comp f g => interp g * interp f

end

end SingleQubit
