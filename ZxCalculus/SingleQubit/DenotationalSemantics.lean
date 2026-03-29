import ZxCalculus.MultiQubit.DenotationalSemantics
import ZxCalculus.SingleQubit.AST

/-!
# Denotational semantics for single-qubit ZX diagrams

This file interprets single-qubit ZX diagrams as linear maps on 2-dimensional
complex vector spaces (equivalently, 2×2 complex matrices via `Matrix.toLin'`).

Single-qubit spiders have a particularly simple form:
- Z(α): |0⟩⟨0| + e^(iα·π/4) |1⟩⟨1| (diagonal in computational basis)
- X(α): |+⟩⟨+| + e^(iα·π/4) |-⟩⟨-| (diagonal in Hadamard basis)
-/

namespace SingleQubit

open Matrix Complex Real
open Braket SingleQubit

noncomputable section

/-! ### Type definitions -/

/-- Linear maps for single-qubit diagrams. -/
abbrev LinMap := (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)

/-! ### Spider operators (matrix form) -/

/--
Z-spider matrix with phase `α * π/4` (1 → 1).

Matrix: `|0⟩⟨0| + e^(i·α·π/4) |1⟩⟨1|`, diagonal in the computational basis.
-/
def Z_spider_matrix (α : ZMod 8) : Matrix (Fin 2) (Fin 2) ℂ :=
  let phase := Complex.exp (Complex.I * ((α.val : ℝ) * π) / 4)
  ![![(1 : ℂ), (0 : ℂ)], ![(0 : ℂ), phase]]

/--
X-spider matrix with phase `α * π/4` (1 → 1).
-/
def X_spider_matrix (α : ZMod 8) : Matrix (Fin 2) (Fin 2) ℂ :=
  let phase := Complex.exp (Complex.I * ((α.val : ℝ) * π) / 4)
  ![![(1 + phase) / 2, (1 - phase) / 2],
    ![(1 - phase) / 2, (1 + phase) / 2]]

/-- Z-spider as a linear map. -/
def Z_spider (α : ZMod 8) : LinMap := Matrix.toLin' (Z_spider_matrix α)

/-- X-spider as a linear map. -/
def X_spider (α : ZMod 8) : LinMap := Matrix.toLin' (X_spider_matrix α)

/-! ### Matrix-level interpretation (for proof convenience) -/

/-- Interpret a single-qubit ZX diagram as a 2×2 complex matrix. -/
def interp_matrix {n m : Bool} (z : ZxDiagram n m) : Matrix (Fin 2) (Fin 2) ℂ :=
  match z with
  | .empty => 1
  | .id => 1
  | .Z α => Z_spider_matrix α
  | .X α => X_spider_matrix α
  | .H => H_gate.val
  | .comp f g => interp_matrix g * interp_matrix f

/-! ### Linear map interpretation -/

/-- Interpret a single-qubit ZX diagram as a linear map on ℂ². -/
def interp {n m : Bool} (z : ZxDiagram n m) : LinMap :=
  Matrix.toLin' (interp_matrix z)

/-! ### Bridge lemmas -/

@[simp] lemma interp_eq_toLin'_matrix {n m : Bool} (z : ZxDiagram n m) :
    interp z = Matrix.toLin' (interp_matrix z) := rfl

end

end SingleQubit
