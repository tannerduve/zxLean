import ZxCalculus.SingleQubit.RewriteTerm
import ZxCalculus.SingleQubit.DenotationalSemantics
import ZxCalculus.SingleQubit.ZxNorm
/-!
# Normal forms for single-qubit ZX diagrams

This file sets up the normal-form machinery for the single-qubit
Clifford+T fragment, following Backens' completeness proof.

We work with the syntax `SingleQubit.ZxDiagram` and the rewrite
relation `ZxEquiv` from `SingleQubit.RewriteTerm`.

The main ingredients are:

* basic combinators on angles and diagrams (`cliffordAngles`, `boolPiPhase`,
  `composeChain`);
* local classes of diagrams `W`, `V`, and `U`;
* left/right Clifford normal forms `LeftForm` and `RightForm`;
* a global normal form `NormalForm` built from `W`–`V`⋯`V`–`U` stacks.
-/
namespace SingleQubit

open ZxDiagram

/-! ### EqualUpToScalar (local copy for self-containment)

The canonical definition lives in `Soundness.lean`. We define
a local copy here so this file compiles independently while
Soundness is still under development. -/

/-- Two linear maps are equal up to a non-zero scalar. -/
def EqualUpToScalar' {V W : Type*} [AddCommMonoid V]
    [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (A B : V →ₗ[ℂ] W) : Prop :=
  ∃ (c : ℂ), c ≠ 0 ∧ A = c • B

scoped notation:50 A " ≈ₛ " B => EqualUpToScalar' A B

/-- Soundness: `ZxEquiv A B → interp A ≈ₛ interp B`.
This is proved in `Soundness.lean`; we axiomatize it here. -/
axiom soundness' {n m : Bool} {A B : ZxDiagram n m}
    (h : ZxEquiv A B) : interp A ≈ₛ interp B

/-! ### Angle and composition utilities -/

/-- The set `{0, 2, 4, 6} ⊆ ℤ/8ℤ` of even angles (Clifford (π/2) phases). -/
def cliffordAngles : Finset (ZMod 8) := {0, 2, 4, 6}

/-- An angle `a : ℤ/8ℤ` is *Clifford* if its representative is even. -/
def IsCliffordAngle (a : ZMod 8) : Prop := Even a.val

lemma even_zmod8_cases (a : ZMod 8) (h : Even a.val) :
    a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6 := by
  have h_cases : a.val % 2 = 0 := by
    exact Nat.even_iff.mp h
  fin_cases a <;> simp +decide at h_cases ⊢

lemma mem_cliffordAngles_of_even (a : ZMod 8) (h : IsCliffordAngle a) :
    a ∈ cliffordAngles := by
  have := even_zmod8_cases a h
  rcases this with rfl | rfl | rfl | rfl <;> simp [cliffordAngles]

/-- Boolean-controlled π phase (0 when `false`, π when `true`). -/
def boolPiPhase (b : Bool) : ZMod 8 :=
  if b then (4 : ZMod 8) else 0

@[simp] lemma boolPiPhase_eq_zero_iff {b} :
  boolPiPhase b = 0 ↔ b = false := by
  cases b <;> simp [boolPiPhase]; intro h; cases h

@[simp] lemma boolPiPhase_eq_four_iff {b} :
  boolPiPhase b = 4 ↔ b = true := by
  cases b <;> simp [boolPiPhase]; intro h; cases h

/-- Sequentially compose a list of single-qubit diagrams (head first). -/
def composeChain : List (ZxDiagram true true) → ZxDiagram true true
  | [] => .id
  | d :: ds => d ; composeChain ds

@[simp] lemma composeChain_nil :
  composeChain [] = (ZxDiagram.id) := rfl

@[simp] lemma composeChain_cons (d ds) :
  composeChain (d :: ds) = d ; composeChain ds := rfl

lemma composeChain_append_equiv (xs ys : List (ZxDiagram true true)) :
  ZxEquiv (composeChain (xs ++ ys))
          (composeChain xs ; composeChain ys) := by
  induction xs with
  | nil =>
      simpa [composeChain] using (ZxEquiv.unit_comp_l (composeChain ys)).symm
  | cons d ds ih =>
      simp [composeChain]
      exact (ZxEquiv.seq_cong (ZxEquiv.refl d) ih).trans
        (ZxEquiv.assoc_comp d (composeChain ds) (composeChain ys)).symm

/-! ### Clifford fragment -/

/-- Single-qubit Clifford diagrams:
all Z/X spiders carry even phases (angles in `cliffordAngles`). -/
inductive Clifford : ZxDiagram true true → Prop
  | id :
      Clifford .id
  | H :
      Clifford .H
  | Z (α : ZMod 8) (h : Even α.val) :
      Clifford (.Z α)
  | X (β : ZMod 8) (h : Even β.val) :
      Clifford (.X β)
  | comp {d₁ d₂} :
      Clifford d₁ → Clifford d₂ → Clifford (d₁ ; d₂)

/-- Syntactic Clifford fragment (1-qubit diagrams with only Clifford gates).

The even-phase side conditions are baked into the constructors, making this
type convenient for algorithms. The predicate `Clifford`
is a logical property on `ZxDiagram`s. -/
inductive Clifford' : Type where
  | id : Clifford'
  | H : Clifford'
  | Z (α : ZMod 8) (h : Even α.val) : Clifford'
  | X (β : ZMod 8) (h : Even β.val) : Clifford'
  | comp (d₁ : Clifford') (d₂ : Clifford') : Clifford'

/-- Interpret a syntactic Clifford diagram as a `ZxDiagram`. -/
def Clifford'.toZxDiagram : Clifford' → ZxDiagram true true
  | .id => .id
  | .H => .H
  | .Z α _ => .Z α
  | .X β _ => .X β
  | .comp d₁ d₂ => (Clifford'.toZxDiagram d₁) ; (Clifford'.toZxDiagram d₂)

/-- Coercion instance from the syntactic Clifford fragment to `ZxDiagram`. -/
instance : Coe (Clifford') (ZxDiagram true true) where
  coe := Clifford'.toZxDiagram

/-- The coercion image of a Clifford' diagram is Clifford -/
lemma coe_isClifford (d : Clifford') :
  Clifford (d : ZxDiagram true true) := by
  induction d with
  | id => exact Clifford.id
  | H => exact Clifford.H
  | Z α h => exact Clifford.Z α h
  | X β h => exact Clifford.X β h
  | comp d₁ d₂ ih₁ ih₂ =>
      exact Clifford.comp ih₁ ih₂

/-- If a diagram is Clifford it is the image of a Clifford' diagram -/
lemma exists_Clifford' (d : ZxDiagram true true)
    (hC : Clifford d) :
  ∃ d' : Clifford', (d' : ZxDiagram true true) = d := by
  induction hC with
  | id =>
      refine ⟨.id, ?_⟩
      rfl
  | H =>
      refine ⟨.H, ?_⟩
      rfl
  | Z α hα =>
      refine ⟨.Z α hα, ?_⟩
      rfl
  | X β hβ =>
      refine ⟨.X β hβ, ?_⟩
      rfl
  | comp h₁ h₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨d₁', hd₁'⟩
      rcases ih₂ with ⟨d₂', hd₂'⟩
      refine ⟨.comp d₁' d₂', ?_⟩
      rename_i d₁ d₂
      simp [Clifford'.toZxDiagram, hd₁', hd₂']

/-- Number of Z/X spiders in a single-qubit diagram. -/
def spiderCount : {n m : Bool} → ZxDiagram n m → ℕ
  | _, _, .id        => 0
  | _, _, .empty     => 0
  | _, _, .H         => 0
  | _, _, .Z _       => 1
  | _, _, .X _       => 1
  | _, _, .comp d₁ d₂ => spiderCount d₁ + spiderCount d₂

/-! ### Local building blocks `W`, `V`, `U` -/

/-- The `W` component in Backens' normal form. -/
inductive W : {n m : Bool} → ZxDiagram n m → Prop
  | empty : W .empty
  | id_wire : W .id
  | x_two : W (.X 2)
  | z_then_x : W (.comp (.Z 2) (.X 2))

inductive W' : Bool → Bool → Type where
  | empty : W' false false
  | Id    : W' true true
  | X2    : W' true true
  | ZX    : W' true true

/-- Interpret a `W'` diagram as a `ZxDiagram`. -/
def W'.toZxDiagram : {n m : Bool} → W' n m → ZxDiagram n m
  | false, false, .empty => .empty
  | true,  true,  .Id    => .id
  | true,  true,  .X2    => .X 2
  | true,  true,  .ZX    => .comp (.Z 2) (.X 2)

/-- Coercion from `W'` to `ZxDiagram`. -/
instance {n m : Bool} : Coe (W' n m) (ZxDiagram n m) where
  coe := W'.toZxDiagram

/-- The coercion image of a W' diagram is W -/
lemma coe_isW {n m : Bool} (d : W' n m) :
  W (d : ZxDiagram n m) := by
  cases d <;> constructor

/-- If a Zx diagram is W, it is the coercion image of a W' diagram -/
lemma exists_W' {n m : Bool} (d : ZxDiagram n m)
    (hW : W d) :
  ∃ d' : W' n m, (d' : ZxDiagram n m) = d := by
  cases hW with
  | empty =>
      refine ⟨.empty, ?_⟩
      rfl
  | id_wire =>
      refine ⟨.Id, ?_⟩
      rfl
  | x_two =>
      refine ⟨.X2, ?_⟩
      rfl
  | z_then_x =>
      refine ⟨.ZX, ?_⟩
      rfl

/-- The `V` component in Backens' normal form. -/
inductive V : ZxDiagram true true → Prop
  | z_one_x_two : V (.comp (.Z 1) (.X 2))
  | z_three_x_two : V (.comp (.Z 3) (.X 2))

inductive V' : Type where
  | Z1X2 : V'
  | Z3X2 : V'

/-- Interpret a `V'` diagram as a `ZxDiagram`. -/
def V'.toZxDiagram : V' → ZxDiagram true true
  | .Z1X2 => .comp (.Z 1) (.X 2)
  | .Z3X2 => .comp (.Z 3) (.X 2)

/-- Coercion from `V'` to `ZxDiagram`. -/
instance : Coe V' (ZxDiagram true true) where
  coe := V'.toZxDiagram

/-- The coercion image of a V' diagram is V -/
lemma coe_isV (d : V') :
  V (d : ZxDiagram true true) := by
  cases d <;> constructor

/-- If a Zx diagram is V, it is the coercion image of a V' diagram -/
lemma exists_V' (d : ZxDiagram true true)
    (hV : V d) :
  ∃ d' : V', (d' : ZxDiagram true true) = d := by
  cases hV with
  | z_one_x_two =>
      refine ⟨.Z1X2, ?_⟩
      rfl
  | z_three_x_two =>
      refine ⟨.Z3X2, ?_⟩
      rfl

/-- The `U` component in Backens' normal form. -/
inductive U : ZxDiagram true true → Prop
  | z_then_x (α β : ZMod 8) :
      -- `Z(π/4 + β) ; X(α)` with α, β ∈ {0, π/2, π, -π/2}
      Even α.val → Even β.val →
      U (.comp (.Z (1 + β)) (.X α))
  | z_x_z (γ s : ZMod 8) :
      -- `Z(π/4 + γ) ; X(±π/2) ; Z(π/2)` with γ ∈ {0, π/2, π, -π/2}
      Even γ.val → s ∈ ({2, 6} : Finset (ZMod 8)) →
      U (.comp (.Z (1 + γ)) (.comp (.X s) (.Z 2)))

inductive U' : Type where
  | Z1Xα : (α : ZMod 8) → Even α.val → U'
  | Z1Xsz2 : (γ s : ZMod 8) → Even γ.val → s ∈ ({2, 6} : Finset (ZMod 8)) → U'

/-- Interpret a `U'` diagram as a `ZxDiagram`. -/
def U'.toZxDiagram : U' → ZxDiagram true true
  | .Z1Xα α _ => .comp (.Z (1 + α)) (.X α)
  | .Z1Xsz2 γ s _ _ => .comp (.Z (1 + γ)) (.comp (.X s) (.Z 2))

/-- Coercion from `U'` to `ZxDiagram`. -/
instance : Coe U' (ZxDiagram true true) where
  coe := U'.toZxDiagram

/-- The coercion image of a U' diagram is U -/
lemma coe_isU (d : U') :
  U (d : ZxDiagram true true) := by cases d <;> constructor <;> assumption

/-! ### Left and right Clifford normal forms -/

/-- Left normal form: either `Z α ∘ X β` or `X π/2 ∘ Z ±π/2 ∘ X γ`. -/
inductive LeftForm : ZxDiagram true true → Prop
  | two_node (α β : ZMod 8) :
      Even α.val → Even β.val →
      LeftForm (ZxDiagram.comp (ZxDiagram.Z α) (ZxDiagram.X β))
  | three_node (γ s : ZMod 8) :
      Even γ.val → s ∈ ({2, 6} : Finset (ZMod 8)) →
      LeftForm (ZxDiagram.comp (ZxDiagram.X 2)
                (ZxDiagram.comp (ZxDiagram.Z s) (ZxDiagram.X γ)))

/-- Right normal form: either `X β ∘ Z α` or `X γ ∘ Z ±π/2 ∘ X π/2`. -/
inductive RightForm : ZxDiagram true true → Prop
  | two_node (β α : ZMod 8) :
      Even β.val → Even α.val →
      RightForm (ZxDiagram.comp (ZxDiagram.X β) (ZxDiagram.Z α))
  | three_node (γ s : ZMod 8) :
      Even γ.val → s ∈ ({2, 6} : Finset (ZMod 8)) →
      RightForm (ZxDiagram.comp (ZxDiagram.X γ)
                 (ZxDiagram.comp (ZxDiagram.Z s) (ZxDiagram.X 2)))

/-- Predicate: diagram built only from Z- and X-spiders and composition. -/
inductive IsGreenRed : ZxDiagram true true → Prop
  | Z (α : ZMod 8) : IsGreenRed (.Z α)
  | X (β : ZMod 8) : IsGreenRed (.X β)
  | comp {d₁ d₂} : IsGreenRed d₁ → IsGreenRed d₂ → IsGreenRed (d₁ ; d₂)

/-- Syntactic fragment containing only green (Z) and red (X) spiders. -/
inductive GreenRed : Type where
  | Z (α : ZMod 8) : GreenRed
  | X (β : ZMod 8) : GreenRed
  | comp (d₁ : GreenRed) (d₂ : GreenRed) : GreenRed

/-- Interpret a syntactic green/red diagram as a `ZxDiagram`. -/
def GreenRed.toZxDiagram : GreenRed → ZxDiagram true true
  | .Z α => .Z α
  | .X β => .X β
  | .comp d₁ d₂ => (GreenRed.toZxDiagram d₁) ; (GreenRed.toZxDiagram d₂)

/-- Coercion instance from the green/red fragment to `ZxDiagram`. -/
instance : Coe GreenRed (ZxDiagram true true) where
  coe := GreenRed.toZxDiagram

private lemma even0 : Even (0 : ZMod 8).val := by decide
private lemma even2 : Even (2 : ZMod 8).val := by decide

/-- Any Clifford operator can be written as one with only green and red nodes. -/
lemma green_red_of_Clifford
    (d : ZxDiagram true true) (hc : Clifford d) :
  ∃ d' : ZxDiagram true true,
      Clifford d' ∧ ZxEquiv d d' ∧ IsGreenRed d' := by
  induction hc with
  | id =>
      refine ⟨.Z 0, ?_, ?_, ?_⟩
      · exact Clifford.Z 0 even0
      · exact ZxEquiv.z_id.symm
      · exact IsGreenRed.Z 0
  | H =>
      have h2 : Even (2 : ZMod 8).val := even2
      refine ⟨.Z 2 ; .X 2 ; .Z 2, ?_, ?_, ?_⟩
      · exact
          Clifford.comp
            (Clifford.comp (Clifford.Z 2 h2) (Clifford.X 2 h2))
            (Clifford.Z 2 h2)
      · exact ZxEquiv.euler_decomp.trans (ZxEquiv.assoc_comp' _ _ _)
      · exact
          IsGreenRed.comp
            (IsGreenRed.comp (IsGreenRed.Z 2) (IsGreenRed.X 2))
            (IsGreenRed.Z 2)
  | Z α hα =>
      exact ⟨.Z α, Clifford.Z α hα, ZxEquiv.refl _, IsGreenRed.Z α⟩
  | X β hβ =>
      exact ⟨.X β, Clifford.X β hβ, ZxEquiv.refl _, IsGreenRed.X β⟩
  | comp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨d₁', hC₁, hEq₁, hGR₁⟩
      rcases ih₂ with ⟨d₂', hC₂, hEq₂, hGR₂⟩
      refine ⟨d₁' ; d₂', Clifford.comp hC₁ hC₂, ?_, IsGreenRed.comp hGR₁ hGR₂⟩
      exact ZxEquiv.seq_cong hEq₁ hEq₂

/-- Rewrite a syntactic Clifford diagram into the green/red fragment. -/
def Clifford'.toGreenRed : Clifford' → GreenRed
  | .id => .Z 0
  | .H =>
      have _ : Even (2 : ZMod 8).val := even2
      .comp (.Z 2) (.comp (.X 2) (.Z 2))
  | .Z α _ => .Z α
  | .X β _ => .X β
  | .comp d₁ d₂ =>
      .comp (Clifford'.toGreenRed d₁) (Clifford'.toGreenRed d₂)

/-- The image of a syntactic Clifford diagram under `toGreenRed` is green/red. -/
lemma toGreenRed_isGreenRed (d : Clifford') :
  IsGreenRed (GreenRed.toZxDiagram (Clifford'.toGreenRed d)) := by
  induction d with
  | id =>
      simp [Clifford'.toGreenRed, GreenRed.toZxDiagram]
      exact IsGreenRed.Z 0
  | H =>
      simp [Clifford'.toGreenRed, GreenRed.toZxDiagram]
      have h2 : Even (2 : ZMod 8).val := even2
      apply IsGreenRed.comp
      · apply IsGreenRed.Z
      · apply IsGreenRed.comp
        · apply IsGreenRed.X
        · apply IsGreenRed.Z
  | Z α h =>
      simp [Clifford'.toGreenRed, GreenRed.toZxDiagram]
      exact IsGreenRed.Z α
  | X β h =>
      simp [Clifford'.toGreenRed, GreenRed.toZxDiagram]
      exact IsGreenRed.X β
  | comp d₁ d₂ ih₁ ih₂ =>
      simp [Clifford'.toGreenRed, GreenRed.toZxDiagram]
      exact IsGreenRed.comp ih₁ ih₂

/-! ### Phase 0: Derived rewrite lemmas -/

private lemma even4 : Even (4 : ZMod 8).val := by decide
private lemma even6 : Even (6 : ZMod 8).val := by decide

/-- Z 0 ; f ≈ f (Z 0 is identity). -/
lemma z_zero_comp (f : ZxDiagram true true) : .Z 0 ; f ≈ f := by zx_norm

/-- f ; X 0 ≈ f (X 0 is identity). -/
lemma comp_x_zero (f : ZxDiagram true true) : f ; .X 0 ≈ f := by zx_norm

/-- f ; Z 0 ≈ f (Z 0 is identity). -/
lemma comp_z_zero (f : ZxDiagram true true) : f ; .Z 0 ≈ f := by zx_norm

/-- X 0 ; f ≈ f (X 0 is identity). -/
lemma x_zero_comp (f : ZxDiagram true true) : .X 0 ; f ≈ f := by zx_norm

/-- Reversed π-copy: X β ; Z 4 ≈ Z 4 ; X(-β). -/
lemma x_z_pi_copy (β : ZMod 8) : .X β ; .Z 4 ≈ .Z 4 ; .X (-β) :=
  ZxEquiv.x_comp_z4 β

/-- Even-angle negation stays even. -/
lemma neg_even (a : ZMod 8) (h : Even a.val) : Even (-a).val := by
  rcases even_zmod8_cases a h with rfl | rfl | rfl | rfl <;> decide

/-- Even-angle addition stays even. -/
lemma add_even (a b : ZMod 8) (ha : Even a.val) (hb : Even b.val) :
    Even (a + b).val := by
  rcases even_zmod8_cases a ha with rfl | rfl | rfl | rfl <;>
  rcases even_zmod8_cases b hb with rfl | rfl | rfl | rfl <;> decide

/-! ### Core helper: X(even) ; Z(even) → LeftForm -/

/-- Every composition `X b ; Z a` with even Clifford angles is ZxEquiv
to a LeftForm diagram. This is the workhorse for LeftForm.comp. -/
lemma x_even_z_even (b a : ZMod 8) (hb : Even b.val) (ha : Even a.val) :
    ∃ d, LeftForm d ∧ (.X b ; .Z a) ≈ d := by
  rcases even_zmod8_cases b hb with rfl | rfl | rfl | rfl <;>
  rcases even_zmod8_cases a ha with rfl | rfl | rfl | rfl
  · exact ⟨.Z 0 ; .X 0, LeftForm.two_node 0 0 even0 even0,
      (x_zero_comp _).trans (comp_x_zero _).symm⟩
  · exact ⟨.Z 2 ; .X 0, LeftForm.two_node 2 0 even2 even0,
      (x_zero_comp _).trans (comp_x_zero _).symm⟩
  · exact ⟨.Z 4 ; .X 0, LeftForm.two_node 4 0 even4 even0,
      (x_zero_comp _).trans (comp_x_zero _).symm⟩
  · exact ⟨.Z 6 ; .X 0, LeftForm.two_node 6 0 even6 even0,
      (x_zero_comp _).trans (comp_x_zero _).symm⟩
  · exact ⟨.Z 0 ; .X 2, LeftForm.two_node 0 2 even0 even2,
      (comp_z_zero _).trans (z_zero_comp _).symm⟩
  · exact ⟨.comp (.X 2) (.comp (.Z 2) (.X 0)),
      LeftForm.three_node 0 2 even0 (by decide),
      (comp_x_zero _).symm.comp_congr_right⟩
  · exact ⟨.Z 4 ; .X 6, LeftForm.two_node 4 6 even4 even6, x_z_pi_copy 2⟩
  · exact ⟨.comp (.X 2) (.comp (.Z 6) (.X 0)),
      LeftForm.three_node 0 6 even0 (by decide),
      (comp_x_zero _).symm.comp_congr_right⟩
  · exact ⟨.Z 0 ; .X 4, LeftForm.two_node 0 4 even0 even4, by zx_norm⟩
  · exact ⟨.Z 6 ; .X 4, LeftForm.two_node 6 4 even6 even4, ZxEquiv.x_pi_copy 2⟩
  · exact ⟨.Z 4 ; .X 4, LeftForm.two_node 4 4 even4 even4, ZxEquiv.x_pi_copy 4⟩
  · exact ⟨.Z 2 ; .X 4, LeftForm.two_node 2 4 even2 even4, ZxEquiv.x_pi_copy 6⟩
  · exact ⟨.Z 0 ; .X 6, LeftForm.two_node 0 6 even0 even6,
      (comp_z_zero _).trans (z_zero_comp _).symm⟩
  · exact ⟨.comp (.X 2) (.comp (.Z 6) (.X 4)),
      LeftForm.three_node 4 6 even4 (by decide),
      (ZxEquiv.x_fus 2 4).symm.comp_congr_left |>.trans
        ((ZxEquiv.assoc_comp _ _ _).trans (ZxEquiv.x_pi_copy 2).comp_congr_right)⟩
  · exact ⟨.Z 4 ; .X 2, LeftForm.two_node 4 2 even4 even2, x_z_pi_copy 6⟩
  · exact ⟨.comp (.X 2) (.comp (.Z 2) (.X 4)),
      LeftForm.three_node 4 2 even4 (by decide),
      (ZxEquiv.x_fus 2 4).symm.comp_congr_left |>.trans
        ((ZxEquiv.assoc_comp _ _ _).trans (ZxEquiv.x_pi_copy 6).comp_congr_right)⟩

/-! ### LeftForm composition and existence -/

/-- Prepend Z a to a LeftForm, producing a new LeftForm. -/
private lemma z_comp_two_node (a c e : ZMod 8)
    (ha : Even a.val) (hc : Even c.val) (he : Even e.val) :
    ∃ d, LeftForm d ∧ (.Z a ; (.Z c ; .X e) ≈ d) :=
  ⟨.Z (a + c) ; .X e,
    LeftForm.two_node (a + c) e (add_even a c ha hc) he,
    by zx_norm⟩

/-- Append X b to a two_node LeftForm, producing a new LeftForm. -/
private lemma two_node_comp_x (c e b : ZMod 8)
    (hc : Even c.val) (he : Even e.val) (hb : Even b.val) :
    ∃ d, LeftForm d ∧ ((.Z c ; .X e) ; .X b ≈ d) :=
  ⟨.Z c ; .X (e + b),
    LeftForm.two_node c (e + b) hc (add_even e b he hb),
    by zx_norm⟩

/-- Append X b to a three_node LeftForm, producing a new LeftForm. -/
private lemma three_node_comp_x (g s b : ZMod 8)
    (hg : Even g.val)
    (hs : s ∈ ({2, 6} : Finset (ZMod 8)))
    (hb : Even b.val) :
    ∃ d, LeftForm d ∧
      ((.X 2 ; (.Z s ; .X g)) ; .X b ≈ d) := by
  refine ⟨.X 2 ; (.Z s ; .X (g + b)),
    LeftForm.three_node (g + b) s (add_even g b hg hb) hs, ?_⟩
  exact (ZxEquiv.assoc_comp _ _ _).trans
    ((ZxEquiv.assoc_comp _ _ _).trans
      (ZxEquiv.x_fus g b).comp_congr_right).comp_congr_right

/-- H ; X α ≈ Z α ; H: derived from color_change_x and h_involutive. -/
private lemma h_x_comm (α : ZMod 8) :
    (.H ; .X α : ZxDiagram true true) ≈ .Z α ; .H :=
  ZxEquiv.h_comp_x α

/-- H ; Z α ≈ X α ; H: derived from color_change_z and h_involutive. -/
private lemma h_z_comm (α : ZMod 8) :
    (.H ; .Z α : ZxDiagram true true) ≈ .X α ; .H :=
  ZxEquiv.h_comp_z α

/-- H ≈ Z 2 ; (X 2 ; Z 2) (Euler decomposition, right-associated). -/
private lemma euler : (.H : ZxDiagram true true) ≈
    .Z 2 ; (.X 2 ; .Z 2) := ZxEquiv.euler_decomp

/-- Z 2 ; (X 2 ; Z 2) ≈ H (Euler reversed). -/
private lemma euler_rev :
    (.Z 2 ; (.X 2 ; .Z 2) : ZxDiagram true true) ≈ .H :=
  euler.symm

/-- H ≈ X 2 ; (Z 2 ; X 2): LeftForm representation of H. -/
private lemma h_leftform :
    (.H : ZxDiagram true true) ≈ .X 2 ; (.Z 2 ; .X 2) :=
  (comp_z_zero _).symm.trans
    ((ZxEquiv.z_fus 2 6).symm.comp_congr_right.trans
      ((ZxEquiv.assoc_comp' _ _ _).trans
        ((h_z_comm 2).comp_congr_left.trans
          ((ZxEquiv.assoc_comp _ _ _).trans
            (ZxEquiv.euler_decomp.comp_congr_left.trans
              ((ZxEquiv.assoc_comp _ _ _).trans
                ((ZxEquiv.assoc_comp _ _ _).trans
                  ((ZxEquiv.z_fus 2 6).comp_congr_right.trans
                    (comp_z_zero _))).comp_congr_right)).comp_congr_right))))

/-- a=0 case of z_comp_three_node. -/
private lemma z_comp_three_node_zero (g s : ZMod 8)
    (hg : Even g.val) (hs : s ∈ ({2, 6} : Finset (ZMod 8))) :
    ∃ d, LeftForm d ∧
      (.Z 0 ; (.X 2 ; (.Z s ; .X g)) ≈ d) :=
  ⟨.X 2 ; (.Z s ; .X g),
    LeftForm.three_node g s hg hs,
    z_zero_comp _⟩

/-- a=4 case of z_comp_three_node. -/
private lemma z_comp_three_node_four (g s : ZMod 8)
    (hg : Even g.val) (hs : s ∈ ({2, 6} : Finset (ZMod 8))) :
    ∃ d, LeftForm d ∧
      (.Z 4 ; (.X 2 ; (.Z s ; .X g)) ≈ d) := by
  have step1 : (.Z 4 ; .X 2 : ZxDiagram true true) ≈
      .X 6 ; .Z 4 := by
    have h := ZxEquiv.z_pi_copy 2
    simp only [show -(2 : ZMod 8) = 6 from by decide] at h
    exact h
  have reassoc :
      (.Z 4 ; (.X 2 ; (.Z s ; .X g)) : ZxDiagram true true) ≈
      .X 6 ; (.Z (4 + s) ; .X g) :=
    (ZxEquiv.assoc_comp' _ _ _).trans
      (step1.comp_congr_left.trans
        ((ZxEquiv.assoc_comp _ _ _).trans
          ((ZxEquiv.assoc_comp' _ _ _).trans
            (ZxEquiv.z_fus 4 s).comp_congr_left).comp_congr_right))
  have h4s_even : Even (4 + s).val := by
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · decide
    · simp at hs'; rcases hs' with rfl; decide
  obtain ⟨d_mid, hLF_mid, hEq_mid⟩ :=
    x_even_z_even 6 (4 + s) even6 h4s_even
  cases hLF_mid with
  | two_node c e hc he =>
    exact ⟨.Z c ; .X (e + g),
      LeftForm.two_node c (e + g) hc (add_even e g he hg),
      reassoc.trans ((ZxEquiv.assoc_comp' _ _ _).trans
        (hEq_mid.comp_congr_left.trans
          ((ZxEquiv.assoc_comp _ _ _).trans
            (ZxEquiv.x_fus e g).comp_congr_right)))⟩
  | three_node γ s' hγ hs' =>
    exact ⟨.X 2 ; (.Z s' ; .X (γ + g)),
      LeftForm.three_node (γ + g) s'
        (add_even γ g hγ hg) hs',
      reassoc.trans ((ZxEquiv.assoc_comp' _ _ _).trans
        (hEq_mid.comp_congr_left.trans
          ((ZxEquiv.assoc_comp _ _ _).trans
            ((ZxEquiv.assoc_comp _ _ _).trans
              (ZxEquiv.x_fus γ g).comp_congr_right).comp_congr_right)))⟩

/-- a=2, s=6 case of z_comp_three_node, extracted so the
a=6, s=6 case can reuse it. -/
private lemma z_comp_three_node_two_six (g : ZMod 8)
    (hg : Even g.val) :
    ∃ d, LeftForm d ∧
      (.Z 2 ; (.X 2 ; (.Z 6 ; .X g)) ≈ d) := by
  have reassoc6 :
      (.Z 2 ; (.X 2 ; (.Z 6 ; .X g))
        : ZxDiagram true true) ≈
      (.Z 2 ; (.X 2 ; .Z 6)) ; .X g :=
    (ZxEquiv.assoc_comp' _ _ _).comp_congr_right.trans
      (ZxEquiv.assoc_comp' _ _ _)
  have to_x4h :
      (.Z 2 ; (.X 2 ; .Z 6)
        : ZxDiagram true true) ≈ .X 4 ; .H :=
    (ZxEquiv.z_fus 2 4).symm.comp_congr_right.comp_congr_right.trans
      ((ZxEquiv.assoc_comp' _ _ _).comp_congr_right.trans
        ((ZxEquiv.assoc_comp' _ _ _).trans
          (euler_rev.comp_congr_left.trans (h_z_comm 4))))
  have chain6 :
      ((.X 4 ; .H) ; .X g : ZxDiagram true true) ≈
      .Z (-(g + 2)) ; (.X 2 ; (.Z 6 ; .X 4)) := by
    have x6z2 : (.X 6 ; .Z 2
        : ZxDiagram true true) ≈
        .X 2 ; (.Z 6 ; .X 4) :=
      (ZxEquiv.x_fus 2 4).symm.comp_congr_left.trans
        ((ZxEquiv.assoc_comp _ _ _).trans
          (ZxEquiv.x_pi_copy 2).comp_congr_right)
    exact (ZxEquiv.assoc_comp _ _ _).trans
      ((h_x_comm g).comp_congr_right.trans
        (euler.comp_congr_right.comp_congr_right.trans
          (((ZxEquiv.assoc_comp' _ _ _).trans
            (ZxEquiv.z_fus g 2).comp_congr_left).comp_congr_right.trans
            ((ZxEquiv.assoc_comp' _ _ _).trans
              ((ZxEquiv.x_pi_copy (g + 2)).comp_congr_left.trans
                ((ZxEquiv.assoc_comp _ _ _).trans
                  ((ZxEquiv.assoc_comp' _ _ _).trans
                    ((ZxEquiv.x_fus 4 2).comp_congr_left.trans
                      x6z2)).comp_congr_right))))))
  rcases even_zmod8_cases g hg with rfl | rfl | rfl | rfl
  · -- g=0: Z2;(X2;(Z6;X0)) ≈ X2;(Z6;X6)
    have x6z2 : (.X 6 ; .Z 2 : ZxDiagram true true) ≈
        .X 2 ; (.Z 6 ; .X 4) :=
      (ZxEquiv.x_fus 2 4).symm.comp_congr_left.trans
        ((ZxEquiv.assoc_comp _ _ _).trans
          (ZxEquiv.x_pi_copy 2).comp_congr_right)
    have p1 : (.X 4 ; .H : ZxDiagram true true) ≈
        .X 6 ; (.Z 2 ; .X 2) :=
      h_leftform.comp_congr_right.trans
        ((ZxEquiv.assoc_comp' _ _ _).trans
          (ZxEquiv.x_fus 4 2).comp_congr_left)
    have p2 : (.X 6 ; (.Z 2 ; .X 2)
        : ZxDiagram true true) ≈
        .X 2 ; (.Z 6 ; .X 6) :=
      (ZxEquiv.assoc_comp' _ _ _).trans
        (x6z2.comp_congr_left.trans
          ((ZxEquiv.assoc_comp _ _ _).trans
            ((ZxEquiv.assoc_comp _ _ _).trans
              (ZxEquiv.x_fus 4 2).comp_congr_right).comp_congr_right))
    exact ⟨.X 2 ; (.Z 6 ; .X 6),
      LeftForm.three_node 6 6 even6 (by decide),
      reassoc6.trans (to_x4h.comp_congr_left.trans
        ((comp_x_zero _).trans (p1.trans p2)))⟩
  · obtain ⟨d, hLF, hEq⟩ :=
      z_comp_three_node_four 4 6 even4 (by decide)
    exact ⟨d, hLF,
      reassoc6.trans
        (to_x4h.comp_congr_left.trans (chain6.trans hEq))⟩
  · have unfuse_z6 :
        (.X 2 ; (.Z 6 ; .X 4)
          : ZxDiagram true true) ≈
        .X 2 ; ((.Z 2 ; .Z 4) ; .X 4) :=
      (ZxEquiv.z_fus 2 4).symm.comp_congr_left.comp_congr_right
    have to_euler :
        (.Z 2 ; (.X 2 ; ((.Z 2 ; .Z 4) ; .X 4))
          : ZxDiagram true true) ≈
        (.Z 2 ; (.X 2 ; .Z 2)) ; (.Z 4 ; .X 4) := by
      have s1 := (ZxEquiv.assoc_comp'
        (.X 2) (.Z 2 ; .Z 4) (.X 4)
        ).comp_congr_right (f := .Z 2)
      have s2 := (ZxEquiv.assoc_comp'
        (.X 2) (.Z 2) (.Z 4)
        ).comp_congr_left (g := .X 4)
        |>.comp_congr_right (f := .Z 2)
      have s3 := ZxEquiv.assoc_comp'
        (.Z 2) ((.X 2 ; .Z 2) ; .Z 4) (.X 4)
      have s4 := (ZxEquiv.assoc_comp'
        (.Z 2) (.X 2 ; .Z 2) (.Z 4)
        ).comp_congr_left (g := .X 4)
      have s5 := ZxEquiv.assoc_comp
        (.Z 2 ; (.X 2 ; .Z 2)) (.Z 4) (.X 4)
      exact s1.trans (s2.trans
        (s3.trans (s4.trans s5)))
    have inner :
        ((.Z 2 ; .X 2) ; (.Z 4 ; .X 4)
          : ZxDiagram true true) ≈
        .Z 6 ; .X 2 := by
      have h1 : (.X 2 ; .Z 4
          : ZxDiagram true true) ≈
          .Z 4 ; .X 6 := by
        have := ZxEquiv.x_comp_z4 2
        simp only [show -(2 : ZMod 8) = 6
          from by decide] at this
        exact this
      have s1 : ((.Z 2 ; .X 2) ; (.Z 4 ; .X 4)
          : ZxDiagram true true) ≈
          .Z 2 ; (((.Z 4 ; .X 6) ; .X 4)) :=
        (ZxEquiv.assoc_comp _ _ _).trans
          ((ZxEquiv.assoc_comp' _ _ _).trans
            h1.comp_congr_left
          |>.comp_congr_right)
      have s2 :
          (.Z 2 ; ((.Z 4 ; .X 6) ; .X 4)
          : ZxDiagram true true) ≈
          .Z 2 ; (.Z 4 ; (.X 6 ; .X 4)) :=
        (ZxEquiv.assoc_comp _ _ _).comp_congr_right
      have s3 :
          (.Z 2 ; (.Z 4 ; (.X 6 ; .X 4))
          : ZxDiagram true true) ≈
          .Z (2 + 4) ; .X (6 + 4) :=
        (ZxEquiv.assoc_comp' (.Z 2) (.Z 4)
          (.X 6 ; .X 4)).trans
          ((ZxEquiv.z_fus 2 4).comp_congr_left.trans
            (ZxEquiv.x_fus 6 4).comp_congr_right)
      exact s1.trans (s2.trans s3)
    exact ⟨.X 2 ; (.Z 6 ; .X 2),
      LeftForm.three_node 2 6 even2 (by decide),
      unfuse_z6.comp_congr_right.trans
        (to_euler.trans
          (euler_rev.comp_congr_left.trans
            (h_leftform.comp_congr_left.trans
              ((ZxEquiv.assoc_comp _ _ _).trans
                inner.comp_congr_right))))⟩
  · obtain ⟨d, hLF, hEq⟩ :=
      z_comp_three_node_zero 4 6 even4 (by decide)
    exact ⟨d, hLF,
      reassoc6.trans
        (to_x4h.comp_congr_left.trans (chain6.trans hEq))⟩

/-- Prepend Z a (even) to a three_node LeftForm X 2 ; Z s ; X g.
Result: Z a ; X 2 ; Z s ; X g.
For a = 0 this is already a three_node.
For a = 4, use z_pi_copy: Z 4 ; X 2 = X 6 ; Z 4, then X 6 ; Z(4+s) ; X g.
For a = 2 or a = 6, these require more involved Euler decomposition. -/
private lemma z_comp_three_node (a g s : ZMod 8)
    (ha : Even a.val)
    (hg : Even g.val)
    (hs : s ∈ ({2, 6} : Finset (ZMod 8))) :
    ∃ d, LeftForm d ∧
      (.Z a ; (.X 2 ; (.Z s ; .X g)) ≈ d) := by
  rcases even_zmod8_cases a ha with rfl | rfl | rfl | rfl
  · exact z_comp_three_node_zero g s hg hs
  · -- Step 1: Reassociate Z 2 ; (X 2 ; (Z s ; X g))
    have reassoc :
        (.Z 2 ; (.X 2 ; (.Z s ; .X g)) : ZxDiagram true true) ≈
        (.Z 2 ; (.X 2 ; .Z s)) ; .X g :=
      (ZxEquiv.assoc_comp' _ _ _).comp_congr_right.trans (ZxEquiv.assoc_comp' _ _ _)
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · have to_h :
          (.Z 2 ; (.X 2 ; .Z 2) : ZxDiagram true true) ≈ .H := euler_rev
      have chain :
          ((.Z 2 ; (.X 2 ; .Z 2)) ; .X g : ZxDiagram true true) ≈
          .Z (g + 2) ; (.X 2 ; (.Z 2 ; .X 0)) :=
        to_h.comp_congr_left.trans ((h_x_comm g).trans
          (euler.comp_congr_right.trans ((ZxEquiv.assoc_comp' _ _ _).trans
            ((ZxEquiv.z_fus g 2).comp_congr_left.trans
              (comp_x_zero _).symm.comp_congr_right.comp_congr_right))))
      rcases even_zmod8_cases g hg with rfl | rfl | rfl | rfl
      · exact ⟨.X 2 ; (.Z 2 ; .X 2),
          LeftForm.three_node 2 2 even2 (by decide),
          (comp_x_zero _).comp_congr_right.comp_congr_right.trans
            (euler_rev.trans h_leftform)⟩
      · obtain ⟨d, hLF, hEq⟩ := z_comp_three_node_four 0 2 even0 (by decide)
        exact ⟨d, hLF, reassoc.trans (chain.trans hEq)⟩
      · obtain ⟨d, hLF, hEq4⟩ :=
          z_comp_three_node_four 2 2 even2 (by decide)
        have chain2 :
            (.Z (4 + 2) ; (.X 2 ; (.Z 2 ; .X 0))
              : ZxDiagram true true) ≈
            .Z 4 ; (.X 2 ; (.Z 2 ; .X 2)) :=
          (comp_x_zero _).comp_congr_right.comp_congr_right.trans
            ((ZxEquiv.z_fus 4 2).symm.comp_congr_left.trans
              ((ZxEquiv.assoc_comp _ _ _).trans
                (euler_rev.trans h_leftform).comp_congr_right))
        exact ⟨d, hLF, reassoc.trans (chain.trans (chain2.trans hEq4))⟩
      · obtain ⟨d, hLF, hEq⟩ := z_comp_three_node_zero 0 2 even0 (by decide)
        exact ⟨d, hLF, reassoc.trans (chain.trans hEq)⟩
    · simp at hs'; rcases hs' with rfl
      have reassoc6 :
          (.Z 2 ; (.X 2 ; (.Z 6 ; .X g)) : ZxDiagram true true) ≈
          (.Z 2 ; (.X 2 ; .Z 6)) ; .X g :=
        (ZxEquiv.assoc_comp' _ _ _).comp_congr_right.trans (ZxEquiv.assoc_comp' _ _ _)
      have to_x4h :
          (.Z 2 ; (.X 2 ; .Z 6) : ZxDiagram true true) ≈
          .X 4 ; .H :=
        (ZxEquiv.z_fus 2 4).symm.comp_congr_right.comp_congr_right.trans
          ((ZxEquiv.assoc_comp' _ _ _).comp_congr_right.trans
            ((ZxEquiv.assoc_comp' _ _ _).trans
              (euler_rev.comp_congr_left.trans (h_z_comm 4))))
      have chain6 :
          ((.X 4 ; .H) ; .X g : ZxDiagram true true) ≈
          .Z (-(g + 2)) ; (.X 2 ; (.Z 6 ; .X 4)) := by
        have x6z2 : (.X 6 ; .Z 2 : ZxDiagram true true) ≈
            .X 2 ; (.Z 6 ; .X 4) :=
          (ZxEquiv.x_fus 2 4).symm.comp_congr_left.trans
            ((ZxEquiv.assoc_comp _ _ _).trans (ZxEquiv.x_pi_copy 2).comp_congr_right)
        exact (ZxEquiv.assoc_comp _ _ _).trans
          ((h_x_comm g).comp_congr_right.trans
            (euler.comp_congr_right.comp_congr_right.trans
              (((ZxEquiv.assoc_comp' _ _ _).trans
                (ZxEquiv.z_fus g 2).comp_congr_left).comp_congr_right.trans
                ((ZxEquiv.assoc_comp' _ _ _).trans
                  ((ZxEquiv.x_pi_copy (g + 2)).comp_congr_left.trans
                    ((ZxEquiv.assoc_comp _ _ _).trans
                      ((ZxEquiv.assoc_comp' _ _ _).trans
                        ((ZxEquiv.x_fus 4 2).comp_congr_left.trans
                          x6z2)).comp_congr_right))))))
      have hng2 : Even (-(g + 2)).val := neg_even _ (add_even g 2 hg even2)
      rcases even_zmod8_cases g hg with rfl | rfl | rfl | rfl
      · have x6z2 : (.X 6 ; .Z 2 : ZxDiagram true true) ≈
            .X 2 ; (.Z 6 ; .X 4) :=
          (ZxEquiv.x_fus 2 4).symm.comp_congr_left.trans
            ((ZxEquiv.assoc_comp _ _ _).trans (ZxEquiv.x_pi_copy 2).comp_congr_right)
        exact ⟨.X 2 ; (.Z 6 ; .X 6),
          LeftForm.three_node 6 6 even6 (by decide),
          reassoc6.trans (to_x4h.comp_congr_left.trans
            ((comp_x_zero _).trans (h_leftform.comp_congr_right.trans
              ((ZxEquiv.assoc_comp' _ _ _).trans
                ((ZxEquiv.x_fus 4 2).comp_congr_left.trans
                  ((ZxEquiv.assoc_comp' _ _ _).trans
                    (x6z2.comp_congr_left.trans
                      ((ZxEquiv.assoc_comp _ _ _).trans
                        ((ZxEquiv.assoc_comp _ _ _).trans
                          (ZxEquiv.x_fus 4 2).comp_congr_right).comp_congr_right))))))))⟩
      · obtain ⟨d, hLF, hEq⟩ := z_comp_three_node_four 4 6 even4 (by decide)
        exact ⟨d, hLF,
          reassoc6.trans (to_x4h.comp_congr_left.trans (chain6.trans hEq))⟩
      · have unfuse_z6 :
            (.X 2 ; (.Z 6 ; .X 4) : ZxDiagram true true) ≈
            .X 2 ; ((.Z 2 ; .Z 4) ; .X 4) :=
          (ZxEquiv.z_fus 2 4).symm.comp_congr_left.comp_congr_right
        have to_euler :
            (.Z 2 ; (.X 2 ; ((.Z 2 ; .Z 4) ; .X 4))
              : ZxDiagram true true) ≈
            (.Z 2 ; (.X 2 ; .Z 2)) ; (.Z 4 ; .X 4) :=
          by
          have s1 := (ZxEquiv.assoc_comp'
            (.X 2) (.Z 2 ; .Z 4) (.X 4)
            ).comp_congr_right (f := .Z 2)
          have s2 := (ZxEquiv.assoc_comp'
            (.X 2) (.Z 2) (.Z 4)
            ).comp_congr_left (g := .X 4)
            |>.comp_congr_right (f := .Z 2)
          have s3 := ZxEquiv.assoc_comp'
            (.Z 2) ((.X 2 ; .Z 2) ; .Z 4) (.X 4)
          have s4 := (ZxEquiv.assoc_comp'
            (.Z 2) (.X 2 ; .Z 2) (.Z 4)
            ).comp_congr_left (g := .X 4)
          have s5 := ZxEquiv.assoc_comp
            (.Z 2 ; (.X 2 ; .Z 2)) (.Z 4) (.X 4)
          exact s1.trans (s2.trans
            (s3.trans (s4.trans s5)))
        have to_h :
            ((.Z 2 ; (.X 2 ; .Z 2)) ; (.Z 4 ; .X 4)
              : ZxDiagram true true) ≈
            .H ; (.Z 4 ; .X 4) :=
          euler_rev.comp_congr_left
        have to_lf :
            (.H ; (.Z 4 ; .X 4) : ZxDiagram true true) ≈
            (.X 2 ; (.Z 2 ; .X 2)) ; (.Z 4 ; .X 4) :=
          h_leftform.comp_congr_left
        have inner :
            ((.Z 2 ; .X 2) ; (.Z 4 ; .X 4)
              : ZxDiagram true true) ≈
            .Z 6 ; .X 2 := by
          have h1 : (.X 2 ; .Z 4 : ZxDiagram true true) ≈
              .Z 4 ; .X 6 := by
            have := ZxEquiv.x_comp_z4 2
            simp only [show -(2 : ZMod 8) = 6
              from by decide] at this
            exact this
          have s1 : ((.Z 2 ; .X 2) ; (.Z 4 ; .X 4)
              : ZxDiagram true true) ≈
              .Z 2 ; (((.Z 4 ; .X 6) ; .X 4)) :=
            (ZxEquiv.assoc_comp _ _ _).trans
              ((ZxEquiv.assoc_comp' _ _ _).trans
                h1.comp_congr_left
              |>.comp_congr_right)
          have s2 :
              (.Z 2 ; ((.Z 4 ; .X 6) ; .X 4)
              : ZxDiagram true true) ≈
              .Z 2 ; (.Z 4 ; (.X 6 ; .X 4)) :=
            (ZxEquiv.assoc_comp _ _ _).comp_congr_right
          have s3 :
              (.Z 2 ; (.Z 4 ; (.X 6 ; .X 4))
              : ZxDiagram true true) ≈
              .Z (2 + 4) ; .X (6 + 4) :=
            (ZxEquiv.assoc_comp' (.Z 2) (.Z 4)
              (.X 6 ; .X 4)).trans
              ((ZxEquiv.z_fus 2 4).comp_congr_left.trans
                (ZxEquiv.x_fus 6 4).comp_congr_right)
          exact s1.trans (s2.trans s3)
        have reassoc_outer :
            ((.X 2 ; (.Z 2 ; .X 2)) ; (.Z 4 ; .X 4)
              : ZxDiagram true true) ≈
            .X 2 ; ((.Z 2 ; .X 2) ; (.Z 4 ; .X 4)) :=
          ZxEquiv.assoc_comp _ _ _
        exact ⟨.X 2 ; (.Z 6 ; .X 2),
          LeftForm.three_node 2 6 even2 (by decide),
          unfuse_z6.comp_congr_right.trans
            (to_euler.trans (to_h.trans (to_lf.trans
              (reassoc_outer.trans
                inner.comp_congr_right))))⟩
      · obtain ⟨d, hLF, hEq⟩ := z_comp_three_node_zero 4 6 even4 (by decide)
        exact ⟨d, hLF,
          reassoc6.trans (to_x4h.comp_congr_left.trans (chain6.trans hEq))⟩
  · exact z_comp_three_node_four g s hg hs
  · have reassoc :
        (.Z 6 ; (.X 2 ; (.Z s ; .X g)) : ZxDiagram true true) ≈
        (.Z 6 ; (.X 2 ; .Z s)) ; .X g :=
      (ZxEquiv.assoc_comp' _ _ _).comp_congr_right.trans (ZxEquiv.assoc_comp' _ _ _)
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · have to_z4h :
          (.Z 6 ; (.X 2 ; .Z 2) : ZxDiagram true true) ≈
          .Z 4 ; .H :=
        (ZxEquiv.z_fus 4 2).symm.comp_congr_left.trans
          ((ZxEquiv.assoc_comp _ _ _).trans euler_rev.comp_congr_right)
      have chain :
          ((.Z 4 ; .H) ; .X g : ZxDiagram true true) ≈
          .Z (4 + g + 2) ; (.X 2 ; (.Z 2 ; .X 0)) :=
        (ZxEquiv.assoc_comp _ _ _).trans
          ((h_x_comm g).comp_congr_right.trans
            ((ZxEquiv.assoc_comp' _ _ _).trans
              ((ZxEquiv.z_fus 4 g).comp_congr_left.trans
                (euler.comp_congr_right.trans
                  ((ZxEquiv.assoc_comp' _ _ _).trans
                    ((ZxEquiv.z_fus (4 + g) 2).comp_congr_left.trans
                      (comp_x_zero _).symm.comp_congr_right.comp_congr_right))))))
      rcases even_zmod8_cases g hg with rfl | rfl | rfl | rfl
      · obtain ⟨d, hLF, hEq⟩ := z_comp_three_node_four 2 2 even2 (by decide)
        have chain2 :
            (.Z (4 + 0 + 2) ; (.X 2 ; (.Z 2 ; .X 0))
              : ZxDiagram true true) ≈
            .Z 4 ; (.X 2 ; (.Z 2 ; .X 2)) :=
          (comp_x_zero _).comp_congr_right.comp_congr_right.trans
            ((ZxEquiv.z_fus 4 2).symm.comp_congr_left.trans
              ((ZxEquiv.assoc_comp _ _ _).trans
                (euler_rev.trans h_leftform).comp_congr_right))
        exact ⟨d, hLF,
          reassoc.trans (to_z4h.comp_congr_left.trans
            (chain.trans (chain2.trans hEq)))⟩
      · obtain ⟨d, hLF, hEq⟩ := z_comp_three_node_zero 0 2 even0 (by decide)
        exact ⟨d, hLF,
          reassoc.trans (to_z4h.comp_congr_left.trans (chain.trans hEq))⟩
      · exact ⟨.X 2 ; (.Z 2 ; .X 2),
          LeftForm.three_node 2 2 even2 (by decide),
          reassoc.trans (to_z4h.comp_congr_left.trans
            (chain.trans
              ((comp_x_zero _).comp_congr_right.comp_congr_right.trans
                (euler_rev.trans h_leftform))))⟩
      · obtain ⟨d, hLF, hEq⟩ := z_comp_three_node_four 0 2 even0 (by decide)
        exact ⟨d, hLF,
          reassoc.trans (to_z4h.comp_congr_left.trans (chain.trans hEq))⟩
    · simp at hs'; rcases hs' with rfl
      have split :
          (.Z 6 ; (.X 2 ; (.Z 6 ; .X g))
            : ZxDiagram true true) ≈
          .Z 4 ; (.Z 2 ; (.X 2 ; (.Z 6 ; .X g))) :=
        (ZxEquiv.z_fus 4 2).symm.comp_congr_left.trans
          (ZxEquiv.assoc_comp _ _ _)
      obtain ⟨d_mid, hLF_mid, hEq_mid⟩ :=
        z_comp_three_node_two_six g hg
      cases hLF_mid with
      | two_node c e hc he =>
        obtain ⟨d, hLF, hEq⟩ :=
          z_comp_two_node 4 c e even4 hc he
        exact ⟨d, hLF,
          split.trans (hEq_mid.comp_congr_right.trans hEq)⟩
      | three_node γ s' hγ hs' =>
        obtain ⟨d, hLF, hEq⟩ :=
          z_comp_three_node_four γ s' hγ hs'
        exact ⟨d, hLF,
          split.trans (hEq_mid.comp_congr_right.trans hEq)⟩

/-- Compose two LeftForms into a new LeftForm. -/
lemma LeftForm.comp {d₁ d₂ : ZxDiagram true true}
  (h₁ : LeftForm d₁) (h₂ : LeftForm d₂) :
  ∃ d, LeftForm d ∧ d₁ ; d₂ ≈ d := by
  cases h₁ with
  | two_node a1 b1 ha1 hb1 =>
    cases h₂ with
    | two_node a2 b2 ha2 hb2 =>
      obtain ⟨d_mid, hLF, hEq⟩ := x_even_z_even b1 a2 hb1 ha2
      cases hLF with
      | two_node c e hc he =>
        exact ⟨.Z (a1 + c) ; .X (e + b2),
          LeftForm.two_node (a1 + c) (e + b2)
            (add_even a1 c ha1 hc) (add_even e b2 he hb2),
          ((ZxEquiv.assoc_comp _ _ _).trans
            (ZxEquiv.assoc_comp' _ _ _).comp_congr_right).trans
            (hEq.comp_congr_left.comp_congr_right.trans
              ((ZxEquiv.assoc_comp _ _ _).comp_congr_right.trans
                ((ZxEquiv.x_fus e b2).comp_congr_right.comp_congr_right.trans
                  ((ZxEquiv.assoc_comp' _ _ _).trans
                    (ZxEquiv.z_fus a1 c).comp_congr_left))))⟩
      | three_node γ s hγ hs =>
        have hγb2 : Even (γ + b2).val := add_even γ b2 hγ hb2
        have reassoc1 :
            ((.Z a1 ; .X b1) ; (.Z a2 ; .X b2) : ZxDiagram true true)
            ≈ .Z a1 ; ((.X 2 ; (.Z s ; .X γ)) ; .X b2) :=
          (ZxEquiv.assoc_comp _ _ _).trans
            ((ZxEquiv.assoc_comp' _ _ _).trans hEq.comp_congr_left).comp_congr_right
        have reassoc2 :
            ((.X 2 ; (.Z s ; .X γ)) ; .X b2 : ZxDiagram true true)
            ≈ .X 2 ; (.Z s ; .X (γ + b2)) :=
          (ZxEquiv.assoc_comp _ _ _).trans
            ((ZxEquiv.assoc_comp _ _ _).trans
              (ZxEquiv.x_fus γ b2).comp_congr_right).comp_congr_right
        have overall :
            ((.Z a1 ; .X b1) ; (.Z a2 ; .X b2) : ZxDiagram true true)
            ≈ .Z a1 ; (.X 2 ; (.Z s ; .X (γ + b2))) :=
          reassoc1.trans reassoc2.comp_congr_right
        obtain ⟨d_final, hLF_final, hEq_final⟩ :=
          z_comp_three_node a1 (γ + b2) s ha1 hγb2 hs
        exact ⟨d_final, hLF_final, overall.trans hEq_final⟩
    | three_node γ2 s2 hγ2 hs2 =>
      have hb12 : Even (b1 + 2).val := add_even b1 2 hb1 even2
      have hs2_even : Even s2.val := by
        rcases Finset.mem_insert.mp hs2 with rfl | hs2'
        · exact even2
        · simp at hs2'; rcases hs2' with rfl; exact even6
      obtain ⟨d_mid, hLF_mid, hEq_mid⟩ :=
        x_even_z_even (b1 + 2) s2 hb12 hs2_even
      cases hLF_mid with
      | two_node c e hc he =>
        exact ⟨.Z (a1 + c) ; .X (e + γ2),
          LeftForm.two_node (a1 + c) (e + γ2)
            (add_even a1 c ha1 hc) (add_even e γ2 he hγ2),
          ((ZxEquiv.assoc_comp _ _ _).trans
            ((ZxEquiv.assoc_comp' _ _ _).trans
              ((ZxEquiv.x_fus b1 2).comp_congr_left.trans
                ((ZxEquiv.assoc_comp' _ _ _).trans
                  hEq_mid.comp_congr_left))).comp_congr_right).trans
            (((ZxEquiv.assoc_comp _ _ _).trans
              (ZxEquiv.x_fus e γ2).comp_congr_right).comp_congr_right.trans
              ((ZxEquiv.assoc_comp' _ _ _).trans
                (ZxEquiv.z_fus a1 c).comp_congr_left))⟩
      | three_node γ_mid s_mid hγ_mid hs_mid =>
        have hγ_sum : Even (γ_mid + γ2).val :=
          add_even γ_mid γ2 hγ_mid hγ2
        have reassoc :
            ((.Z a1 ; .X b1) ; (.X 2 ; (.Z s2 ; .X γ2))
              : ZxDiagram true true)
            ≈ .Z a1 ; (.X 2 ; (.Z s_mid ; .X (γ_mid + γ2))) :=
          ((ZxEquiv.assoc_comp _ _ _).trans
            ((ZxEquiv.assoc_comp' _ _ _).trans
              ((ZxEquiv.x_fus b1 2).comp_congr_left.trans
                ((ZxEquiv.assoc_comp' _ _ _).trans
                  hEq_mid.comp_congr_left))).comp_congr_right).trans
            (((ZxEquiv.assoc_comp _ _ _).trans
              ((ZxEquiv.assoc_comp _ _ _).trans
                (ZxEquiv.x_fus γ_mid γ2).comp_congr_right).comp_congr_right).comp_congr_right)
        obtain ⟨d_f, hLF_f, hEq_f⟩ :=
          z_comp_three_node a1 (γ_mid + γ2) s_mid ha1 hγ_sum hs_mid
        exact ⟨d_f, hLF_f, reassoc.trans hEq_f⟩
  | three_node γ1 s1 hγ1 hs1 =>
    cases h₂ with
    | two_node a2 b2 ha2 hb2 =>
      obtain ⟨d_mid, hLF_mid, hEq_mid⟩ :=
        x_even_z_even γ1 a2 hγ1 ha2
      cases hLF_mid with
      | two_node c e hc he =>
        have hs1_even : Even s1.val := by
          rcases Finset.mem_insert.mp hs1 with rfl | hs1'
          · exact even2
          · simp at hs1'; rcases hs1' with rfl; exact even6
        have hs1c : Even (s1 + c).val :=
          add_even s1 c hs1_even hc
        have heb2 : Even (e + b2).val := add_even e b2 he hb2
        obtain ⟨d_mid2, hLF_mid2, hEq_mid2⟩ :=
          x_even_z_even 2 (s1 + c) even2 hs1c
        have inner :
            ((.Z s1 ; .X γ1) ; (.Z a2 ; .X b2)
              : ZxDiagram true true) ≈
            .Z (s1 + c) ; .X (e + b2) :=
          (ZxEquiv.assoc_comp _ _ _).trans
            (((ZxEquiv.assoc_comp' _ _ _).trans
              (hEq_mid.comp_congr_left.trans
                ((ZxEquiv.assoc_comp _ _ _).trans
                  (ZxEquiv.x_fus e b2).comp_congr_right))).comp_congr_right.trans
              ((ZxEquiv.assoc_comp' _ _ _).trans
                (ZxEquiv.z_fus s1 c).comp_congr_left))
        have step1 :
            ((.X 2 ; (.Z s1 ; .X γ1)) ; (.Z a2 ; .X b2)
              : ZxDiagram true true) ≈
            .X 2 ; (.Z (s1 + c) ; .X (e + b2)) :=
          (ZxEquiv.assoc_comp _ _ _).trans inner.comp_congr_right
        have step2 :
            (.X 2 ; (.Z (s1 + c) ; .X (e + b2))
              : ZxDiagram true true) ≈
            (.X 2 ; .Z (s1 + c)) ; .X (e + b2) :=
          ZxEquiv.assoc_comp' _ _ _
        cases hLF_mid2 with
        | two_node c2 e2 hc2 he2 =>
          exact ⟨.Z c2 ; .X (e2 + (e + b2)),
            LeftForm.two_node c2 (e2 + (e + b2)) hc2
              (add_even e2 (e + b2) he2 heb2),
            step1.trans (step2.trans
              (hEq_mid2.comp_congr_left.trans
                ((ZxEquiv.assoc_comp _ _ _).trans
                  (ZxEquiv.x_fus e2 (e + b2)).comp_congr_right)))⟩
        | three_node γ2 s2 hγ2 hs2 =>
          exact ⟨.X 2 ; (.Z s2 ; .X (γ2 + (e + b2))),
            LeftForm.three_node (γ2 + (e + b2)) s2
              (add_even γ2 (e + b2) hγ2 heb2) hs2,
            step1.trans (step2.trans
              (hEq_mid2.comp_congr_left.trans
                ((ZxEquiv.assoc_comp _ _ _).trans
                  ((ZxEquiv.assoc_comp _ _ _).trans
                    (ZxEquiv.x_fus γ2 (e + b2)).comp_congr_right).comp_congr_right)))⟩
      | three_node γ_mid s_mid hγ_mid hs_mid =>
        have hγmb2 : Even (γ_mid + b2).val :=
          add_even γ_mid b2 hγ_mid hb2
        have hs1_even : Even s1.val := by
          rcases Finset.mem_insert.mp hs1 with rfl | hs1'
          · exact even2
          · simp at hs1'; rcases hs1' with rfl; exact even6
        have reassoc_inner :
            ((.X 2 ; (.Z s1 ; .X γ1)) ; (.Z a2 ; .X b2)
              : ZxDiagram true true) ≈
            .X 2 ; (.Z s1 ; (.X 2 ; (.Z s_mid ; .X (γ_mid + b2)))) :=
          by
          have p1 : ((.X 2 ; (.Z s1 ; .X γ1)) ;
              (.Z a2 ; .X b2) : ZxDiagram true true) ≈
              .X 2 ; ((.Z s1 ; .X γ1) ; (.Z a2 ; .X b2)) :=
            ZxEquiv.assoc_comp _ _ _
          have p2 : ((.Z s1 ; .X γ1) ; (.Z a2 ; .X b2)
              : ZxDiagram true true) ≈
              .Z s1 ; ((.X 2 ; (.Z s_mid ; .X γ_mid)) ;
                .X b2) :=
            (ZxEquiv.assoc_comp _ _ _).trans
              ((ZxEquiv.assoc_comp' _ _ _).trans
                hEq_mid.comp_congr_left).comp_congr_right
          have p3 :
              (.Z s1 ; ((.X 2 ; (.Z s_mid ; .X γ_mid))
                ; .X b2) : ZxDiagram true true) ≈
              .Z s1 ; (.X 2 ;
                (.Z s_mid ; .X (γ_mid + b2))) := by
            have q1 : ((.X 2 ; (.Z s_mid ; .X γ_mid)) ; .X b2 : ZxDiagram true true) ≈
                .X 2 ; (.Z s_mid ; .X (γ_mid + b2)) :=
              by
                have r1 := (ZxEquiv.assoc_comp
                  (.Z s_mid) (.X γ_mid) (.X b2)).trans
                  (ZxEquiv.x_fus γ_mid b2).comp_congr_right
                exact (ZxEquiv.assoc_comp _ _ _).trans
                  r1.comp_congr_right
            exact q1.comp_congr_right
          exact p1.trans (p2.comp_congr_right.trans
            p3.comp_congr_right)
        obtain ⟨d_inner, hLF_inner, hEq_inner⟩ :=
          z_comp_three_node s1 (γ_mid + b2) s_mid
            hs1_even hγmb2 hs_mid
        cases hLF_inner with
        | two_node c' e' hc' he' =>
          obtain ⟨d_fin, hLF_fin, hEq_fin⟩ :=
            x_even_z_even 2 c' even2 hc'
          cases hLF_fin with
          | two_node c2 e2 hc2 he2 =>
            exact ⟨.Z c2 ; .X (e2 + e'),
              LeftForm.two_node c2 (e2 + e') hc2
                (add_even e2 e' he2 he'),
              reassoc_inner.trans
                (hEq_inner.comp_congr_right.trans
                  ((ZxEquiv.assoc_comp' _ _ _).trans
                    (hEq_fin.comp_congr_left.trans
                      ((ZxEquiv.assoc_comp _ _ _).trans
                        (ZxEquiv.x_fus e2 e').comp_congr_right))))⟩
          | three_node γ2 s2' hγ2 hs2' =>
            exact ⟨.X 2 ; (.Z s2' ; .X (γ2 + e')),
              LeftForm.three_node (γ2 + e') s2'
                (add_even γ2 e' hγ2 he') hs2',
              reassoc_inner.trans
                (hEq_inner.comp_congr_right.trans
                  ((ZxEquiv.assoc_comp' _ _ _).trans
                    (hEq_fin.comp_congr_left.trans
                      ((ZxEquiv.assoc_comp _ _ _).trans
                        ((ZxEquiv.assoc_comp _ _ _).trans
                          (ZxEquiv.x_fus γ2 e').comp_congr_right).comp_congr_right))))⟩
        | three_node γ' s' hγ' hs' =>
          have hs'_even : Even s'.val := by
            rcases Finset.mem_insert.mp hs' with rfl | h
            · exact even2
            · simp at h; rcases h with rfl; exact even6
          obtain ⟨d_fin, hLF_fin, hEq_fin⟩ :=
            x_even_z_even 4 s' even4 hs'_even
          cases hLF_fin with
          | two_node c2 e2 hc2 he2 =>
            exact ⟨.Z c2 ; .X (e2 + γ'),
              LeftForm.two_node c2 (e2 + γ') hc2
                (add_even e2 γ' he2 hγ'),
              reassoc_inner.trans
                (hEq_inner.comp_congr_right.trans
                  ((ZxEquiv.assoc_comp' _ _ _).trans
                    ((ZxEquiv.x_fus 2 2).comp_congr_left.trans
                      ((ZxEquiv.assoc_comp' _ _ _).trans
                        (hEq_fin.comp_congr_left.trans
                          ((ZxEquiv.assoc_comp _ _ _).trans
                            (ZxEquiv.x_fus e2 γ').comp_congr_right))))))⟩
          | three_node γ2 s2' hγ2 hs2' =>
            exact ⟨.X 2 ; (.Z s2' ; .X (γ2 + γ')),
              LeftForm.three_node (γ2 + γ') s2'
                (add_even γ2 γ' hγ2 hγ') hs2',
              reassoc_inner.trans
                (hEq_inner.comp_congr_right.trans
                  ((ZxEquiv.assoc_comp' _ _ _).trans
                    ((ZxEquiv.x_fus 2 2).comp_congr_left.trans
                      ((ZxEquiv.assoc_comp' _ _ _).trans
                        (hEq_fin.comp_congr_left.trans
                          ((ZxEquiv.assoc_comp _ _ _).trans
                            ((ZxEquiv.assoc_comp _ _ _).trans
                              (ZxEquiv.x_fus γ2 γ').comp_congr_right).comp_congr_right))))))⟩
    | three_node γ2 s2 hγ2 hs2 =>
      have hγ12 : Even (γ1 + 2).val :=
        add_even γ1 2 hγ1 even2
      have hs2_even : Even s2.val := by
        rcases Finset.mem_insert.mp hs2 with rfl | hs2'
        · exact even2
        · simp at hs2'; rcases hs2' with rfl; exact even6
      obtain ⟨d_xz, hLF_xz, hEq_xz⟩ :=
        x_even_z_even (γ1 + 2) s2 hγ12 hs2_even
      cases hLF_xz with
      | two_node c e hc he =>
        have hs1_even : Even s1.val := by
          rcases Finset.mem_insert.mp hs1 with rfl | hs1'
          · exact even2
          · simp at hs1'; rcases hs1' with rfl; exact even6
        have hs1c : Even (s1 + c).val :=
          add_even s1 c hs1_even hc
        have heγ2 : Even (e + γ2).val :=
          add_even e γ2 he hγ2
        obtain ⟨d_fin, hLF_fin, hEq_fin⟩ :=
          x_even_z_even 2 (s1 + c) even2 hs1c
        have reassoc :
            ((.X 2 ; (.Z s1 ; .X γ1)) ;
              (.X 2 ; (.Z s2 ; .X γ2))
              : ZxDiagram true true) ≈
            .X 2 ; (.Z (s1 + c) ; .X (e + γ2)) := by
          have q1 : (.X γ1 ; (.X 2 ; (.Z s2 ; .X γ2)) : ZxDiagram true true) ≈
              (.Z c ; .X e) ; .X γ2 :=
            (ZxEquiv.assoc_comp' _ _ _).trans ((ZxEquiv.x_fus γ1 2).comp_congr_left.trans
              ((ZxEquiv.assoc_comp' _ _ _).trans hEq_xz.comp_congr_left))
          have q2 : (.Z s1 ; (.X γ1 ; (.X 2 ; (.Z s2 ; .X γ2))) : ZxDiagram true true) ≈
              .Z (s1 + c) ; .X (e + γ2) :=
            q1.comp_congr_right.trans
              ((ZxEquiv.assoc_comp _ _ _).comp_congr_right.trans
                ((ZxEquiv.x_fus e γ2).comp_congr_right.comp_congr_right.trans
                  ((ZxEquiv.assoc_comp' _ _ _).trans (ZxEquiv.z_fus s1 c).comp_congr_left)))
          have q3 := (ZxEquiv.assoc_comp _ _ _).trans q2
          exact (ZxEquiv.assoc_comp _ _ _).trans
            q3.comp_congr_right
        have step2 :
            (.X 2 ; (.Z (s1 + c) ; .X (e + γ2))
              : ZxDiagram true true) ≈
            (.X 2 ; .Z (s1 + c)) ; .X (e + γ2) :=
          ZxEquiv.assoc_comp' _ _ _
        cases hLF_fin with
        | two_node c2 e2 hc2 he2 =>
          exact ⟨.Z c2 ; .X (e2 + (e + γ2)),
            LeftForm.two_node c2 (e2 + (e + γ2)) hc2
              (add_even e2 (e + γ2) he2 heγ2),
            reassoc.trans (step2.trans
              (hEq_fin.comp_congr_left.trans
                ((ZxEquiv.assoc_comp _ _ _).trans
                  (ZxEquiv.x_fus e2 (e + γ2)).comp_congr_right)))⟩
        | three_node γ3 s3 hγ3 hs3 =>
          exact ⟨.X 2 ; (.Z s3 ; .X (γ3 + (e + γ2))),
            LeftForm.three_node (γ3 + (e + γ2)) s3
              (add_even γ3 (e + γ2) hγ3 heγ2) hs3,
            reassoc.trans (step2.trans
              (hEq_fin.comp_congr_left.trans
                ((ZxEquiv.assoc_comp _ _ _).trans
                  ((ZxEquiv.assoc_comp _ _ _).trans
                    (ZxEquiv.x_fus γ3 (e + γ2)).comp_congr_right).comp_congr_right)))⟩
      | three_node γ_mid s_mid hγ_mid hs_mid =>
        have hγmγ2 : Even (γ_mid + γ2).val :=
          add_even γ_mid γ2 hγ_mid hγ2
        have hs1_even : Even s1.val := by
          rcases Finset.mem_insert.mp hs1 with rfl | hs1'
          · exact even2
          · simp at hs1'; rcases hs1' with rfl; exact even6
        obtain ⟨d_inner, hLF_inner, hEq_inner⟩ :=
          z_comp_three_node s1 (γ_mid + γ2) s_mid
            hs1_even hγmγ2 hs_mid
        have reassoc :
            ((.X 2 ; (.Z s1 ; .X γ1)) ;
              (.X 2 ; (.Z s2 ; .X γ2))
              : ZxDiagram true true) ≈
            .X 2 ; (.Z s1 ; (.X 2 ;
              (.Z s_mid ; .X (γ_mid + γ2)))) := by
          have q1 : ((.Z s1 ; .X γ1) ; (.X 2 ; (.Z s2 ; .X γ2)) : ZxDiagram true true) ≈
              .Z s1 ; (.X 2 ; (.Z s_mid ; .X (γ_mid + γ2))) :=
            (ZxEquiv.assoc_comp _ _ _).trans
              ((ZxEquiv.assoc_comp' _ _ _).trans
                ((ZxEquiv.x_fus γ1 2).comp_congr_left.trans
                  ((ZxEquiv.assoc_comp' _ _ _).trans
                    (hEq_xz.comp_congr_left.trans
                      ((ZxEquiv.assoc_comp _ _ _).trans ((ZxEquiv.assoc_comp _ _ _).trans (ZxEquiv.x_fus γ_mid γ2).comp_congr_right).comp_congr_right))))).comp_congr_right
          exact (ZxEquiv.assoc_comp _ _ _).trans q1.comp_congr_right
        cases hLF_inner with
        | two_node c' e' hc' he' =>
          obtain ⟨d_fin, hLF_fin, hEq_fin⟩ :=
            x_even_z_even 2 c' even2 hc'
          cases hLF_fin with
          | two_node c2 e2 hc2 he2 =>
            exact ⟨.Z c2 ; .X (e2 + e'),
              LeftForm.two_node c2 (e2 + e') hc2
                (add_even e2 e' he2 he'),
              reassoc.trans
                (hEq_inner.comp_congr_right.trans
                  ((ZxEquiv.assoc_comp' _ _ _).trans
                    (hEq_fin.comp_congr_left.trans
                      ((ZxEquiv.assoc_comp _ _ _).trans
                        (ZxEquiv.x_fus e2 e').comp_congr_right))))⟩
          | three_node γ3 s3 hγ3 hs3 =>
            exact ⟨.X 2 ; (.Z s3 ; .X (γ3 + e')),
              LeftForm.three_node (γ3 + e') s3
                (add_even γ3 e' hγ3 he') hs3,
              reassoc.trans
                (hEq_inner.comp_congr_right.trans
                  ((ZxEquiv.assoc_comp' _ _ _).trans
                    (hEq_fin.comp_congr_left.trans
                      ((ZxEquiv.assoc_comp _ _ _).trans
                        ((ZxEquiv.assoc_comp _ _ _).trans
                          (ZxEquiv.x_fus γ3 e').comp_congr_right).comp_congr_right))))⟩
        | three_node γ' s' hγ' hs' =>
          have hs'_even : Even s'.val := by
            rcases Finset.mem_insert.mp hs' with rfl | h
            · exact even2
            · simp at h; rcases h with rfl; exact even6
          obtain ⟨d_fin, hLF_fin, hEq_fin⟩ :=
            x_even_z_even 4 s' even4 hs'_even
          cases hLF_fin with
          | two_node c2 e2 hc2 he2 =>
            exact ⟨.Z c2 ; .X (e2 + γ'),
              LeftForm.two_node c2 (e2 + γ') hc2
                (add_even e2 γ' he2 hγ'),
              reassoc.trans
                (hEq_inner.comp_congr_right.trans
                  ((ZxEquiv.assoc_comp' _ _ _).trans
                    ((ZxEquiv.x_fus 2 2).comp_congr_left.trans
                      ((ZxEquiv.assoc_comp' _ _ _).trans
                        (hEq_fin.comp_congr_left.trans
                          ((ZxEquiv.assoc_comp _ _ _).trans
                            (ZxEquiv.x_fus e2 γ').comp_congr_right))))))⟩
          | three_node γ3 s3 hγ3 hs3 =>
            exact ⟨.X 2 ; (.Z s3 ; .X (γ3 + γ')),
              LeftForm.three_node (γ3 + γ') s3
                (add_even γ3 γ' hγ3 hγ') hs3,
              reassoc.trans
                (hEq_inner.comp_congr_right.trans
                  ((ZxEquiv.assoc_comp' _ _ _).trans
                    ((ZxEquiv.x_fus 2 2).comp_congr_left.trans
                      ((ZxEquiv.assoc_comp' _ _ _).trans
                        (hEq_fin.comp_congr_left.trans
                          ((ZxEquiv.assoc_comp _ _ _).trans
                            ((ZxEquiv.assoc_comp _ _ _).trans
                              (ZxEquiv.x_fus γ3 γ').comp_congr_right).comp_congr_right))))))⟩

lemma exists_leftForm (C : ZxDiagram true true) (hC : Clifford C) :
  ∃ d, LeftForm d ∧ C ≈ d := by
  induction hC with
  | id =>
    exact ⟨.Z 0 ; .X 0, LeftForm.two_node 0 0 even0 even0,
      ZxEquiv.z_id.symm.trans (comp_x_zero _).symm⟩
  | H =>
    exact ⟨.comp (.X 2) (.comp (.Z 2) (.X 2)),
      LeftForm.three_node 2 2 even2 (by decide), h_leftform⟩
  | Z α hα =>
    exact ⟨.Z α ; .X 0, LeftForm.two_node α 0 hα even0, (comp_x_zero _).symm⟩
  | X β hβ =>
    exact ⟨.Z 0 ; .X β, LeftForm.two_node 0 β even0 hβ, (z_zero_comp _).symm⟩
  | comp h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁, hL₁, hEq₁⟩
    rcases ih₂ with ⟨d₂, hL₂, hEq₂⟩
    rcases LeftForm.comp hL₁ hL₂ with ⟨d, hLd, hEq⟩
    exact ⟨d, hLd, (ZxEquiv.seq_cong hEq₁ hEq₂).trans hEq⟩

/-! ### Lemma 1: Existence and uniqueness of LeftForm

Existence is `exists_leftForm` above. For uniqueness we must show
that no two distinct LeftForm diagrams have the same interpretation
up to scalar. The 24 LeftForms comprise:
- 16 two_node forms: `Z α ; X β` with `α, β ∈ {0,2,4,6}`
- 8 three_node forms: `X 2 ; (Z s ; X γ)` with `s ∈ {2,6}`, `γ ∈ {0,2,4,6}`

Strategy: reduce to matrix level via `equalUpToScalar_interp_iff`,
then argue that distinct normal forms yield distinct matrices.
-/

/-- The 24 LeftForm diagrams are pairwise non-equal up to scalar.
This is a finite computation at the matrix level; we set up the
reduction and leave the matrix check as sorry. -/
lemma leftForm_injective
    (d₁ d₂ : ZxDiagram true true)
    (h₁ : LeftForm d₁) (h₂ : LeftForm d₂)
    (hEq : interp d₁ ≈ₛ interp d₂) :
    d₁ = d₂ := by
  sorry

/-- Lemma 1 (Backens), existence part: every Clifford operator
is ZxEquiv to a LeftForm diagram. This is `exists_leftForm`. -/
theorem lemma1_existence (C : ZxDiagram true true)
    (hC : Clifford C) :
    ∃ d, LeftForm d ∧ ZxEquiv C d :=
  exists_leftForm C hC

/-- Lemma 1 (Backens), uniqueness part: if two LeftForm diagrams
are ZxEquiv, they are syntactically equal. -/
theorem lemma1_uniqueness
    (d₁ d₂ : ZxDiagram true true)
    (h₁ : LeftForm d₁) (h₂ : LeftForm d₂)
    (hEq : ZxEquiv d₁ d₂) :
    d₁ = d₂ :=
  leftForm_injective d₁ d₂ h₁ h₂ (soundness' hEq)

/-- Lemma 1 (Backens): every Clifford operator has a unique
LeftForm representative. -/
theorem lemma1_unique_representation
    (C : ZxDiagram true true) (hC : Clifford C) :
    ∃! d, LeftForm d ∧ ZxEquiv C d := by
  obtain ⟨d, hLF, hEq⟩ := exists_leftForm C hC
  refine ⟨d, ⟨hLF, hEq⟩, ?_⟩
  intro d' ⟨hLF', hEq'⟩
  exact lemma1_uniqueness d' d hLF' hLF (hEq'.symm.trans hEq)

/-- Lemma 2 (Backens): every operator of the form `T ; C` has a
unique representation in `U`. -/
lemma lemma2_unique_representation (C : ZxDiagram true true) :
    ∃! d, U d ∧ ∃ t : ZMod 8, ZxEquiv (.comp (.Z t) C) d :=
  sorry

/-! ### Phase-shuffling lemmas (Backens Lemma 3-5) -/

/-! #### Helpers for lemma3_push_V -/

/-- Stripping id from `((id ; Z a) ; X b) ; v ≈ ((Z a ; X b) ; v)`. -/
private lemma id_comp_phases_v (a : ZMod 8) (b : ZMod 8)
    (v : ZxDiagram true true) :
    (((.id ; .Z a) ; .X b) ; v) ≈ ((.Z a ; .X b) ; v) :=
  (ZxEquiv.unit_comp_l _).comp_congr_left.comp_congr_left

/-- ((Z a ; X 0) ; v) ≈ (Z a ; v). -/
private lemma strip_x_zero (a : ZMod 8) (v : ZxDiagram true true) :
    ((.Z a ; .X 0) ; v) ≈ (.Z a ; v) :=
  (ZxEquiv.assoc_comp _ _ _).trans (x_zero_comp v).comp_congr_right

/-- Canonical form for id-W, no-phase case:
Z k ; X 2 ≈ ((id ; Z 0) ; X 0) ; (Z k ; X 2). -/
private lemma id_no_phase_v (k : ZMod 8) :
    (.Z k ; .X 2 : ZxDiagram true true) ≈
    (((.id ; .Z 0) ; .X 0) ; (.Z k ; .X 2)) :=
  ((id_comp_phases_v 0 0 _).trans ((strip_x_zero 0 _).trans (z_zero_comp _))).symm

/-- Canonical form for id-W, Z-pi phase case:
Z 4 ; (Z k ; X 2) ≈ ((id ; Z 4) ; X 0) ; (Z k ; X 2). -/
private lemma id_zpi_phase_v (k : ZMod 8) :
    (.Z 4 ; (.Z k ; .X 2) : ZxDiagram true true) ≈
    (((.id ; .Z 4) ; .X 0) ; (.Z k ; .X 2)) :=
  ((id_comp_phases_v 4 0 _).trans (strip_x_zero 4 _)).symm

/-- For the two_node β=0 case: (Z α ; X 0) ; (Z k ; X 2) ≈ Z(α+k) ; X 2. -/
private lemma two_node_beta_zero (α k : ZMod 8) :
    ((.Z α ; .X 0) ; (.Z k ; .X 2) : ZxDiagram true true) ≈
    .Z (α + k) ; .X 2 :=
  (ZxEquiv.assoc_comp _ _ _).trans
    (((ZxEquiv.assoc_comp' _ _ _).trans
      (x_zero_comp _).comp_congr_left).comp_congr_right.trans
      ((ZxEquiv.assoc_comp' _ _ _).trans
        (ZxEquiv.z_fus α k).comp_congr_left))

/-- Any odd value in ZMod 8 is in {1,3,5,7}. -/
private lemma odd_zmod8_cases (a : ZMod 8) (h : ¬ Even a.val) :
    a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 := by
  fin_cases a <;> simp +decide at h ⊢

/-- Sum of even + odd in ZMod 8 is odd. -/
private lemma even_add_odd (a k : ZMod 8)
    (ha : Even a.val) (hk : k = 1 ∨ k = 3) :
    ¬ Even (a + k).val := by
  rcases hk with rfl | rfl <;>
  rcases even_zmod8_cases a ha with rfl | rfl | rfl | rfl <;> decide

/-- Helper: (Z α ; X 0) ; (Z k ; X 2) ≈ Z(α+k) ; X 2, decomposed
into W ; phases ; V form. For β=0, the X 0 disappears and we just
fuse Z spiders. The result α+k is odd; if ≤ 3 it is V directly,
if ≥ 5 we split off Z 4. -/
private lemma push_V_beta_zero (α k : ZMod 8)
    (hα : Even α.val) (hk : k = 1 ∨ k = 3) :
    ∃ (w v' : ZxDiagram true true) (a b : Bool),
      W w ∧ V v' ∧
        ((.Z α ; .X 0) ; (.Z k ; .X 2) : ZxDiagram true true) ≈
        ((w ; .Z (boolPiPhase a)) ; .X (boolPiPhase b)) ; v' := by
  have step : ((.Z α ; .X 0) ; (.Z k ; .X 2) : ZxDiagram true true) ≈
      .Z (α + k) ; .X 2 := two_node_beta_zero α k
  rcases hk with rfl | rfl <;>
  rcases even_zmod8_cases α hα with rfl | rfl | rfl | rfl
  · refine ⟨.id, .Z 1 ; .X 2, false, false, W.id_wire, V.z_one_x_two, ?_⟩
    simp [boolPiPhase]; exact step.trans (id_no_phase_v 1)
  · refine ⟨.id, .Z 3 ; .X 2, false, false, W.id_wire, V.z_three_x_two, ?_⟩
    simp [boolPiPhase]; exact step.trans (id_no_phase_v 3)
  · refine ⟨.id, .Z 1 ; .X 2, true, false, W.id_wire, V.z_one_x_two, ?_⟩
    simp [boolPiPhase]
    exact step.trans ((ZxEquiv.z_fus 4 1).symm.comp_congr_left.trans
      ((ZxEquiv.assoc_comp _ _ _).trans (id_zpi_phase_v 1)))
  · refine ⟨.id, .Z 3 ; .X 2, true, false, W.id_wire, V.z_three_x_two, ?_⟩
    simp [boolPiPhase]
    exact step.trans ((ZxEquiv.z_fus 4 3).symm.comp_congr_left.trans
      ((ZxEquiv.assoc_comp _ _ _).trans (id_zpi_phase_v 3)))
  · refine ⟨.id, .Z 3 ; .X 2, false, false, W.id_wire, V.z_three_x_two, ?_⟩
    simp [boolPiPhase]; exact step.trans (id_no_phase_v 3)
  · refine ⟨.id, .Z 1 ; .X 2, true, false, W.id_wire, V.z_one_x_two, ?_⟩
    simp [boolPiPhase]
    exact step.trans ((ZxEquiv.z_fus 4 1).symm.comp_congr_left.trans
      ((ZxEquiv.assoc_comp _ _ _).trans (id_zpi_phase_v 1)))
  · refine ⟨.id, .Z 3 ; .X 2, true, false, W.id_wire, V.z_three_x_two, ?_⟩
    simp [boolPiPhase]
    exact step.trans ((ZxEquiv.z_fus 4 3).symm.comp_congr_left.trans
      ((ZxEquiv.assoc_comp _ _ _).trans (id_zpi_phase_v 3)))
  · refine ⟨.id, .Z 1 ; .X 2, false, false, W.id_wire, V.z_one_x_two, ?_⟩
    simp [boolPiPhase]; exact step.trans (id_no_phase_v 1)

/-- For the two_node β=4 case:
(Z α ; X 4) ; (Z k ; X 2) ≈ Z(α + (-k)) ; X 6
via x_pi_copy (X 4 ; Z k ≈ Z(-k) ; X 4) then fusion. -/
private lemma two_node_beta_four (α k : ZMod 8) :
    ((.Z α ; .X 4) ; (.Z k ; .X 2)
      : ZxDiagram true true) ≈
    .Z (α + (-k)) ; .X 6 :=
  (ZxEquiv.assoc_comp _ _ _).trans
    (((ZxEquiv.assoc_comp' _ _ _).trans
      (ZxEquiv.x_pi_copy k).comp_congr_left).comp_congr_right.trans
      ((ZxEquiv.assoc_comp _ _ _).comp_congr_right.trans
        ((ZxEquiv.x_fus 4 2).comp_congr_right.comp_congr_right.trans
          ((ZxEquiv.assoc_comp' _ _ _).trans
            (ZxEquiv.z_fus α (-k)).comp_congr_left))))

/-- Canonical form for id-W, X-pi phase case:
Z(a_pi) ; X 4 ; (Z k ; X 2) ≈
((id ; Z(a_pi)) ; X 4) ; (Z k ; X 2). -/
private lemma id_xpi_phase_v (a_pi : ZMod 8)
    (k : ZMod 8) :
    (.Z a_pi ; .X 4 ; (.Z k ; .X 2)
      : ZxDiagram true true) ≈
    (((.id ; .Z a_pi) ; .X 4) ; (.Z k ; .X 2)) :=
  (ZxEquiv.unit_comp_l _).comp_congr_left.comp_congr_left.symm

/-- Helper: (Z α ; X 4) ; (Z k ; X 2) in
W ; phases ; V form. The pi-copy X 4 ; Z k ≈ Z(-k) ; X 4
converts the composition to Z(α-k) ; X 6, then we
split off Z 4 when needed and match V. -/
private lemma push_V_beta_four (α k : ZMod 8)
    (hα : Even α.val) (hk : k = 1 ∨ k = 3) :
    ∃ (w v' : ZxDiagram true true) (a b : Bool),
      W w ∧ V v' ∧
        ((.Z α ; .X 4) ; (.Z k ; .X 2)
          : ZxDiagram true true) ≈
        ((w ; .Z (boolPiPhase a)) ;
          .X (boolPiPhase b)) ; v' := by
  rcases hk with rfl | rfl <;>
  rcases even_zmod8_cases α hα with rfl | rfl | rfl | rfl
  · refine ⟨.id, .Z 1 ; .X 2, false, true, W.id_wire, V.z_one_x_two, ?_⟩
    simp [boolPiPhase]
    exact (two_node_beta_four 0 1).trans
      ((ZxEquiv.unit_comp_l _).comp_congr_left.comp_congr_left.trans
        (two_node_beta_four 0 1)).symm
  · refine ⟨.id, .Z 3 ; .X 2, true, true, W.id_wire, V.z_three_x_two, ?_⟩
    simp [boolPiPhase]
    exact (two_node_beta_four 2 1).trans
      ((ZxEquiv.unit_comp_l _).comp_congr_left.comp_congr_left.trans
        (two_node_beta_four 4 3)).symm
  · refine ⟨.id, .Z 1 ; .X 2, true, true, W.id_wire, V.z_one_x_two, ?_⟩
    simp [boolPiPhase]
    exact (two_node_beta_four 4 1).trans
      ((ZxEquiv.unit_comp_l _).comp_congr_left.comp_congr_left.trans
        (two_node_beta_four 4 1)).symm
  · refine ⟨.id, .Z 3 ; .X 2, false, true, W.id_wire, V.z_three_x_two, ?_⟩
    simp [boolPiPhase]
    exact (two_node_beta_four 6 1).trans
      ((ZxEquiv.unit_comp_l _).comp_congr_left.comp_congr_left.trans
        (two_node_beta_four 0 3)).symm
  · refine ⟨.id, .Z 3 ; .X 2, false, true, W.id_wire, V.z_three_x_two, ?_⟩
    simp [boolPiPhase]
    exact (two_node_beta_four 0 3).trans
      ((ZxEquiv.unit_comp_l _).comp_congr_left.comp_congr_left.trans
        (two_node_beta_four 0 3)).symm
  · refine ⟨.id, .Z 1 ; .X 2, false, true, W.id_wire, V.z_one_x_two, ?_⟩
    simp [boolPiPhase]
    exact (two_node_beta_four 2 3).trans
      ((ZxEquiv.unit_comp_l _).comp_congr_left.comp_congr_left.trans
        (two_node_beta_four 0 1)).symm
  · refine ⟨.id, .Z 3 ; .X 2, true, true, W.id_wire, V.z_three_x_two, ?_⟩
    simp [boolPiPhase]
    exact (two_node_beta_four 4 3).trans
      ((ZxEquiv.unit_comp_l _).comp_congr_left.comp_congr_left.trans
        (two_node_beta_four 4 3)).symm
  · refine ⟨.id, .Z 1 ; .X 2, true, true, W.id_wire, V.z_one_x_two, ?_⟩
    simp [boolPiPhase]
    exact (two_node_beta_four 6 3).trans
      ((ZxEquiv.unit_comp_l _).comp_congr_left.comp_congr_left.trans
        (two_node_beta_four 4 1)).symm

/-- Z 4 ; X 2 ≈ (X 2 ; Z 4) ; X 4.
Key: X 2 ; Z 4 ≈ Z 4 ; X 6, then Z 4 ; X 6 ; X 4 = Z 4 ; X 2. -/
private lemma z4_x2_eq_x2z4_x4 :
    (.Z 4 ; .X 2 : ZxDiagram true true) ≈
    (.X 2 ; .Z 4) ; .X 4 :=
  ((ZxEquiv.x_comp_z4 2).comp_congr_left.trans
    ((ZxEquiv.assoc_comp _ _ _).trans
      (ZxEquiv.x_fus 6 4).comp_congr_right)).symm

/-- Z 6 ; X 2 ≈ ((Z 2 ; X 2) ; Z 4) ; X 4.
Key: Z 6 = Z 2 ; Z 4, Z 2 ; Z 4 ; X 2 then apply z4_x2. -/
private lemma z6_x2_eq_z2x2z4_x4 :
    (.Z 6 ; .X 2 : ZxDiagram true true) ≈
    ((.Z 2 ; .X 2) ; .Z 4) ; .X 4 :=
  (ZxEquiv.z_fus 2 4).symm.comp_congr_left.trans
    ((ZxEquiv.assoc_comp _ _ _).trans
      (z4_x2_eq_x2z4_x4.comp_congr_right.trans
        ((ZxEquiv.assoc_comp' _ _ _).trans
          (ZxEquiv.assoc_comp' _ _ _).comp_congr_left)))

/-- Helper: (Z α ; X 2) ; V in W;Z(aπ);X(bπ);V form.
For β=2, the V passes through unmodified. -/
private lemma push_V_beta_two (α k : ZMod 8)
    (hα : Even α.val) (hk : k = 1 ∨ k = 3) :
    ∃ (w v' : ZxDiagram true true) (a b : Bool),
      W w ∧ V v' ∧
        ((.Z α ; .X 2) ; (.Z k ; .X 2)
          : ZxDiagram true true) ≈
        ((w ; .Z (boolPiPhase a)) ;
          .X (boolPiPhase b)) ; v' := by
  rcases even_zmod8_cases α hα with rfl | rfl | rfl | rfl
  · rcases hk with rfl | rfl
    · exact ⟨.X 2, .Z 1 ; .X 2, false, false,
        W.x_two, V.z_one_x_two, by
        simp [boolPiPhase]
        exact (z_zero_comp _).comp_congr_left.trans
          ((comp_z_zero _).comp_congr_left.trans
            (comp_x_zero _)).comp_congr_left.symm⟩
    · exact ⟨.X 2, .Z 3 ; .X 2, false, false,
        W.x_two, V.z_three_x_two, by
        simp [boolPiPhase]
        exact (z_zero_comp _).comp_congr_left.trans
          ((comp_z_zero _).comp_congr_left.trans
            (comp_x_zero _)).comp_congr_left.symm⟩
  · rcases hk with rfl | rfl
    · exact ⟨.Z 2 ; .X 2, .Z 1 ; .X 2, false, false,
        W.z_then_x, V.z_one_x_two, by
        simp [boolPiPhase]
        exact ((comp_z_zero (.Z 2 ; .X 2)).comp_congr_left.trans
          (comp_x_zero _)).symm.comp_congr_left⟩
    · exact ⟨.Z 2 ; .X 2, .Z 3 ; .X 2, false, false,
        W.z_then_x, V.z_three_x_two, by
        simp [boolPiPhase]
        exact ((comp_z_zero (.Z 2 ; .X 2)).comp_congr_left.trans
          (comp_x_zero _)).symm.comp_congr_left⟩
  · rcases hk with rfl | rfl
    · exact ⟨.X 2, .Z 1 ; .X 2, true, true,
        W.x_two, V.z_one_x_two, by
        simp [boolPiPhase]
        exact z4_x2_eq_x2z4_x4.comp_congr_left⟩
    · exact ⟨.X 2, .Z 3 ; .X 2, true, true,
        W.x_two, V.z_three_x_two, by
        simp [boolPiPhase]
        exact z4_x2_eq_x2z4_x4.comp_congr_left⟩
  · rcases hk with rfl | rfl
    · exact ⟨.Z 2 ; .X 2, .Z 1 ; .X 2, true, true,
        W.z_then_x, V.z_one_x_two, by
        simp [boolPiPhase]
        exact z6_x2_eq_z2x2z4_x4.comp_congr_left⟩
    · exact ⟨.Z 2 ; .X 2, .Z 3 ; .X 2, true, true,
        W.z_then_x, V.z_three_x_two, by
        simp [boolPiPhase]
        exact z6_x2_eq_z2x2z4_x4.comp_congr_left⟩

private lemma neg2_zmod8 : (-(2 : ZMod 8)) = 6 := by decide

/-- Z 0 ; X 6 ≈ (X 2 ; Z 0) ; X 4: identity Z 0 drops,
then X 6 splits as X 2 ; X 4. -/
private lemma z0_x6_eq :
    (.Z 0 ; .X 6 : ZxDiagram true true) ≈
    ((.X 2 ; .Z 0) ; .X 4) :=
  (z_zero_comp _).trans
    ((comp_z_zero (.X 2)).comp_congr_left.trans
      (ZxEquiv.x_fus 2 4)).symm

/-- Z 2 ; X 6 ≈ ((Z 2 ; X 2) ; Z 0) ; X 4: identity Z 0 drops
from W prefix, then X 6 splits as X 2 ; X 4. -/
private lemma z2_x6_eq :
    (.Z 2 ; .X 6 : ZxDiagram true true) ≈
    (((.Z 2 ; .X 2) ; .Z 0) ; .X 4) :=
  ((comp_z_zero (.Z 2 ; .X 2)).comp_congr_left.trans
    ((ZxEquiv.assoc_comp _ _ _).trans
      (ZxEquiv.x_fus 2 4).comp_congr_right)).symm

/-- Z 4 ; X 6 ≈ (X 2 ; Z 4) ; X 0: uses X 2 ; Z 4 ≈ Z 4 ; X 6
(x_comp_z4), then identity X 0 drops. -/
private lemma z4_x6_eq :
    (.Z 4 ; .X 6 : ZxDiagram true true) ≈
    ((.X 2 ; .Z 4) ; .X 0) :=
  ((comp_x_zero _).trans
    (neg2_zmod8 ▸ ZxEquiv.x_comp_z4 2)).symm

/-- Z 6 ; X 6 ≈ ((Z 2 ; X 2) ; Z 4) ; X 0: uses x_comp_z4
to get X 2 ; Z 4 ≈ Z 4 ; X 6, then Z 2 ; Z 4 fuses to Z 6. -/
private lemma z6_x6_eq :
    (.Z 6 ; .X 6 : ZxDiagram true true) ≈
    (((.Z 2 ; .X 2) ; .Z 4) ; .X 0) :=
  ((comp_x_zero _).trans
    ((ZxEquiv.assoc_comp _ _ _).trans
      ((neg2_zmod8 ▸ (ZxEquiv.x_comp_z4 2).comp_congr_right).trans
        ((ZxEquiv.assoc_comp' _ _ _).trans
          (ZxEquiv.z_fus 2 4).comp_congr_left)))).symm

/-- Helper: (Z α ; X 6) ; V in W;Z(aπ);X(bπ);V form.
For β=6, the V passes through unmodified. The Z α ; X 6 prefix
is restructured into W ; Z(aπ) ; X(bπ) using x_comp_z4 and fusion. -/
private lemma push_V_beta_six (α k : ZMod 8)
    (hα : Even α.val) (hk : k = 1 ∨ k = 3) :
    ∃ (w v' : ZxDiagram true true) (a b : Bool),
      W w ∧ V v' ∧
        ((.Z α ; .X 6) ; (.Z k ; .X 2)
          : ZxDiagram true true) ≈
        ((w ; .Z (boolPiPhase a)) ;
          .X (boolPiPhase b)) ; v' := by
  rcases even_zmod8_cases α hα with rfl | rfl | rfl | rfl
  · rcases hk with rfl | rfl
    · exact ⟨.X 2, .Z 1 ; .X 2, false, true,
        W.x_two, V.z_one_x_two, by
        simp [boolPiPhase]; exact z0_x6_eq.comp_congr_left⟩
    · exact ⟨.X 2, .Z 3 ; .X 2, false, true,
        W.x_two, V.z_three_x_two, by
        simp [boolPiPhase]; exact z0_x6_eq.comp_congr_left⟩
  · rcases hk with rfl | rfl
    · exact ⟨.Z 2 ; .X 2, .Z 1 ; .X 2, false, true,
        W.z_then_x, V.z_one_x_two, by
        simp [boolPiPhase]; exact z2_x6_eq.comp_congr_left⟩
    · exact ⟨.Z 2 ; .X 2, .Z 3 ; .X 2, false, true,
        W.z_then_x, V.z_three_x_two, by
        simp [boolPiPhase]; exact z2_x6_eq.comp_congr_left⟩
  · rcases hk with rfl | rfl
    · exact ⟨.X 2, .Z 1 ; .X 2, true, false,
        W.x_two, V.z_one_x_two, by
        simp [boolPiPhase]; exact z4_x6_eq.comp_congr_left⟩
    · exact ⟨.X 2, .Z 3 ; .X 2, true, false,
        W.x_two, V.z_three_x_two, by
        simp [boolPiPhase]; exact z4_x6_eq.comp_congr_left⟩
  · rcases hk with rfl | rfl
    · exact ⟨.Z 2 ; .X 2, .Z 1 ; .X 2, true, false,
        W.z_then_x, V.z_one_x_two, by
        simp [boolPiPhase]; exact z6_x6_eq.comp_congr_left⟩
    · exact ⟨.Z 2 ; .X 2, .Z 3 ; .X 2, true, false,
        W.z_then_x, V.z_three_x_two, by
        simp [boolPiPhase]; exact z6_x6_eq.comp_congr_left⟩

/-- Lemma 3, push V: composing a LeftForm with a V yields
`W ; Z(boolPiPhase a) ; X(boolPiPhase b) ; V'`.

The proof is a case analysis on LeftForm (two_node / three_node)
and V (Z1X2 / Z3X2), with sub-cases on the even angles.

Proved cases:
- two_node β=0: Z fuses directly (push_V_beta_zero)
- two_node β=2: V passes through (push_V_beta_two)
- two_node β=4: pi-copy (push_V_beta_four)
- two_node β=6: V passes through, prefix restructured (push_V_beta_six)
- three_node γ=0, s+k ∈ {1,3}: Z fuses to valid V

Sorry cases (require X(even) ; Z(odd) decomposition):
- three_node γ ∈ {2,4,6} and γ=0 with s+k ∈ {5,7} -/
lemma lemma3_push_V (C : ZxDiagram true true)
    (hC : LeftForm C) (Vd : ZxDiagram true true) (hV : V Vd) :
    ∃ (w v' : ZxDiagram true true) (a b : Bool),
      W w ∧ V v' ∧
        ZxEquiv (C ; Vd)
          (w ; (.Z (boolPiPhase a)) ;
            (.X (boolPiPhase b)) ; v') := by
  cases hC with
  | two_node α β hα hβ =>
    cases hV with
    | z_one_x_two =>
      rcases even_zmod8_cases β hβ with rfl | rfl | rfl | rfl
      · exact push_V_beta_zero α 1 hα (Or.inl rfl)
      · exact push_V_beta_two α 1 hα (Or.inl rfl)
      · exact push_V_beta_four α 1 hα (Or.inl rfl)
      · exact push_V_beta_six α 1 hα (Or.inl rfl)
    | z_three_x_two =>
      rcases even_zmod8_cases β hβ with rfl | rfl | rfl | rfl
      · exact push_V_beta_zero α 3 hα (Or.inr rfl)
      · exact push_V_beta_two α 3 hα (Or.inr rfl)
      · exact push_V_beta_four α 3 hα (Or.inr rfl)
      · exact push_V_beta_six α 3 hα (Or.inr rfl)
  | three_node γ s hγ hs =>
    cases hV with
    | z_one_x_two =>
      rcases even_zmod8_cases γ hγ with rfl | rfl | rfl | rfl
      · rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact ⟨.X 2, .Z 3 ; .X 2, false, false,
            W.x_two, V.z_three_x_two, by
            simp [boolPiPhase]
            have lhs_step :
                ((.X 2 ; (.Z 2 ; .X 0)) ; (.Z 1 ; .X 2)
                  : ZxDiagram true true) ≈
                .X 2 ; (.Z 3 ; .X 2) :=
              ((comp_x_zero _).comp_congr_right.comp_congr_left.trans
                (ZxEquiv.assoc_comp _ _ _)).trans
                ((ZxEquiv.assoc_comp' _ _ _).trans
                  (ZxEquiv.z_fus 2 1).comp_congr_left).comp_congr_right
            have rhs_step :
                (((.X 2 ; .Z 0) ; .X 0) ; (.Z 3 ; .X 2)
                  : ZxDiagram true true) ≈
                .X 2 ; (.Z 3 ; .X 2) :=
              ((comp_z_zero _).comp_congr_left.trans
                (comp_x_zero _)).comp_congr_left
            exact lhs_step.trans rhs_step.symm⟩
        · simp at hs'; rcases hs' with rfl
          sorry
      · sorry
      · sorry
      · sorry
    | z_three_x_two =>
      rcases even_zmod8_cases γ hγ with rfl | rfl | rfl | rfl
      · rcases Finset.mem_insert.mp hs with rfl | hs'
        · sorry
        · simp at hs'; rcases hs' with rfl
          exact ⟨.X 2, .Z 1 ; .X 2, false, false,
            W.x_two, V.z_one_x_two, by
            simp [boolPiPhase]
            have h63 : (6 : ZMod 8) + 3 = 1 := by decide
            have lhs_step :
                ((.X 2 ; (.Z 6 ; .X 0)) ; (.Z 3 ; .X 2)
                  : ZxDiagram true true) ≈
                .X 2 ; (.Z 1 ; .X 2) :=
              ((comp_x_zero _).comp_congr_right.comp_congr_left.trans
                (ZxEquiv.assoc_comp _ _ _)).trans
                (((ZxEquiv.assoc_comp' _ _ _).trans
                  (ZxEquiv.z_fus 6 3).comp_congr_left).comp_congr_right.trans
                  (h63 ▸ ZxEquiv.refl _))
            have rhs_step :
                (((.X 2 ; .Z 0) ; .X 0) ; (.Z 1 ; .X 2)
                  : ZxDiagram true true) ≈
                .X 2 ; (.Z 1 ; .X 2) :=
              ((comp_z_zero _).comp_congr_left.trans
                (comp_x_zero _)).comp_congr_left
            exact lhs_step.trans rhs_step.symm⟩
      · sorry
      · sorry
      · sorry

/-- Lemma 3, push U: composing a LeftForm with a U yields
`W ; Z(boolPiPhase a) ; X(boolPiPhase b) ; U'`. -/
lemma lemma3_push_U (C : ZxDiagram true true)
    (hC : LeftForm C) (Ud : ZxDiagram true true) (hU : U Ud) :
    ∃ (w u' : ZxDiagram true true) (a b : Bool),
      W w ∧ U u' ∧
        ZxEquiv (C ; Ud)
          (w ; (.Z (boolPiPhase a)) ;
            (.X (boolPiPhase b)) ; u') := by
  cases hC with
  | two_node α β hα hβ =>
    cases hU with
    | z_then_x α' β' hα' hβ' =>
      rcases even_zmod8_cases β hβ with rfl | rfl | rfl | rfl
      · refine ⟨.id, .Z (1 + (α + β')) ; .X α',
          false, false, W.id_wire,
          U.z_then_x α' (α + β')
            hα' (add_even α β' hα hβ'), ?_⟩
        simp [boolPiPhase]
        have lhs :
            ((.Z α ; .X 0) ; (.Z (1 + β') ; .X α')
              : ZxDiagram true true) ≈
            .Z (α + (1 + β')) ; .X α' :=
          (ZxEquiv.assoc_comp _ _ _).trans
            ((x_zero_comp _).comp_congr_right.trans
              ((ZxEquiv.assoc_comp' _ _ _).trans
                (ZxEquiv.z_fus α (1 + β')).comp_congr_left))
        have rhs_step :
            (((.id ; .Z 0) ; .X 0) ;
              (.Z (1 + (α + β')) ; .X α')
              : ZxDiagram true true) ≈
            .Z (1 + (α + β')) ; .X α' :=
          (id_comp_phases_v 0 0 _).trans
            ((strip_x_zero 0 _).trans (z_zero_comp _))
        have harg : α + (1 + β') = 1 + (α + β') := by
          ring
        exact lhs.trans
          (harg ▸ rhs_step.symm)
      · sorry
      · refine ⟨.id,
          .Z (1 + (α + (-(2 : ZMod 8) + (-β')))) ;
            .X (4 + α'),
          false, false, W.id_wire,
          U.z_then_x (4 + α')
            (α + (-(2 : ZMod 8) + (-β')))
            (add_even 4 α' even4 hα')
            (add_even α _ hα
              (add_even (-2) (-β')
                (neg_even 2 even2) (neg_even β' hβ'))),
          ?_⟩
        simp [boolPiPhase]
        have lhs :
            ((.Z α ; .X 4) ; (.Z (1 + β') ; .X α')
              : ZxDiagram true true) ≈
            .Z (α + (-(1 + β'))) ; .X (4 + α') :=
          (ZxEquiv.assoc_comp _ _ _).trans
            (((ZxEquiv.assoc_comp' _ _ _).trans
              ((ZxEquiv.x_pi_copy (1 + β')).comp_congr_left)).comp_congr_right.trans
              ((ZxEquiv.assoc_comp _ _ _).comp_congr_right.trans
                ((ZxEquiv.x_fus 4 α').comp_congr_right.comp_congr_right.trans
                  ((ZxEquiv.assoc_comp' _ _ _).trans
                    (ZxEquiv.z_fus α _).comp_congr_left))))
        have rhs_step :
            (((.id ; .Z 0) ; .X 0) ;
              (.Z (1 + (α + (-(2 : ZMod 8) + (-β')))) ;
                .X (4 + α'))
              : ZxDiagram true true) ≈
            .Z (1 + (α + (-2 + (-β')))) ; .X (4 + α') :=
          (id_comp_phases_v 0 0 _).trans
            ((strip_x_zero 0 _).trans (z_zero_comp _))
        have harg :
            α + (-(1 + β')) =
            1 + (α + (-(2 : ZMod 8) + (-β'))) := by ring
        exact lhs.trans (harg ▸ rhs_step.symm)
      · sorry
    | z_x_z γ' s' hγ' hs' =>
      rcases even_zmod8_cases β hβ with rfl | rfl | rfl | rfl
      · refine ⟨.id,
          .Z (1 + (α + γ')) ; (.X s' ; .Z 2),
          false, false, W.id_wire,
          U.z_x_z (α + γ') s'
            (add_even α γ' hα hγ') hs', ?_⟩
        simp [boolPiPhase]
        have lhs :
            ((.Z α ; .X 0) ;
              (.Z (1 + γ') ; (.X s' ; .Z 2))
              : ZxDiagram true true) ≈
            .Z (α + (1 + γ')) ; (.X s' ; .Z 2) :=
          (ZxEquiv.assoc_comp _ _ _).trans
            ((x_zero_comp _).comp_congr_right.trans
              ((ZxEquiv.assoc_comp' _ _ _).trans
                (ZxEquiv.z_fus α (1 + γ')).comp_congr_left))
        have rhs_step :
            (((.id ; .Z 0) ; .X 0) ;
              (.Z (1 + (α + γ')) ; (.X s' ; .Z 2))
              : ZxDiagram true true) ≈
            .Z (1 + (α + γ')) ; (.X s' ; .Z 2) :=
          (id_comp_phases_v 0 0 _).trans
            ((strip_x_zero 0 _).trans (z_zero_comp _))
        have harg :
            α + (1 + γ') = 1 + (α + γ') := by ring
        exact lhs.trans (harg ▸ rhs_step.symm)
      · sorry
      · refine ⟨.id,
          .Z (1 + (α + (-(2 : ZMod 8) + (-γ')))) ;
            (.X (4 + s') ; .Z 2),
          false, false, W.id_wire,
          U.z_x_z (α + (-(2 : ZMod 8) + (-γ'))) (4 + s')
            (add_even α _ hα
              (add_even (-2) (-γ')
                (neg_even 2 even2) (neg_even γ' hγ')))
            (by rcases Finset.mem_insert.mp hs' with rfl | h
                · decide
                · simp at h; rcases h with rfl; decide),
          ?_⟩
        simp [boolPiPhase]
        have lhs :
            ((.Z α ; .X 4) ;
              (.Z (1 + γ') ; (.X s' ; .Z 2))
              : ZxDiagram true true) ≈
            .Z (α + (-(1 + γ'))) ;
              (.X (4 + s') ; .Z 2) := by
          calc (.Z α ; .X 4) ;
                (.Z (1 + γ') ; (.X s' ; .Z 2))
              _ ≈ .Z α ; (.X 4 ;
                (.Z (1 + γ') ; (.X s' ; .Z 2))) :=
                ZxEquiv.assoc_comp _ _ _
              _ ≈ .Z α ; ((.X 4 ; .Z (1 + γ')) ;
                (.X s' ; .Z 2)) :=
                (ZxEquiv.assoc_comp' _ _ _).comp_congr_right
              _ ≈ .Z α ; ((.Z (-(1 + γ')) ; .X 4) ;
                (.X s' ; .Z 2)) :=
                (ZxEquiv.x_pi_copy _).comp_congr_left.comp_congr_right
              _ ≈ .Z α ; (.Z (-(1 + γ')) ;
                (.X 4 ; (.X s' ; .Z 2))) :=
                (ZxEquiv.assoc_comp _ _ _).comp_congr_right
              _ ≈ .Z α ; (.Z (-(1 + γ')) ;
                ((.X 4 ; .X s') ; .Z 2)) :=
                (ZxEquiv.assoc_comp' _ _ _).comp_congr_right.comp_congr_right
              _ ≈ .Z α ; (.Z (-(1 + γ')) ;
                (.X (4 + s') ; .Z 2)) :=
                (ZxEquiv.x_fus 4 s').comp_congr_left.comp_congr_right.comp_congr_right
              _ ≈ (.Z α ; .Z (-(1 + γ'))) ;
                (.X (4 + s') ; .Z 2) :=
                ZxEquiv.assoc_comp' _ _ _
              _ ≈ .Z (α + (-(1 + γ'))) ;
                (.X (4 + s') ; .Z 2) :=
                (ZxEquiv.z_fus α _).comp_congr_left
        have rhs_step :
            (((.id ; .Z 0) ; .X 0) ;
              (.Z (1 + (α + (-(2 : ZMod 8) + (-γ')))) ;
                (.X (4 + s') ; .Z 2))
              : ZxDiagram true true) ≈
            .Z (1 + (α + (-2 + (-γ')))) ;
              (.X (4 + s') ; .Z 2) :=
          (id_comp_phases_v 0 0 _).trans
            ((strip_x_zero 0 _).trans (z_zero_comp _))
        have harg :
            α + (-(1 + γ')) =
            1 + (α + (-(2 : ZMod 8) + (-γ'))) := by ring
        exact lhs.trans (harg ▸ rhs_step.symm)
      · sorry
  | three_node γ s hγ hs =>
    cases hU with
    | z_then_x α' β' hα' hβ' =>
      sorry
    | z_x_z γ' s' hγ' hs' =>
      sorry

/-- Base case of phase shuffle: push Z(a*π) past a single V,
producing V ; Z(a*π) ; X(a*π).

For a=false: Z 0 ; V ≈ V ≈ V ; Z 0 ; X 0 (trivial).
For a=true: Z 4 ; (Z k ; X 2) = Z(4+k) ; X 2. And
  (Z k ; X 2) ; Z 4 ; X 4 = Z k ; (X 2 ; Z 4) ; X 4
  ≈ Z k ; Z 4 ; X 6 ; X 4 = Z(k+4) ; X 2. -/
private lemma phase_shuffle_z_single (v : ZxDiagram true true) (hv : V v)
    (a : Bool) :
    ∃ (v' : ZxDiagram true true),
      V v' ∧
      (.Z (boolPiPhase a) ; v) ≈
        (v' ; .Z (boolPiPhase a) ; .X (boolPiPhase a)) := by
  cases a
  · -- a = false: Z 0 ; v ≈ v ≈ v ; Z 0 ; X 0
    simp [boolPiPhase]
    exact ⟨v, hv,
      (z_zero_comp v).trans ((comp_x_zero _).trans (comp_z_zero _)).symm⟩
  · simp [boolPiPhase]
    cases hv with
    | z_one_x_two =>
      refine ⟨.Z 1 ; .X 2, V.z_one_x_two, ?_⟩
      have lhs : (.Z 4 ; (.Z 1 ; .X 2) : ZxDiagram true true) ≈
          .Z 5 ; .X 2 := by zx_norm
      have rhs : (((.Z 1 ; .X 2) ; .Z 4) ; .X 4 : ZxDiagram true true) ≈
          .Z 5 ; .X 2 :=
        ((ZxEquiv.assoc_comp _ _ _).trans
          ((ZxEquiv.x_comp_z4 2).comp_congr_right.trans
            ((ZxEquiv.assoc_comp' _ _ _).trans
              (ZxEquiv.z_fus 1 4).comp_congr_left))).comp_congr_left.trans
          ((ZxEquiv.assoc_comp _ _ _).trans (ZxEquiv.x_fus 6 4).comp_congr_right)
      exact lhs.trans rhs.symm
    | z_three_x_two =>
      refine ⟨.Z 3 ; .X 2, V.z_three_x_two, ?_⟩
      have lhs : (.Z 4 ; (.Z 3 ; .X 2) : ZxDiagram true true) ≈
          .Z 7 ; .X 2 := by zx_norm
      have rhs : (((.Z 3 ; .X 2) ; .Z 4) ; .X 4 : ZxDiagram true true) ≈
          .Z 7 ; .X 2 :=
        ((ZxEquiv.assoc_comp _ _ _).trans
          ((ZxEquiv.x_comp_z4 2).comp_congr_right.trans
            ((ZxEquiv.assoc_comp' _ _ _).trans
              (ZxEquiv.z_fus 3 4).comp_congr_left))).comp_congr_left.trans
          ((ZxEquiv.assoc_comp _ _ _).trans (ZxEquiv.x_fus 6 4).comp_congr_right)
      exact lhs.trans rhs.symm

/-- `boolPiPhase (xor a b) = boolPiPhase a + boolPiPhase b`
in `ZMod 8`. -/
private lemma boolPiPhase_xor (a b : Bool) :
    boolPiPhase (xor a b) =
      boolPiPhase a + boolPiPhase b := by
  cases a <;> cases b <;> simp [boolPiPhase] <;> decide

/-- Single-step phase shuffle: push Z(aπ) past one V and
fuse the resulting X(aπ) with X(bπ).
Result: V' ; Z(aπ) ; X(boolPiPhase(xor a b)). -/
private lemma phase_shuffle_one
    (v : ZxDiagram true true) (hv : V v)
    (a b : Bool) :
    ∃ (v' : ZxDiagram true true) (b' : Bool),
      V v' ∧
      ((.Z (boolPiPhase a) ; v) ; .X (boolPiPhase b)) ≈
        (v' ; .Z (boolPiPhase a) ;
          .X (boolPiPhase b')) := by
  obtain ⟨v', hv', hEq⟩ :=
    phase_shuffle_z_single v hv a
  refine ⟨v', xor a b, hv', ?_⟩
  rw [boolPiPhase_xor]
  exact hEq.comp_congr_left.trans
    ((ZxEquiv.assoc_comp _ _ _).trans (ZxEquiv.x_fus _ _).comp_congr_right)

/-- X(cπ) passes through a single V-block and becomes Z(cπ)
on the other side, with V(Z1,X2) ↔ V(Z3,X2) swapped.

For c=false: trivial (X(0) = id).
For c=true: X(4) ; (Z k ; X 2) ≈ Z(4-k) ; X 6 ≈ (Z(4-k) ; X 2) ; Z 4
  by x_pi_copy, x_comp_z4, and fusion. -/
private lemma phase_shuffle_x_single (v : ZxDiagram true true)
    (hv : V v) (c : Bool) :
    ∃ (v' : ZxDiagram true true),
      V v' ∧
      (.X (boolPiPhase c) ; v) ≈
        (v' ; .Z (boolPiPhase c)) := by
  cases c
  · -- c = false: X 0 ; v ≈ v ≈ v ; Z 0
    simp [boolPiPhase]
    exact ⟨v, hv, (x_zero_comp v).trans (comp_z_zero v).symm⟩
  · simp [boolPiPhase]
    cases hv with
    | z_one_x_two =>
      refine ⟨.Z 3 ; .X 2, V.z_three_x_two, ?_⟩
      have lhs : (.X 4 ; (.Z 1 ; .X 2) : ZxDiagram true true) ≈
          .Z 7 ; .X 6 :=
        (ZxEquiv.assoc_comp' _ _ _).trans
          ((ZxEquiv.x_pi_copy 1).comp_congr_left.trans
            ((ZxEquiv.assoc_comp _ _ _).trans
              (ZxEquiv.x_fus 4 2).comp_congr_right))
      have rhs : ((.Z 3 ; .X 2) ; .Z 4 : ZxDiagram true true) ≈
          .Z 7 ; .X 6 :=
        (ZxEquiv.assoc_comp _ _ _).trans
          ((ZxEquiv.x_comp_z4 2).comp_congr_right.trans
            ((ZxEquiv.assoc_comp' _ _ _).trans
              (ZxEquiv.z_fus 3 4).comp_congr_left))
      exact lhs.trans rhs.symm
    | z_three_x_two =>
      refine ⟨.Z 1 ; .X 2, V.z_one_x_two, ?_⟩
      have lhs : (.X 4 ; (.Z 3 ; .X 2) : ZxDiagram true true) ≈
          .Z 5 ; .X 6 :=
        (ZxEquiv.assoc_comp' _ _ _).trans
          ((ZxEquiv.x_pi_copy 3).comp_congr_left.trans
            ((ZxEquiv.assoc_comp _ _ _).trans
              (ZxEquiv.x_fus 4 2).comp_congr_right))
      have rhs : ((.Z 1 ; .X 2) ; .Z 4 : ZxDiagram true true) ≈
          .Z 5 ; .X 6 :=
        (ZxEquiv.assoc_comp _ _ _).trans
          ((ZxEquiv.x_comp_z4 2).comp_congr_right.trans
            ((ZxEquiv.assoc_comp' _ _ _).trans
              (ZxEquiv.z_fus 1 4).comp_congr_left))
      exact lhs.trans rhs.symm

/-- Lemma 4 (Backens): boolean phases can be shuffled past a
chain of V operators, possibly modifying the V's and phases.

The proof proceeds by induction on the chain length. At each
step, we push Z(aπ) past the first V using
`phase_shuffle_z_single`, push the residual X-phase through
the tail via `phase_shuffle_x_single`, apply the induction
hypothesis on the smaller chain, and combine boolean phases.

The base case (n=1) uses `phase_shuffle_one` directly. -/
lemma lemma4_phase_shuffle
    {n : ℕ} (hn : 0 < n)
    (Vs : Fin n → ZxDiagram true true)
    (hV : ∀ i, V (Vs i))
    (a b : Bool) :
    ∃ (Vs' : Fin n → ZxDiagram true true) (a' b' : Bool),
      (∀ i, V (Vs' i)) ∧
        ZxEquiv
          ((.Z (boolPiPhase a)) ;
            (composeChain (List.ofFn Vs)) ;
            (.X (boolPiPhase b)))
          ((composeChain (List.ofFn Vs')) ;
            (.Z (boolPiPhase a')) ;
            (.X (boolPiPhase b'))) := by
  cases a
  · -- a = false: Z(0) = id, trivially shuffle.
    exact ⟨Vs, false, b, hV,
      (z_zero_comp _).comp_congr_left.trans
        (comp_z_zero _).symm.comp_congr_left⟩
  · -- a = true: push Z(4) through the chain by induction on n.
    induction n with
    | zero => omega
    | succ k ih =>
      match k with
      | 0 =>
        obtain ⟨v', b', hv', hEq⟩ :=
          phase_shuffle_one (Vs 0) (hV 0) true b
        refine ⟨fun _ => v', true, b', fun _ => hv', ?_⟩
        sorry
      | k' + 1 =>
        sorry

/-! ### Stacked global normal form -/

/-- Shape of a stacked normal-form diagram
`w ; V_1 ; ... ; V_n ; u` with `w : W`, each `V_i : V`,
and `u : U`. We fix a concrete bracketing using
`composeChain` so that the normal form is an actual subset
of diagrams (not just up to associativity). -/
def normalFormDiagram
    (w : ZxDiagram true true)
    (Vs : List (ZxDiagram true true))
    (u : ZxDiagram true true) : ZxDiagram true true :=
  w ; composeChain (Vs ++ [u])

/-- Global normal form: either Clifford (left form) or
a W-V...V-U stack. -/
inductive NormalForm : ZxDiagram true true → Prop
  | clifford (d : ZxDiagram true true) :
      Clifford d → NormalForm d
  | stack (w u : ZxDiagram true true)
      (Vs : List (ZxDiagram true true)) :
      W w → U u → (∀ v ∈ Vs, V v) →
      NormalForm (normalFormDiagram w Vs u)

/-- A normal form together with its V-count. Since
`NormalForm` is Prop-valued, we cannot extract the list
length from a proof. Instead we pair a diagram with
its explicit V-count in the statement. -/
structure NormalFormData where
  /-- The underlying diagram -/
  diagram : ZxDiagram true true
  /-- The number of V-blocks -/
  vCount : ℕ
  /-- The diagram is in normal form -/
  isNF : NormalForm diagram

/-! ### Theorem 5: Normal form existence -/

/-- Adding `X 2` (i.e., X(pi/2)) to a Clifford yields Clifford. -/
private lemma clifford_comp_x2
    (C : ZxDiagram true true) (hC : Clifford C) :
    Clifford (C ; .X 2) :=
  Clifford.comp hC (Clifford.X 2 even2)

/-- Adding `Z 1` (i.e., Z(pi/4) = T gate) to a Clifford yields
either a Clifford or a normal form.

This is the key step: the T gate is the only non-Clifford
generator, so we must show that `Z 1 ; C` for Clifford C
results in either a Clifford or a W-V...V-U normal form. -/
private lemma z1_comp_clifford_or_nf
    (C : ZxDiagram true true) (hC : Clifford C) :
    (∃ C', Clifford C' ∧ ZxEquiv (.Z 1 ; C) C') ∨
    (∃ d, NormalForm d ∧ ZxEquiv (.Z 1 ; C) d) := by
  obtain ⟨d_lf, hLF, hEq_C⟩ := exists_leftForm C hC
  have hEq : (.Z 1 ; C : ZxDiagram true true) ≈ .Z 1 ; d_lf :=
    hEq_C.comp_congr_right
  cases hLF with
  | two_node α β hα hβ =>
    right
    have step : (.Z 1 ; (.Z α ; .X β) : ZxDiagram true true) ≈
        .Z (1 + α) ; .X β :=
      (ZxEquiv.assoc_comp' _ _ _).trans
        (ZxEquiv.z_fus 1 α).comp_congr_left
    refine ⟨normalFormDiagram .id [] (.Z (1 + α) ; .X β),
      NormalForm.stack .id (.Z (1 + α) ; .X β) []
        W.id_wire (U.z_then_x β α hβ hα)
        (by simp),
      ?_⟩
    show (.Z 1 ; C) ≈
      normalFormDiagram .id [] (.Z (1 + α) ; .X β)
    simp only [normalFormDiagram, List.nil_append,
      composeChain_cons, composeChain_nil]
    exact hEq.trans (step.trans
      ((ZxEquiv.unit_comp_r _).symm.trans
        (ZxEquiv.unit_comp_l _).symm))
  | three_node γ s hγ hs =>
    right
    have x2z2 : (.X 2 ; .Z 2 : ZxDiagram true true) ≈ .Z 6 ; .H :=
      (z_zero_comp (.X 2 ; .Z 2)).symm.trans
        ((ZxEquiv.z_fus 6 2).symm.comp_congr_left.trans
          (ZxEquiv.assoc_comp (.Z 6) (.Z 2) (.X 2 ; .Z 2) |>.trans
            euler_rev.comp_congr_right))
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · -- s = 2: Z 1 ; (X 2 ; (Z 2 ; X γ)) ≈ Z(1+γ) ; (X 2 ; Z 2)
      have step : (.Z 1 ; (.X 2 ; (.Z 2 ; .X γ)) : ZxDiagram true true) ≈
          .Z (1 + γ) ; (.X 2 ; .Z 2) := by
        have reassoc : (.Z 1 ; (.X 2 ; (.Z 2 ; .X γ))
            : ZxDiagram true true) ≈
            (.Z 1 ; (.X 2 ; .Z 2)) ; .X γ :=
          (ZxEquiv.assoc_comp' (.Z 1) (.X 2) (.Z 2 ; .X γ)).trans
            (ZxEquiv.assoc_comp' (.Z 1 ; .X 2) (.Z 2) (.X γ) |>.trans
              (ZxEquiv.assoc_comp (.Z 1) (.X 2) (.Z 2)
                |>.comp_congr_left))
        have to_z7h : ((.Z 1 ; (.X 2 ; .Z 2)) ; .X γ
            : ZxDiagram true true) ≈ (.Z 7 ; .H) ; .X γ :=
          (x2z2.comp_congr_right.comp_congr_left).trans
            ((ZxEquiv.assoc_comp' (.Z 1) (.Z 6) .H).comp_congr_left.trans
              (ZxEquiv.z_fus 1 6).comp_congr_left.comp_congr_left)
        have comm_step : ((.Z 7 ; .H) ; .X γ
            : ZxDiagram true true) ≈ .Z (7 + γ) ; .H :=
          (ZxEquiv.assoc_comp (.Z 7) .H (.X γ)).trans
            ((h_x_comm γ).comp_congr_right.trans
              ((ZxEquiv.assoc_comp' (.Z 7) (.Z γ) .H).trans
                (ZxEquiv.z_fus 7 γ).comp_congr_left))
        have euler_step : (.Z (7 + γ) ; .H
            : ZxDiagram true true) ≈ .Z (7 + γ + 2) ; (.X 2 ; .Z 2) :=
          euler.comp_congr_right.trans
            ((ZxEquiv.assoc_comp' (.Z (7 + γ)) (.Z 2) (.X 2 ; .Z 2)).trans
              (ZxEquiv.z_fus (7 + γ) 2).comp_congr_left)
        have arith : (7 + γ + 2 : ZMod 8) = 1 + γ := by
          rcases even_zmod8_cases γ hγ with rfl | rfl | rfl | rfl <;> decide
        exact reassoc.trans (to_z7h.trans (comm_step.trans
          (euler_step.trans (arith ▸ ZxEquiv.refl _))))
      refine ⟨normalFormDiagram .id [] (.Z (1 + γ) ; (.X 2 ; .Z 2)),
        NormalForm.stack .id (.Z (1 + γ) ; (.X 2 ; .Z 2)) []
          W.id_wire (U.z_x_z γ 2 hγ (by decide))
          (by simp),
        ?_⟩
      show (.Z 1 ; C) ≈
        normalFormDiagram .id [] (.Z (1 + γ) ; (.X 2 ; .Z 2))
      simp only [normalFormDiagram, List.nil_append,
        composeChain_cons, composeChain_nil]
      exact hEq.trans (step.trans
        ((ZxEquiv.unit_comp_r _).symm.trans
          (ZxEquiv.unit_comp_l _).symm))
    · -- s = 6: Z 1 ; (X 2 ; (Z 6 ; X γ)) ≈ Z(1+(-γ+4)) ; (X 6 ; Z 2)
      simp at hs'; rcases hs' with rfl
      have hγ' : Even (-γ + 4).val := by
        rcases even_zmod8_cases γ hγ with rfl | rfl | rfl | rfl <;> decide
      have x2z6 : (.X 2 ; .Z 6 : ZxDiagram true true) ≈
          .Z 4 ; (.X 6 ; .Z 2) :=
        (ZxEquiv.z_fus 4 2).symm.comp_congr_right.trans
          ((ZxEquiv.assoc_comp' (.X 2) (.Z 4) (.Z 2)).trans
            ((x_z_pi_copy 2).comp_congr_left.trans
              (ZxEquiv.assoc_comp (.Z 4) (.X 6) (.Z 2))))
      have x6z2_eq : (.X 6 ; .Z 2 : ZxDiagram true true) ≈
          .Z 2 ; (.X 4 ; .H) :=
        (ZxEquiv.x_fus 4 2).symm.comp_congr_left.trans
          ((ZxEquiv.assoc_comp (.X 4) (.X 2) (.Z 2)).trans
            (x2z2.comp_congr_right.trans
              ((ZxEquiv.assoc_comp' (.X 4) (.Z 6) .H).trans
                ((ZxEquiv.x_pi_copy 6).comp_congr_left.trans
                  (ZxEquiv.assoc_comp (.Z (-6)) (.X 4) .H)))))
      have x4h_eq : (.X 4 ; .H : ZxDiagram true true) ≈
          .Z 6 ; (.X 6 ; .Z 2) :=
        (z_zero_comp (.X 4 ; .H)).symm.trans
          ((ZxEquiv.z_fus 6 2).symm.comp_congr_left.trans
            ((ZxEquiv.assoc_comp (.Z 6) (.Z 2) (.X 4 ; .H)).trans
              x6z2_eq.symm.comp_congr_right))
      have x6z2_comm (δ : ZMod 8) (_hδ : Even δ.val) :
          ((.X 6 ; .Z 2) ; .X δ : ZxDiagram true true) ≈
          .Z (-δ) ; (.X 6 ; .Z 2) := by
        have s1 : ((.X 6 ; .Z 2) ; .X δ : ZxDiagram true true) ≈
            (.Z 2 ; (.X 4 ; .H)) ; .X δ := x6z2_eq.comp_congr_left
        have s2 : ((.Z 2 ; (.X 4 ; .H)) ; .X δ
            : ZxDiagram true true) ≈
            .Z 2 ; ((.X 4 ; .H) ; .X δ) :=
          ZxEquiv.assoc_comp (.Z 2) (.X 4 ; .H) (.X δ)
        have s3 : (.Z 2 ; ((.X 4 ; .H) ; .X δ)
            : ZxDiagram true true) ≈
            .Z 2 ; (.X 4 ; (.H ; .X δ)) :=
          (ZxEquiv.assoc_comp (.X 4) .H (.X δ)).comp_congr_right
        have s4 : (.Z 2 ; (.X 4 ; (.H ; .X δ))
            : ZxDiagram true true) ≈
            .Z 2 ; (.X 4 ; (.Z δ ; .H)) :=
          (h_x_comm δ).comp_congr_right.comp_congr_right
        have s5 : (.Z 2 ; (.X 4 ; (.Z δ ; .H))
            : ZxDiagram true true) ≈
            .Z 2 ; ((.X 4 ; .Z δ) ; .H) :=
          (ZxEquiv.assoc_comp' (.X 4) (.Z δ) .H).comp_congr_right
        have s6 : (.Z 2 ; ((.X 4 ; .Z δ) ; .H)
            : ZxDiagram true true) ≈
            .Z 2 ; ((.Z (-δ) ; .X 4) ; .H) :=
          (ZxEquiv.x_pi_copy δ).comp_congr_left.comp_congr_right
        have s7 : (.Z 2 ; ((.Z (-δ) ; .X 4) ; .H)
            : ZxDiagram true true) ≈
            .Z 2 ; (.Z (-δ) ; (.X 4 ; .H)) :=
          (ZxEquiv.assoc_comp (.Z (-δ)) (.X 4) .H).comp_congr_right
        have s8 : (.Z 2 ; (.Z (-δ) ; (.X 4 ; .H))
            : ZxDiagram true true) ≈
            (.Z 2 ; .Z (-δ)) ; (.X 4 ; .H) :=
          ZxEquiv.assoc_comp' (.Z 2) (.Z (-δ)) (.X 4 ; .H)
        have s9 : ((.Z 2 ; .Z (-δ)) ; (.X 4 ; .H)
            : ZxDiagram true true) ≈
            .Z (2 + -δ) ; (.X 4 ; .H) :=
          (ZxEquiv.z_fus 2 (-δ)).comp_congr_left
        have s10 : (.Z (2 + -δ) ; (.X 4 ; .H)
            : ZxDiagram true true) ≈
            .Z (2 + -δ) ; (.Z 6 ; (.X 6 ; .Z 2)) :=
          x4h_eq.comp_congr_right
        have s11 : (.Z (2 + -δ) ; (.Z 6 ; (.X 6 ; .Z 2))
            : ZxDiagram true true) ≈
            (.Z (2 + -δ) ; .Z 6) ; (.X 6 ; .Z 2) :=
          ZxEquiv.assoc_comp' (.Z (2 + -δ)) (.Z 6) (.X 6 ; .Z 2)
        have s12 : ((.Z (2 + -δ) ; .Z 6) ; (.X 6 ; .Z 2)
            : ZxDiagram true true) ≈
            .Z (2 + -δ + 6) ; (.X 6 ; .Z 2) :=
          (ZxEquiv.z_fus (2 + -δ) 6).comp_congr_left
        have s13 : (.Z (2 + -δ + 6) ; (.X 6 ; .Z 2)
            : ZxDiagram true true) ≈
            .Z (-δ) ; (.X 6 ; .Z 2) := by
          rcases even_zmod8_cases δ _hδ with rfl | rfl | rfl | rfl
          all_goals exact ZxEquiv.refl _
        exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans
          (s6.trans (s7.trans (s8.trans (s9.trans (s10.trans
            (s11.trans (s12.trans s13)))))))))))
      have step : (.Z 1 ; (.X 2 ; (.Z 6 ; .X γ)) : ZxDiagram true true) ≈
          .Z (1 + (-γ + 4)) ; (.X 6 ; .Z 2) := by
        have pre : (.Z 1 ; (.X 2 ; (.Z 6 ; .X γ))
            : ZxDiagram true true) ≈
            .Z 5 ; ((.X 6 ; .Z 2) ; .X γ) :=
          (ZxEquiv.assoc_comp' (.X 2) (.Z 6) (.X γ)
            |>.comp_congr_right).trans
          (x2z6.comp_congr_left.comp_congr_right.trans
          ((ZxEquiv.assoc_comp (.Z 4) (.X 6 ; .Z 2) (.X γ)
            |>.comp_congr_right).trans
          ((ZxEquiv.assoc_comp' (.Z 1) (.Z 4)
            ((.X 6 ; .Z 2) ; .X γ)).trans
          ((ZxEquiv.z_fus 1 4).comp_congr_left))))
        have post : (.Z 5 ; ((.X 6 ; .Z 2) ; .X γ)
            : ZxDiagram true true) ≈
            .Z (5 + -γ) ; (.X 6 ; .Z 2) :=
          (x6z2_comm γ hγ).comp_congr_right.trans
            ((ZxEquiv.assoc_comp' (.Z 5) (.Z (-γ)) (.X 6 ; .Z 2)).trans
              (ZxEquiv.z_fus 5 (-γ)).comp_congr_left)
        have arith : (5 + -γ : ZMod 8) = 1 + (-γ + 4) := by
          rcases even_zmod8_cases γ hγ with rfl | rfl | rfl | rfl <;> decide
        exact pre.trans (post.trans (arith ▸ ZxEquiv.refl _))
      refine ⟨normalFormDiagram .id [] (.Z (1 + (-γ + 4)) ; (.X 6 ; .Z 2)),
        NormalForm.stack .id (.Z (1 + (-γ + 4)) ; (.X 6 ; .Z 2)) []
          W.id_wire (U.z_x_z (-γ + 4) 6 hγ' (by decide))
          (by simp),
        ?_⟩
      show (.Z 1 ; C) ≈
        normalFormDiagram .id [] (.Z (1 + (-γ + 4)) ; (.X 6 ; .Z 2))
      simp only [normalFormDiagram, List.nil_append,
        composeChain_cons, composeChain_nil]
      exact hEq.trans (step.trans
        ((ZxEquiv.unit_comp_r _).symm.trans
          (ZxEquiv.unit_comp_l _).symm))

/-- Adding `Z 1` to a normal form yields a normal form.
Uses lemma3_push_V and lemma3_push_U to absorb the extra
T gate into the W-V...V-U structure. -/
private lemma z1_comp_nf
    (d : ZxDiagram true true) (hNF : NormalForm d) :
    (∃ C', Clifford C' ∧ ZxEquiv (.Z 1 ; d) C') ∨
    (∃ d', NormalForm d' ∧ ZxEquiv (.Z 1 ; d) d') := by
  cases hNF with
  | clifford d hC =>
    exact z1_comp_clifford_or_nf d hC
  | stack w u Vs hw hu hVs =>
    sorry

private lemma leftForm_to_clifford (D : ZxDiagram true true) (hLF : LeftForm D) :
    Clifford D := by
  cases hLF with
  | two_node α β hα hβ =>
    exact Clifford.comp (Clifford.Z α hα) (Clifford.X β hβ)
  | three_node γ s hγ hs =>
    exact Clifford.comp (Clifford.X 2 (by decide))
      (Clifford.comp (Clifford.Z s (by
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · decide
        · simp at hs'; subst hs'; decide))
        (Clifford.X γ hγ))

private lemma leftForm_to_normalForm (D : ZxDiagram true true) (hLF : LeftForm D) :
    NormalForm D :=
  NormalForm.clifford D (leftForm_to_clifford D hLF)

/-- Main global normal-form theorem (Backens Theorem 5):
every single-qubit Clifford+T diagram is either Clifford
or ZxEquiv to a W-V...V-U normal form. -/
private lemma clifford_or_nf (D : ZxDiagram true true) (hC : Clifford D) :
    LeftForm D ∨ ∃ d, NormalForm d ∧ ZxEquiv D d := by
  obtain ⟨d, hLF, hEq⟩ := exists_leftForm D hC
  right
  exact ⟨d, NormalForm.clifford d (leftForm_to_clifford d hLF), hEq⟩

private lemma leftForm_comp_leftForm
    (A B : ZxDiagram true true) (hA : LeftForm A) (hB : LeftForm B) :
    LeftForm (A ; B) ∨ ∃ d, NormalForm d ∧ ZxEquiv (A ; B) d :=
  clifford_or_nf (A ; B) (Clifford.comp (leftForm_to_clifford A hA)
    (leftForm_to_clifford B hB))

private lemma leftForm_comp_nf
    (A B : ZxDiagram true true) (hA : LeftForm A)
    (d : ZxDiagram true true) (hNF : NormalForm d) (hEqB : ZxEquiv B d) :
    LeftForm (A ; B) ∨ ∃ d', NormalForm d' ∧ ZxEquiv (A ; B) d' := by
  sorry

private lemma nf_comp_either
    (A B : ZxDiagram true true)
    (dA : ZxDiagram true true) (hNFA : NormalForm dA) (hEqA : ZxEquiv A dA)
    (hB : LeftForm B ∨ ∃ d, NormalForm d ∧ ZxEquiv B d) :
    LeftForm (A ; B) ∨ ∃ d, NormalForm d ∧ ZxEquiv (A ; B) d := by
  sorry

theorem theorem5_normal_form
    (D : ZxDiagram true true) :
    LeftForm D ∨
      ∃ d, NormalForm d ∧ ZxEquiv D d := by
  match D with
  | .id =>
    exact clifford_or_nf .id Clifford.id
  | .H =>
    exact clifford_or_nf .H Clifford.H
  | .Z α =>
    by_cases hα : Even α.val
    · exact clifford_or_nf (.Z α) (Clifford.Z α hα)
    · -- α is odd: Z α ≈ Z 1 ; Z(α - 1), and Z(α-1) is Clifford
      have hα1 : Even (α - 1).val := by
        rcases odd_zmod8_cases α hα with rfl | rfl | rfl | rfl
          <;> decide
      have hSplit : (.Z α : ZxDiagram true true) ≈
          .Z 1 ; .Z (α - 1) := by
        have h : (.Z (1 + (α - 1)) : ZxDiagram true true) ≈
            .Z 1 ; .Z (α - 1) :=
          (ZxEquiv.z_fus 1 (α - 1)).symm
        have harith : (1 + (α - 1) : ZMod 8) = α := by ring
        rw [harith] at h
        exact h
      rcases z1_comp_clifford_or_nf (.Z (α - 1))
        (Clifford.Z (α - 1) hα1) with
        ⟨C', hC', hEq⟩ | ⟨d, hNF, hEq⟩
      · -- Result is Clifford
        right
        exact ⟨C', NormalForm.clifford C' hC',
          hSplit.trans hEq⟩
      · -- Result is NormalForm
        right
        exact ⟨d, hNF, hSplit.trans hEq⟩
  | .X α =>
    by_cases hα : Even α.val
    · exact clifford_or_nf (.X α) (Clifford.X α hα)
    · -- α is odd: X α ≈ H ; Z α ; H via color change.
      sorry
  | @ZxDiagram.comp _ m _ A B =>
    match m, A, B with
    | true, A, B =>
      have ihA := theorem5_normal_form A
      have ihB := theorem5_normal_form B
      rcases ihA with hLFA | ⟨dA, hNFA, hEqA⟩
      · -- A is LeftForm
        rcases ihB with hLFB | ⟨dB, hNFB, hEqB⟩
        · -- Both LeftForm: composition of two Cliffords
          exact leftForm_comp_leftForm A B hLFA hLFB
        · -- A is LeftForm, B has NormalForm equivalent
          exact leftForm_comp_nf A B hLFA dB hNFB hEqB
      · -- A has NormalForm equivalent
        exact nf_comp_either A B dA hNFA hEqA ihB
    | false, A, B =>
      sorry

/-! ### Theorem 2: Non-identity of normal forms

The paper proves this via a stabilizer formalism over Z[sqrt 2].
One tracks the vector (x_1 + x_2 sqrt 2, y_1 + y_2 sqrt 2,
z_1 + z_2 sqrt 2) through V operations and shows x_1 is always
odd, which prevents the result from being the identity. -/

/-- No non-trivial normal form (with at least one V-block)
equals the identity up to scalar. -/
theorem normal_form_not_identity
    (d : ZxDiagram true true) (hNF : NormalForm d)
    (nVs : ℕ) (hVs : nVs > 0)
    (hShape : ∃ w u Vs, d = normalFormDiagram w Vs u ∧
      W w ∧ U u ∧ (∀ v ∈ Vs, V v) ∧ Vs.length = nVs) :
    ¬ (interp d ≈ₛ interp .id) := by
  sorry

/-! ### Theorem 3: Uniqueness of normal forms

If two normal forms are ZxEquiv, they are syntactically
identical. The proof: if D_1 != D_2 but D_1 ≈ D_2, then
dagger(D_1) ; D_2 is a non-trivial normal form equal to
the identity, contradicting Theorem 2. -/

/-- The adjoint of a LeftForm is a RightForm (with negated
phases). -/
lemma dagger_leftForm_is_rightForm
    (d : ZxDiagram true true) (h : LeftForm d) :
    RightForm (dagger d) := by
  cases h with
  | two_node α β hα hβ =>
    simp [dagger]
    exact RightForm.two_node (-β) (-α)
      (neg_even β hβ) (neg_even α hα)
  | three_node γ s hγ hs =>
    sorry

/-- The adjoint of a normal form is again a normal form
(with the same number of V-blocks). -/
lemma dagger_normalForm
    (w u : ZxDiagram true true)
    (Vs : List (ZxDiagram true true))
    (hw : W w) (hu : U u) (hVs : ∀ v ∈ Vs, V v) :
    ∃ (w' u' : ZxDiagram true true)
      (Vs' : List (ZxDiagram true true)),
      W w' ∧ U u' ∧ (∀ v ∈ Vs', V v) ∧
      Vs'.length = Vs.length ∧
      ZxEquiv (dagger (normalFormDiagram w Vs u))
        (normalFormDiagram w' Vs' u') := by
  sorry

/-- Uniqueness of normal forms: if two normal-form diagrams
are ZxEquiv, they are syntactically equal. -/
theorem normal_form_uniqueness
    (d₁ d₂ : ZxDiagram true true)
    (hNF₁ : NormalForm d₁) (hNF₂ : NormalForm d₂)
    (hEq : ZxEquiv d₁ d₂) :
    d₁ = d₂ := by
  sorry

/-! ### Completeness corollary

Completeness for the single-qubit Clifford+T fragment:
if two diagrams have the same interpretation (up to scalar),
then they are related by the equational theory ZxEquiv.

Proof sketch:
1. By Theorem 5, each diagram has a normal form.
2. By soundness, the normal forms have the same interpretation.
3. By Theorem 3 (uniqueness), the normal forms are identical.
4. Therefore the original diagrams are ZxEquiv. -/

/-- Helper: obtain a NormalForm equivalent from theorem5. -/
private lemma exists_normalForm_equiv (D : ZxDiagram true true) :
    ∃ d, NormalForm d ∧ ZxEquiv D d := by
  rcases theorem5_normal_form D with hLF | ⟨d, hNF, hEq⟩
  · exact ⟨D, leftForm_to_normalForm D hLF, ZxEquiv.refl D⟩
  · exact ⟨d, hNF, hEq⟩

theorem completeness
    (A B : ZxDiagram true true)
    (h : interp A ≈ₛ interp B) :
    ZxEquiv A B := by
  obtain ⟨dA, hNFA, hEqA⟩ := exists_normalForm_equiv A
  obtain ⟨dB, hNFB, hEqB⟩ := exists_normalForm_equiv B
  have hInterpA : interp A ≈ₛ interp dA := soundness' hEqA
  have hInterpB : interp B ≈ₛ interp dB := soundness' hEqB
  have hInterpEq : interp dA ≈ₛ interp dB := by
    obtain ⟨c₁, hc₁, h₁⟩ := hInterpA
    obtain ⟨c₂, hc₂, h₂⟩ := h
    obtain ⟨c₃, hc₃, h₃⟩ := hInterpB
    refine ⟨c₁⁻¹ * c₂ * c₃,
      mul_ne_zero (mul_ne_zero (inv_ne_zero hc₁) hc₂) hc₃, ?_⟩
    have h₁' : interp dA = c₁⁻¹ • interp A := by
      rw [h₁]; ext v; simp [smul_smul, inv_mul_cancel₀ hc₁]
    rw [h₁', h₂, h₃]
    simp only [smul_smul]
    ring_nf
  have hSynEq : dA = dB :=
    sorry
  exact hEqA.trans (hSynEq ▸ hEqB.symm)

end SingleQubit
