/-
Copyright (c) 2026 Tanner Duve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tanner Duve
-/

import ZxCalculus.MultiQubit.RewriteTerm
import ZxCalculus.MultiQubit.RewriteLemmas

set_option autoImplicit true

/-!
# Spider Fusion Simplification

A verified rewriting strategy for ZX diagrams. Applies spider fusion,
Hadamard cancellation, and identity spider elimination in a single
bottom-up pass.

## Main definitions

- `ZxTerm.spiderFuse`: simplify a ZX term, returning the result with
  a `ZxEquiv` proof.

## Rewrites applied

1. Z-spider fusion: `Z α n m ; Z β m k ↦ Z (α + β) n k`
2. X-spider fusion: `X α n m ; X β m k ↦ X (α + β) n k`
3. Hadamard cancellation: `H ; H ↦ id`
4. Identity elimination: `Z 0 1 1 ↦ id`, `X 0 1 1 ↦ id`
-/

open ZxTerm ZxEquiv

namespace ZxTerm

/-- Eliminate identity spiders: `Z 0 1 1 ↦ id` and `X 0 1 1 ↦ id`. -/
def simplifyGen (g : Generator n m) :
    { t : ZxTerm n m // ZxEquiv (gen g) t } :=
  match g with
  | .Z α 1 1 =>
    if h : α = 0 then ⟨id, by subst h; exact z_id⟩
    else ⟨gen (.Z α 1 1), refl _⟩
  | .X α 1 1 =>
    if h : α = 0 then ⟨id, by subst h; exact x_id⟩
    else ⟨gen (.X α 1 1), refl _⟩
  | g => ⟨gen g, refl _⟩

/-- Fuse two generators if they are same-color spiders or cancelling
Hadamards. The fused result undergoes identity elimination. -/
def tryFuseGens (g1 : Generator n k) (g2 : Generator k m) :
    { t : ZxTerm n m // ZxEquiv (gen g1 ; gen g2) t } :=
  match g1, g2 with
  | .Z α _ _, .Z β _ _ =>
    if hk : 0 < k then
      let ⟨t, ht⟩ := simplifyGen (.Z (α + β) _ _)
      ⟨t, trans (z_fus α β hk) ht⟩
    else ⟨gen g1 ; gen g2, refl _⟩
  | .X α _ _, .X β _ _ =>
    if hk : 0 < k then
      let ⟨t, ht⟩ := simplifyGen (.X (α + β) _ _)
      ⟨t, trans (x_fus α β hk) ht⟩
    else ⟨gen g1 ; gen g2, refl _⟩
  | .H, .H => ⟨id, hadamard_involutive⟩
  | g1, g2 => ⟨gen g1 ; gen g2, refl _⟩

/-- Smart sequential composition. Walks down composition spines to fuse
adjacent same-color generators via reassociation. -/
def smartComp (a : ZxTerm n k) (b : ZxTerm k m) :
    { t : ZxTerm n m // ZxEquiv (a ; b) t } :=
  match a, b with
  | .gen g1, .gen g2 => tryFuseGens g1 g2
  | .gen g1, .comp b1 b2 =>
    let ⟨fused, hf⟩ := smartComp (.gen g1) b1
    ⟨fused ; b2,
      trans (symm (assoc_comp (.gen g1) b1 b2))
        (seq_cong hf (refl b2))⟩
  | .gen g1, b => ⟨.gen g1 ; b, refl _⟩
  | .comp a1 a2, b =>
    let ⟨fused, hf⟩ := smartComp a2 b
    ⟨a1 ; fused,
      trans (assoc_comp a1 a2 b)
        (seq_cong (refl a1) hf)⟩
  | a, b => ⟨a ; b, refl _⟩
termination_by sizeOf a + sizeOf b

/-- Bottom-up spider fusion. Returns a simplified term with an
equivalence proof. -/
def spiderFuse (t : ZxTerm n m) :
    { t' : ZxTerm n m // ZxEquiv t t' } :=
  match t with
  | .gen g => simplifyGen g
  | .comp t1 t2 =>
    let ⟨s1, h1⟩ := spiderFuse t1
    let ⟨s2, h2⟩ := spiderFuse t2
    let ⟨fused, hf⟩ := smartComp s1 s2
    ⟨fused, trans (seq_cong h1 h2) hf⟩
  | .tens t1 t2 =>
    let ⟨s1, h1⟩ := spiderFuse t1
    let ⟨s2, h2⟩ := spiderFuse t2
    ⟨s1 ⊗' s2, tens_cong h1 h2⟩
  | .swap n m => ⟨.swap n m, refl _⟩

end ZxTerm
