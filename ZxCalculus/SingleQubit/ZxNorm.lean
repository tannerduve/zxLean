/-
Copyright (c) 2026 Tanner Duve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tanner Duve
-/

import ZxCalculus.SingleQubit.RewriteTerm
import Lean.Elab.Tactic

/-!
# ZX-calculus normalization tactic

`zx_norm` proves `ZxEquiv` goals by repeatedly applying rewrite
rules: fusion, identity elimination, π-copy, H;H cancellation,
reassociation, and congruence into subterms.

Also provides derived rewrite lemmas and a `Trans` instance.
-/

open SingleQubit

namespace ZxEquiv

/-! ### Trans instance -/

instance instTrans {n m : Bool} :
    Trans (@ZxEquiv n m) (@ZxEquiv n m) (@ZxEquiv n m) where
  trans := ZxEquiv.trans

/-! ### Derived rewrite lemmas -/

theorem x_comp_z4 (β : ZMod 8) :
    (.X β ; .Z 4 : ZxDiagram true true) ≈ .Z 4 ; .X (-β) := by
  have h := symm (z_pi_copy (-β))
  simp only [neg_neg] at h; exact h

theorem z_comp_x4 (α : ZMod 8) :
    (.Z α ; .X 4 : ZxDiagram true true) ≈ .X 4 ; .Z (-α) := by
  have h := symm (x_pi_copy (-α))
  simp only [neg_neg] at h; exact h

theorem h_comp_z (α : ZMod 8) :
    (.H ; .Z α : ZxDiagram true true) ≈ .X α ; .H :=
  trans (symm (unit_comp_r _))
    (trans (comp_congr_right (symm h_involutive))
      (trans (assoc_comp' _ _ _)
        (comp_congr_left (color_change_z α))))

theorem h_comp_x (α : ZMod 8) :
    (.H ; .X α : ZxDiagram true true) ≈ .Z α ; .H :=
  trans (symm (unit_comp_r _))
    (trans (comp_congr_right (symm h_involutive))
      (trans (assoc_comp' _ _ _)
        (comp_congr_left (color_change_x α))))

theorem z_comp_h (α : ZMod 8) :
    (.Z α ; .H : ZxDiagram true true) ≈ .H ; .X α :=
  trans (symm (unit_comp_l _))
    (trans (comp_congr_left (symm h_involutive))
      (trans (assoc_comp _ _ _)
        (comp_congr_right
          (trans (assoc_comp' _ _ _)
            (color_change_z α)))))

theorem x_comp_h (α : ZMod 8) :
    (.X α ; .H : ZxDiagram true true) ≈ .H ; .Z α :=
  trans (symm (unit_comp_l _))
    (trans (comp_congr_left (symm h_involutive))
      (trans (assoc_comp _ _ _)
        (comp_congr_right
          (trans (assoc_comp' _ _ _)
            (color_change_x α)))))

end ZxEquiv

/-! ### zx_norm tactic -/

open Lean Elab Tactic in
/-- `zx_norm` proves `ZxEquiv` goals by saturating with rewrite
rules. It handles fusion, identity elimination, π-copy, H;H
cancellation, associativity, and congruence into subterms.

Set `maxRecDepth` higher if the default is too shallow. -/
elab "zx_norm" : tactic => do
  for _ in List.range 80 do
    let goals ← getGoals
    if goals.isEmpty then return
    let rules ← `(tactic| first
      | exact ZxEquiv.refl _
      | apply ZxEquiv.trans (ZxEquiv.z_fus _ _)
      | apply ZxEquiv.trans (ZxEquiv.x_fus _ _)
      | apply ZxEquiv.trans ZxEquiv.z_id
      | apply ZxEquiv.trans ZxEquiv.x_id
      | apply ZxEquiv.trans (ZxEquiv.unit_comp_l _)
      | apply ZxEquiv.trans (ZxEquiv.unit_comp_r _)
      | apply ZxEquiv.trans ZxEquiv.h_involutive
      | apply ZxEquiv.trans (ZxEquiv.z_pi_copy _)
      | apply ZxEquiv.trans (ZxEquiv.x_pi_copy _)
      | apply ZxEquiv.trans (ZxEquiv.x_comp_z4 _)
      | apply ZxEquiv.trans (ZxEquiv.z_comp_x4 _)
      | apply ZxEquiv.trans (ZxEquiv.color_change_z _)
      | apply ZxEquiv.trans (ZxEquiv.color_change_x _)
      | apply ZxEquiv.trans (ZxEquiv.h_comp_z _)
      | apply ZxEquiv.trans (ZxEquiv.h_comp_x _)
      | apply ZxEquiv.trans (ZxEquiv.z_comp_h _)
      | apply ZxEquiv.trans (ZxEquiv.x_comp_h _)
      | apply ZxEquiv.trans ZxEquiv.euler_decomp
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_left (ZxEquiv.z_fus _ _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_left (ZxEquiv.x_fus _ _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_left ZxEquiv.z_id)
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_left ZxEquiv.x_id)
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_left
            (ZxEquiv.unit_comp_l _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_left
            (ZxEquiv.unit_comp_r _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_left
            ZxEquiv.h_involutive)
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_left
            (ZxEquiv.color_change_z _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_left
            (ZxEquiv.color_change_x _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.z_fus _ _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.x_fus _ _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right ZxEquiv.z_id)
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right ZxEquiv.x_id)
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.unit_comp_l _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.unit_comp_r _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            ZxEquiv.h_involutive)
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.color_change_z _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.color_change_x _))
      | apply ZxEquiv.trans
          (ZxEquiv.symm (ZxEquiv.assoc_comp _ _ _))
      | apply ZxEquiv.trans
          (ZxEquiv.assoc_comp _ _ _)
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_left
            (ZxEquiv.assoc_comp _ _ _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_left
            (ZxEquiv.symm
              (ZxEquiv.assoc_comp _ _ _)))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.assoc_comp _ _ _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.symm
              (ZxEquiv.assoc_comp _ _ _)))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_left
            (ZxEquiv.z_pi_copy _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_left
            (ZxEquiv.x_pi_copy _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_left
            (ZxEquiv.x_comp_z4 _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_left
            (ZxEquiv.z_comp_x4 _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.z_pi_copy _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.x_pi_copy _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.x_comp_z4 _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.z_comp_x4 _))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.comp_congr_right
              (ZxEquiv.z_fus _ _)))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.comp_congr_right
              (ZxEquiv.x_fus _ _)))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.comp_congr_right ZxEquiv.z_id))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.comp_congr_right ZxEquiv.x_id))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.comp_congr_right
              (ZxEquiv.unit_comp_r _)))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.comp_congr_left
              (ZxEquiv.z_fus _ _)))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.comp_congr_left
              (ZxEquiv.x_fus _ _)))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.comp_congr_left ZxEquiv.z_id))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.comp_congr_left ZxEquiv.x_id))
      | apply ZxEquiv.trans
          (ZxEquiv.comp_congr_right
            (ZxEquiv.comp_congr_left
              (ZxEquiv.unit_comp_l _))))
    try evalTactic rules
    catch _ => return
