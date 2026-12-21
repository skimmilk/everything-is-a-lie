/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.TwoRepGCohomology

/-!
# Finite Twisted `G`-Sets (`TwistedGSet G`), Transitive Rigidity, and Orbit Decomposition

Formalizes finite `G`-sets equipped with normalized action-groupoid `U(1)` 2-cocycles, which
provide the concrete categorical realization of `2Rep(G)`:
1. `TwistedGSet G` with Cartesian tensor product `prod` (`(X × Y, α · β)`), disjoint union
   `sigmaSum`, unit `unitObj`, and equivalence `Equiv`.
2. Direct conceptual proofs of associativity (`prod_assoc_equiv`), commutativity
   (`prod_comm_equiv`), unitality (`unit_prod_equiv`), and distributivity (`prod_sigmaSum_equiv`).
3. Stabilizer pairs `pointPair`, basepoint-shift invariance (`pointPair_smul_equiv`), induced
   transitive twisted `G`-sets `induced p` on `G ⧸ p.H`, transitive rigidity
   (`induced_pointPair_equiv_of_transitive`), and invariance under `OstrikEquiv`
   (`induced_equiv_of_ostrikEquiv`).
4. Orbit-multiplicity class `classOf : TwistedGSet G → (SimpleTwoRep G →₀ ℕ)`, full orbit
   decomposition (`equiv_orbit_sigmaSum`), and inner-conjugation triviality on `H²(G, U(1))`
   (`inner_conj_cohomologous`).
-/

namespace EverythingIsALie.GeneralizedSymmetries.TwoRepG

universe u

/-- A finite `G`-set `X` equipped with a normalized action-groupoid 2-cocycle `α`. -/
structure TwistedGSet (G : Type u) [Group G] where
  X : Type u
  finX : Fintype X
  act : MulAction G X
  α : G → G → X → ℂ
  unit : ∀ g₁ g₂ x, ‖α g₁ g₂ x‖ = 1
  norm_left : ∀ g x, α 1 g x = 1
  norm_right : ∀ g x, α g 1 x = 1
  cocycle : ∀ g₁ g₂ g₃ x,
    α g₁ g₂ (act.smul g₃ x) * α (g₁ * g₂) g₃ x = α g₁ (g₂ * g₃) x * α g₂ g₃ x

namespace TwistedGSet

variable {G : Type u} [Group G]

/-- Core 3-cocycle transport identity for action-groupoid 2-cocycles. -/
lemma cocycle_transport (T : TwistedGSet G) (x₀ : T.X) {g₁ g₂ s₀ s₁ s₂ h₁ h₂ : G}
    (hh₂ : T.act.smul h₂ x₀ = x₀) (heq₂ : g₂ * s₂ = s₁ * h₂) (heq₁ : g₁ * s₁ = s₀ * h₁) :
    T.α g₁ g₂ (T.act.smul s₂ x₀) =
      T.α h₁ h₂ x₀ *
        (T.α g₁ s₁ x₀ * star (T.α s₀ h₁ x₀)) *
        (T.α g₂ s₂ x₀ * star (T.α s₁ h₂ x₀)) *
        star (T.α (g₁ * g₂) s₂ x₀ * star (T.α s₀ (h₁ * h₂) x₀)) := by
  have c1 := T.cocycle g₁ g₂ s₂ x₀; rw [heq₂] at c1
  have c2 := T.cocycle g₁ s₁ h₂ x₀; rw [hh₂, heq₁] at c2
  have c3 := T.cocycle s₀ h₁ h₂ x₀; rw [hh₂] at c3
  have u1 := unit_mul_star (T.unit g₁ (s₁ * h₂) x₀); have u2 := unit_mul_star (T.unit (s₀ * h₁) h₂ x₀)
  have u3 := unit_mul_star (T.unit (g₁ * g₂) s₂ x₀); have u4 := unit_mul_star (T.unit s₀ h₁ x₀)
  have u5 := unit_mul_star (T.unit s₁ h₂ x₀)
  have hmul : (T.α g₁ g₂ (T.act.smul s₂ x₀) * T.α (g₁ * g₂) s₂ x₀) *
      (T.α g₁ (s₁ * h₂) x₀ * T.α s₁ h₂ x₀) * (T.α s₀ h₁ x₀ * T.α (s₀ * h₁) h₂ x₀) =
      (T.α g₁ (s₁ * h₂) x₀ * T.α g₂ s₂ x₀) * (T.α g₁ s₁ x₀ * T.α (s₀ * h₁) h₂ x₀) *
      (T.α s₀ (h₁ * h₂) x₀ * T.α h₁ h₂ x₀) := by rw [c1, c2, c3]
  have hcancel : T.α g₁ g₂ (T.act.smul s₂ x₀) * T.α (g₁ * g₂) s₂ x₀ * T.α s₀ h₁ x₀ * T.α s₁ h₂ x₀ =
      T.α h₁ h₂ x₀ * T.α s₀ (h₁ * h₂) x₀ * T.α g₁ s₁ x₀ * T.α g₂ s₂ x₀ := by
    have hstep := congrArg (· * star (T.α g₁ (s₁ * h₂) x₀) * star (T.α (s₀ * h₁) h₂ x₀)) hmul
    have hl : (T.α g₁ g₂ (T.act.smul s₂ x₀) * T.α (g₁ * g₂) s₂ x₀) *
        (T.α g₁ (s₁ * h₂) x₀ * T.α s₁ h₂ x₀) * (T.α s₀ h₁ x₀ * T.α (s₀ * h₁) h₂ x₀) *
        star (T.α g₁ (s₁ * h₂) x₀) * star (T.α (s₀ * h₁) h₂ x₀) =
        T.α g₁ g₂ (T.act.smul s₂ x₀) * T.α (g₁ * g₂) s₂ x₀ * T.α s₀ h₁ x₀ * T.α s₁ h₂ x₀ := by
      calc _ = (T.α g₁ g₂ (T.act.smul s₂ x₀) * T.α (g₁ * g₂) s₂ x₀ * T.α s₀ h₁ x₀ * T.α s₁ h₂ x₀) *
            (T.α g₁ (s₁ * h₂) x₀ * star (T.α g₁ (s₁ * h₂) x₀)) *
            (T.α (s₀ * h₁) h₂ x₀ * star (T.α (s₀ * h₁) h₂ x₀)) := by ring
        _ = _ := by rw [u1, u2]; ring
    have hr : (T.α g₁ (s₁ * h₂) x₀ * T.α g₂ s₂ x₀) * (T.α g₁ s₁ x₀ * T.α (s₀ * h₁) h₂ x₀) *
        (T.α s₀ (h₁ * h₂) x₀ * T.α h₁ h₂ x₀) *
        star (T.α g₁ (s₁ * h₂) x₀) * star (T.α (s₀ * h₁) h₂ x₀) =
        T.α h₁ h₂ x₀ * T.α s₀ (h₁ * h₂) x₀ * T.α g₁ s₁ x₀ * T.α g₂ s₂ x₀ := by
      calc _ = (T.α h₁ h₂ x₀ * T.α s₀ (h₁ * h₂) x₀ * T.α g₁ s₁ x₀ * T.α g₂ s₂ x₀) *
            (T.α g₁ (s₁ * h₂) x₀ * star (T.α g₁ (s₁ * h₂) x₀)) *
            (T.α (s₀ * h₁) h₂ x₀ * star (T.α (s₀ * h₁) h₂ x₀)) := by ring
        _ = _ := by rw [u1, u2]; ring
    exact hl.symm.trans (hstep.trans hr)
  have hfin := congrArg (· * star (T.α (g₁ * g₂) s₂ x₀) * star (T.α s₀ h₁ x₀) * star (T.α s₁ h₂ x₀)) hcancel
  simp only [star_mul, star_star]
  calc T.α g₁ g₂ (T.act.smul s₂ x₀)
      = T.α g₁ g₂ (T.act.smul s₂ x₀) * (T.α (g₁ * g₂) s₂ x₀ * star (T.α (g₁ * g₂) s₂ x₀)) *
          (T.α s₀ h₁ x₀ * star (T.α s₀ h₁ x₀)) * (T.α s₁ h₂ x₀ * star (T.α s₁ h₂ x₀)) := by rw [u3, u4, u5]; ring
    _ = (T.α g₁ g₂ (T.act.smul s₂ x₀) * T.α (g₁ * g₂) s₂ x₀ * T.α s₀ h₁ x₀ * T.α s₁ h₂ x₀) *
          star (T.α (g₁ * g₂) s₂ x₀) * star (T.α s₀ h₁ x₀) * star (T.α s₁ h₂ x₀) := by ring
    _ = (T.α h₁ h₂ x₀ * T.α s₀ (h₁ * h₂) x₀ * T.α g₁ s₁ x₀ * T.α g₂ s₂ x₀) *
          star (T.α (g₁ * g₂) s₂ x₀) * star (T.α s₀ h₁ x₀) * star (T.α s₁ h₂ x₀) := hfin
    _ = _ := by ring

/-- Equivalence of finite twisted `G`-sets. -/
def Equiv (T₁ T₂ : TwistedGSet G) : Prop :=
  ∃ (e : T₁.X ≃ T₂.X) (ε : G → T₁.X → ℂ),
    (∀ g x, e (T₁.act.smul g x) = T₂.act.smul g (e x)) ∧
    (∀ g x, ‖ε g x‖ = 1) ∧
    (∀ g₁ g₂ x, T₂.α g₁ g₂ (e x) =
      T₁.α g₁ g₂ x * ε g₁ (T₁.act.smul g₂ x) * ε g₂ x * star (ε (g₁ * g₂) x))

theorem equiv_refl (T : TwistedGSet G) : T.Equiv T :=
  ⟨_root_.Equiv.refl T.X, fun _ _ => 1, fun _ _ => rfl, fun _ _ => by simp, fun _ _ _ => by simp⟩

theorem equiv_symm {T₁ T₂ : TwistedGSet G} (h : T₁.Equiv T₂) : T₂.Equiv T₁ := by
  rcases h with ⟨e, ε, he, hε, hα⟩
  have he_symm : ∀ g y, e.symm (T₂.act.smul g y) = T₁.act.smul g (e.symm y) := fun g y =>
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  refine ⟨e.symm, fun g y => star (ε g (e.symm y)), he_symm, fun g y => by rw [norm_star, hε], fun g₁ g₂ y => ?_⟩
  have h0 := hα g₁ g₂ (e.symm y); rw [e.apply_symm_apply] at h0
  dsimp only; rw [he_symm g₂ y, h0, star_star]
  have u1 := unit_mul_star (hε g₁ (T₁.act.smul g₂ (e.symm y)))
  have u2 := unit_mul_star (hε g₂ (e.symm y)); have u3 := unit_mul_star (hε (g₁ * g₂) (e.symm y))
  calc T₁.α g₁ g₂ (e.symm y)
      = T₁.α g₁ g₂ (e.symm y) * (ε g₁ (T₁.act.smul g₂ (e.symm y)) * star (ε g₁ (T₁.act.smul g₂ (e.symm y)))) *
          (ε g₂ (e.symm y) * star (ε g₂ (e.symm y))) *
          (ε (g₁ * g₂) (e.symm y) * star (ε (g₁ * g₂) (e.symm y))) := by rw [u1, u2, u3]; ring
    _ = _ := by ring

theorem equiv_trans {T₁ T₂ T₃ : TwistedGSet G} (h₁₂ : T₁.Equiv T₂) (h₂₃ : T₂.Equiv T₃) :
    T₁.Equiv T₃ := by
  rcases h₁₂ with ⟨e₁, ε₁, he₁, hε₁, hα₁⟩; rcases h₂₃ with ⟨e₂, ε₂, he₂, hε₂, hα₂⟩
  refine ⟨e₁.trans e₂, fun g x => ε₁ g x * ε₂ g (e₁ x),
    fun g x => by simp [he₁, he₂], fun g x => by rw [norm_mul, hε₁, hε₂, mul_one], fun g₁ g₂ x => ?_⟩
  change T₃.α g₁ g₂ (e₂ (e₁ x)) = _
  dsimp only; rw [hα₂ g₁ g₂ (e₁ x), hα₁ g₁ g₂ x, he₁ g₂ x, star_mul]; ring

/-- Unit twisted `G`-set `(PUnit, 1)`. -/
def unitObj (G : Type u) [Group G] : TwistedGSet G where
  X := PUnit; finX := inferInstance
  act := { smul := fun _ _ => PUnit.unit, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  α := fun _ _ _ => 1; unit := fun _ _ _ => by simp
  norm_left := fun _ _ => rfl; norm_right := fun _ _ => rfl; cocycle := fun _ _ _ _ => by ring

/-- Tensor product of finite twisted `G`-sets: Cartesian product `(X₁ × X₂, α₁ · α₂)`. -/
def prod (T₁ T₂ : TwistedGSet G) : TwistedGSet G where
  X := T₁.X × T₂.X; finX := @instFintypeProd _ _ T₁.finX T₂.finX
  act :=
    { smul := fun g p => (T₁.act.smul g p.1, T₂.act.smul g p.2)
      one_smul := fun p => Prod.ext (T₁.act.one_smul p.1) (T₂.act.one_smul p.2)
      mul_smul := fun g₁ g₂ p => Prod.ext (T₁.act.mul_smul g₁ g₂ p.1) (T₂.act.mul_smul g₁ g₂ p.2) }
  α g₁ g₂ p := T₁.α g₁ g₂ p.1 * T₂.α g₁ g₂ p.2
  unit g₁ g₂ p := by rw [norm_mul, T₁.unit, T₂.unit, mul_one]
  norm_left g p := by rw [T₁.norm_left, T₂.norm_left, mul_one]
  norm_right g p := by rw [T₁.norm_right, T₂.norm_right, mul_one]
  cocycle g₁ g₂ g₃ p := by
    have c1 := T₁.cocycle g₁ g₂ g₃ p.1; have c2 := T₂.cocycle g₁ g₂ g₃ p.2
    change (T₁.α g₁ g₂ (T₁.act.smul g₃ p.1) * T₂.α g₁ g₂ (T₂.act.smul g₃ p.2)) *
        (T₁.α (g₁ * g₂) g₃ p.1 * T₂.α (g₁ * g₂) g₃ p.2) = _
    calc _ = (T₁.α g₁ g₂ (T₁.act.smul g₃ p.1) * T₁.α (g₁ * g₂) g₃ p.1) *
          (T₂.α g₁ g₂ (T₂.act.smul g₃ p.2) * T₂.α (g₁ * g₂) g₃ p.2) := by ring
      _ = (T₁.α g₁ (g₂ * g₃) p.1 * T₁.α g₂ g₃ p.1) * (T₂.α g₁ (g₂ * g₃) p.2 * T₂.α g₂ g₃ p.2) := by rw [c1, c2]
      _ = _ := by ring

/-- Indexed disjoint union `⨁_{i : ι} F i` of finite twisted `G`-sets. -/
def sigmaSum {ι : Type u} [Fintype ι] (F : ι → TwistedGSet G) : TwistedGSet G where
  X := Σ i : ι, (F i).X
  finX := by letI : ∀ i, Fintype (F i).X := fun i => (F i).finX; exact inferInstance
  act :=
    { smul := fun g p => ⟨p.1, (F p.1).act.smul g p.2⟩
      one_smul := fun p => Sigma.ext rfl (heq_of_eq ((F p.1).act.one_smul p.2))
      mul_smul := fun g₁ g₂ p => Sigma.ext rfl (heq_of_eq ((F p.1).act.mul_smul g₁ g₂ p.2)) }
  α g₁ g₂ p := (F p.1).α g₁ g₂ p.2; unit g₁ g₂ p := (F p.1).unit g₁ g₂ p.2
  norm_left g p := (F p.1).norm_left g p.2; norm_right g p := (F p.1).norm_right g p.2
  cocycle g₁ g₂ g₃ p := (F p.1).cocycle g₁ g₂ g₃ p.2

theorem prod_congr {T₁ T₁' T₂ T₂' : TwistedGSet G} (h₁ : T₁.Equiv T₁') (h₂ : T₂.Equiv T₂') :
    (T₁.prod T₂).Equiv (T₁'.prod T₂') := by
  rcases h₁ with ⟨e₁, ε₁, he₁, hε₁, hα₁⟩; rcases h₂ with ⟨e₂, ε₂, he₂, hε₂, hα₂⟩
  refine ⟨_root_.Equiv.prodCongr e₁ e₂, fun g p => ε₁ g p.1 * ε₂ g p.2,
    fun g p => Prod.ext (he₁ g p.1) (he₂ g p.2),
    fun g p => by rw [norm_mul, hε₁, hε₂, mul_one], fun g₁ g₂ p => ?_⟩
  change T₁'.α g₁ g₂ (e₁ p.1) * T₂'.α g₁ g₂ (e₂ p.2) =
    (T₁.α g₁ g₂ p.1 * T₂.α g₁ g₂ p.2) * (ε₁ g₁ (T₁.act.smul g₂ p.1) * ε₂ g₁ (T₂.act.smul g₂ p.2)) *
      (ε₁ g₂ p.1 * ε₂ g₂ p.2) * star (ε₁ (g₁ * g₂) p.1 * ε₂ (g₁ * g₂) p.2)
  rw [hα₁ g₁ g₂ p.1, hα₂ g₁ g₂ p.2, star_mul]; ring

theorem prod_assoc_equiv (T₁ T₂ T₃ : TwistedGSet G) :
    ((T₁.prod T₂).prod T₃).Equiv (T₁.prod (T₂.prod T₃)) :=
  ⟨_root_.Equiv.prodAssoc T₁.X T₂.X T₃.X, fun _ _ => 1, fun _ _ => rfl, fun _ _ => by simp,
   fun g₁ g₂ ⟨⟨x, y⟩, z⟩ => by
     change T₁.α g₁ g₂ x * (T₂.α g₁ g₂ y * T₃.α g₁ g₂ z) =
       (T₁.α g₁ g₂ x * T₂.α g₁ g₂ y) * T₃.α g₁ g₂ z * 1 * 1 * star 1
     simp only [mul_one, star_one]; ring⟩

theorem prod_comm_equiv (T₁ T₂ : TwistedGSet G) : (T₁.prod T₂).Equiv (T₂.prod T₁) :=
  ⟨_root_.Equiv.prodComm T₁.X T₂.X, fun _ _ => 1, fun _ _ => rfl, fun _ _ => by simp,
   fun g₁ g₂ ⟨x, y⟩ => by
     change T₂.α g₁ g₂ y * T₁.α g₁ g₂ x = T₁.α g₁ g₂ x * T₂.α g₁ g₂ y * 1 * 1 * star 1
     simp only [mul_one, star_one]; ring⟩

theorem unit_prod_equiv (T : TwistedGSet G) : ((unitObj G).prod T).Equiv T :=
  ⟨_root_.Equiv.punitProd T.X, fun _ _ => 1, fun _ _ => rfl, fun _ _ => by simp,
   fun g₁ g₂ ⟨_, x⟩ => by
     change T.α g₁ g₂ x = (1 * T.α g₁ g₂ x) * 1 * 1 * star 1
     simp only [one_mul, mul_one, star_one]⟩

theorem prod_sigmaSum_equiv {ι : Type u} [Fintype ι] (T : TwistedGSet G) (F : ι → TwistedGSet G) :
    (T.prod (sigmaSum F)).Equiv (sigmaSum fun i => T.prod (F i)) :=
  ⟨{ toFun := fun ⟨x, ⟨i, y⟩⟩ => ⟨i, (x, y)⟩, invFun := fun ⟨i, (x, y)⟩ => (x, ⟨i, y⟩)
     left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl, right_inv := fun ⟨_, (_, _)⟩ => rfl },
   fun _ _ => 1, fun _ _ => rfl, fun _ _ => by simp,
   fun g₁ g₂ ⟨x, ⟨i, y⟩⟩ => by
     change T.α g₁ g₂ x * (F i).α g₁ g₂ y = (T.α g₁ g₂ x * (F i).α g₁ g₂ y) * 1 * 1 * star 1
     simp only [mul_one, star_one]⟩

/-- Stabilizer subgroup and restricted 2-cocycle of a point `x ∈ T.X`. -/
def pointPair (T : TwistedGSet G) (x : T.X) : OstrikPair G where
  H := letI := T.act; MulAction.stabilizer G x
  ψ :=
    { val := fun a b => T.α a.1 b.1 x
      isCocycle :=
        { unit := fun a b => T.unit a.1 b.1 x
          norm_left := fun b => T.norm_left b.1 x
          norm_right := fun a => T.norm_right a.1 x
          cocycle := fun a b c => by
            have hc := T.cocycle a.1 b.1 c.1 x; rw [show T.act.smul c.1 x = x from c.2] at hc; exact hc } }

/-- Basepoint-shift invariance: `pointPair x` and `pointPair (g • x)` are `OstrikEquiv`. -/
theorem pointPair_smul_equiv (T : TwistedGSet G) (g : G) (x : T.X) :
    OstrikEquiv (T.pointPair x) (T.pointPair (T.act.smul g x)) := by
  let _ : MulAction G T.X := T.act
  have hH : conjSubgroup g (T.pointPair x).H = (T.pointPair (g • x)).H := by
    ext k; rw [mem_conjSubgroup_iff]
    change (g⁻¹ * k * g) • x = x ↔ k • (g • x) = g • x
    rw [mul_smul, mul_smul, inv_smul_eq_iff, ← mul_smul]
  refine ⟨g, hH, is2CohomologousMult_symm ⟨fun k => T.α k.1 g x * star (T.α g (g⁻¹ * k.1 * g) x),
    fun k => by simp only [norm_mul, norm_star, T.unit, mul_one], fun k₁ k₂ => ?_⟩⟩
  have hh₂ : T.act.smul (g⁻¹ * k₂.1 * g) x = x := mem_of_conjSubgroup_eq hH k₂.2
  have h12 : g⁻¹ * (k₁ * k₂).1 * g = (g⁻¹ * k₁.1 * g) * (g⁻¹ * k₂.1 * g) := by
    change g⁻¹ * (k₁.1 * k₂.1) * g = _; group
  have ht := T.cocycle_transport x hh₂ (by group : k₂.1 * g = g * (g⁻¹ * k₂.1 * g))
    (by group : k₁.1 * g = g * (g⁻¹ * k₁.1 * g))
  change T.α k₁.1 k₂.1 (T.act.smul g x) = T.α (g⁻¹ * k₁.1 * g) (g⁻¹ * k₂.1 * g) x *
    (T.α k₁.1 g x * star (T.α g (g⁻¹ * k₁.1 * g) x) * (T.α k₂.1 g x * star (T.α g (g⁻¹ * k₂.1 * g) x)) *
      star (T.α (k₁.1 * k₂.1) g x * star (T.α g (g⁻¹ * (k₁.1 * k₂.1) * g) x)))
  rw [show g⁻¹ * (k₁.1 * k₂.1) * g = (g⁻¹ * k₁.1 * g) * (g⁻¹ * k₂.1 * g) by group]
  simpa [mul_assoc] using ht

/-- Orbit quotient of a twisted `G`-set. -/
abbrev OrbitQuot (T : TwistedGSet G) : Type u :=
  Quotient (@MulAction.orbitRel G T.X _ T.act)

noncomputable instance instFintypeOrbitQuot (T : TwistedGSet G) : Fintype (OrbitQuot T) := by
  classical
  letI := T.finX
  letI : Setoid T.X := @MulAction.orbitRel G T.X _ T.act
  exact Quotient.fintype (@MulAction.orbitRel G T.X _ T.act)

def mkOrbit (T : TwistedGSet G) (x : T.X) : OrbitQuot T :=
  Quotient.mk (@MulAction.orbitRel G T.X _ T.act) x

theorem mkOrbit_smul (T : TwistedGSet G) (g : G) (x : T.X) :
    T.mkOrbit (T.act.smul g x) = T.mkOrbit x :=
  @Quotient.sound _ (@MulAction.orbitRel G T.X _ T.act) _ _ ⟨g, rfl⟩

/-- Well-defined `SimpleTwoRep G` class attached to each `G`-orbit of `T`. -/
def orbitSimple (T : TwistedGSet G) : OrbitQuot T → SimpleTwoRep G :=
  Quotient.lift (fun x => Quotient.mk (ostrikSetoid G) (T.pointPair x)) fun _ y ⟨g, h⟩ => by
    subst h; exact (Quotient.sound (T.pointPair_smul_equiv g y)).symm

/-- Canonical `TwistedGSet G` induced from an `OstrikPair G` on `G ⧸ p.H`. -/
noncomputable def induced [Fintype G] (p : OstrikPair G) : TwistedGSet G := by
  classical
  let q1 : G ⧸ p.H := ((1 : G) : G ⧸ p.H)
  let s : G ⧸ p.H → G := fun q => if q = q1 then 1 else Quotient.out q
  have hs_coe : ∀ q : G ⧸ p.H, (s q : G ⧸ p.H) = q := fun q => by
    by_cases h : q = q1
    · subst h; simp [s, q1]
    · simp only [s, h, ↓reduceIte]; exact Quotient.out_eq' q
  have hh_mem : ∀ (g : G) (q : G ⧸ p.H), (s (g • q))⁻¹ * g * s q ∈ p.H := fun g q => by
    have hq : ((s (g • q) : G) : G ⧸ p.H) = ((g * s q : G) : G ⧸ p.H) := by
      rw [hs_coe]; change g • q = g • (s q : G ⧸ p.H); rw [hs_coe]
    rw [QuotientGroup.eq] at hq; simpa [mul_assoc] using hq
  let h : G → G ⧸ p.H → p.H := fun g q => ⟨(s (g • q))⁻¹ * g * s q, hh_mem g q⟩
  have hh_one : ∀ q, h 1 q = 1 := fun q => Subtype.ext (by simp [h])
  have hh_mul : ∀ g₁ g₂ q, h g₁ (g₂ • q) * h g₂ q = h (g₁ * g₂) q := fun g₁ g₂ q =>
    Subtype.ext (by change ((s (g₁ • (g₂ • q)))⁻¹ * g₁ * s (g₂ • q)) * ((s (g₂ • q))⁻¹ * g₂ * s q) =
      (s ((g₁ * g₂) • q))⁻¹ * (g₁ * g₂) * s q; rw [mul_smul]; group)
  exact
    { X := G ⧸ p.H, finX := inferInstance, act := inferInstance
      α := fun g₁ g₂ q => p.ψ.val (h g₁ (g₂ • q)) (h g₂ q)
      unit := fun _ _ _ => p.ψ.isCocycle.unit _ _
      norm_left := fun _ _ => by rw [hh_one]; exact p.ψ.isCocycle.norm_left _
      norm_right := fun _ _ => by rw [hh_one]; exact p.ψ.isCocycle.norm_right _
      cocycle := fun g₁ g₂ g₃ q => by
        change p.ψ.val (h g₁ (g₂ • (g₃ • q))) (h g₂ (g₃ • q)) * p.ψ.val (h (g₁ * g₂) (g₃ • q)) (h g₃ q) =
          p.ψ.val (h g₁ ((g₂ * g₃) • q)) (h (g₂ * g₃) q) * p.ψ.val (h g₂ (g₃ • q)) (h g₃ q)
        rw [← hh_mul g₁ g₂ (g₃ • q), ← hh_mul g₂ g₃ q, ← mul_smul]; exact p.ψ.isCocycle.cocycle _ _ _ }

theorem induced_alpha_one [Fintype G] (p : OstrikPair G) (a b : p.H) :
    (induced p).α a.1 b.1 ((1 : G) : G ⧸ p.H) = p.ψ.val a b := by
  classical
  have hb1 : ((b.1 : G) : G ⧸ p.H) = ((1 : G) : G ⧸ p.H) := by
    rw [QuotientGroup.eq]; simp [p.H.inv_mem b.2]
  have hab1 : ((a.1 * b.1 : G) : G ⧸ p.H) = ((1 : G) : G ⧸ p.H) := by
    rw [QuotientGroup.eq]; simpa [mul_inv_rev] using p.H.mul_mem (p.H.inv_mem b.2) (p.H.inv_mem a.2)
  change p.ψ.val
    ⟨(if ((a.1 * (b.1 * 1) : G) : G ⧸ p.H) = ((1 : G) : G ⧸ p.H) then 1 else _)⁻¹ * a.1 *
      (if ((b.1 * 1 : G) : G ⧸ p.H) = ((1 : G) : G ⧸ p.H) then 1 else _), _⟩
    ⟨(if ((b.1 * 1 : G) : G ⧸ p.H) = ((1 : G) : G ⧸ p.H) then 1 else _)⁻¹ * b.1 *
      (if ((1 : G) : G ⧸ p.H) = ((1 : G) : G ⧸ p.H) then 1 else _), _⟩ = p.ψ.val a b
  simp only [mul_one, hab1, hb1, ↓reduceIte, inv_one, one_mul]

theorem induced_pointPair_one [Fintype G] (p : OstrikPair G) :
    OstrikEquiv ((induced p).pointPair ((1 : G) : G ⧸ p.H)) p := by
  have hH : ((induced p).pointPair ((1 : G) : G ⧸ p.H)).H = p.H := by
    ext g; change ((g * 1 : G) : G ⧸ p.H) = ((1 : G) : G ⧸ p.H) ↔ g ∈ p.H
    rw [mul_one, QuotientGroup.eq]; simp [p.H.inv_mem_iff]
  refine ⟨1, by ext x; rw [mem_conjSubgroup_iff, hH]; simp, fun _ => 1, fun _ => by simp, fun a b => ?_⟩
  change (induced p).α ((1 : G)⁻¹ * a.1 * 1) ((1 : G)⁻¹ * b.1 * 1) ((1 : G) : G ⧸ p.H) = _
  simp only [inv_one, one_mul, mul_one, coboundary2Mult, star_one]; exact induced_alpha_one p a b

/-- **Transitive Rigidity:** Every transitive twisted `G`-set is equivalent to `induced (pointPair x₀)`. -/
theorem induced_pointPair_equiv_of_transitive [Fintype G] (T : TwistedGSet G) (x₀ : T.X)
    (htrans : ∀ y : T.X, ∃ g : G, T.act.smul g x₀ = y) :
    (induced (T.pointPair x₀)).Equiv T := by
  classical
  let _ : MulAction G T.X := T.act; let H := (T.pointPair x₀).H
  let q1 : G ⧸ H := ((1 : G) : G ⧸ H)
  let s : G ⧸ H → G := fun q => if q = q1 then 1 else Quotient.out q
  have hs_coe : ∀ q : G ⧸ H, (s q : G ⧸ H) = q := fun q => by
    by_cases h : q = q1
    · subst h; simp [s, q1]
    · simp only [s, h, ↓reduceIte]; exact Quotient.out_eq' q
  have he_wd : ∀ a b : G, (a : G ⧸ H) = (b : G ⧸ H) → a • x₀ = b • x₀ := fun a b hab => by
    rw [QuotientGroup.eq] at hab
    calc a • x₀ = a • ((a⁻¹ * b) • x₀) := by rw [show (a⁻¹ * b) • x₀ = x₀ from hab]
      _ = b • x₀ := by rw [← mul_smul, mul_inv_cancel_left]
  let f : G ⧸ H → T.X := fun q => s q • x₀
  have hf_smul : ∀ (g : G) (q : G ⧸ H), f (g • q) = g • f q := fun g q => by
    change s (g • q) • x₀ = g • (s q • x₀)
    rw [← mul_smul]; apply he_wd; rw [hs_coe]; change g • q = g • (s q : G ⧸ H); rw [hs_coe]
  let e : G ⧸ H ≃ T.X := _root_.Equiv.ofBijective f
    ⟨fun q₁ q₂ h => by
      change s q₁ • x₀ = s q₂ • x₀ at h
      have hst : ((s q₁)⁻¹ * s q₂) • x₀ = x₀ := by rw [mul_smul, ← h, inv_smul_smul]
      rw [← hs_coe q₁, ← hs_coe q₂, QuotientGroup.eq]; exact hst,
     fun y => let ⟨g, hg⟩ := htrans y; ⟨(g : G ⧸ H), (he_wd _ g (hs_coe _)).trans hg⟩⟩
  have hh_mem : ∀ (g : G) (q : G ⧸ H), (s (g • q))⁻¹ * g * s q ∈ H := fun g q => by
    have hq : ((s (g • q) : G) : G ⧸ H) = ((g * s q : G) : G ⧸ H) := by
      rw [hs_coe]; change g • q = g • (s q : G ⧸ H); rw [hs_coe]
    rw [QuotientGroup.eq] at hq; simpa [mul_assoc] using hq
  let ε : G → G ⧸ H → ℂ := fun g q => T.α g (s q) x₀ * star (T.α (s (g • q)) ((s (g • q))⁻¹ * g * s q) x₀)
  refine ⟨e, ε, hf_smul, fun g q => by simp only [ε, norm_mul, norm_star, T.unit, mul_one], fun g₁ g₂ (q : G ⧸ H) => ?_⟩
  have h12 : (s ((g₁ * g₂) • q))⁻¹ * (g₁ * g₂) * s q =
      ((s (g₁ • (g₂ • q)))⁻¹ * g₁ * s (g₂ • q)) * ((s (g₂ • q))⁻¹ * g₂ * s q) := by rw [mul_smul]; group
  have ht := T.cocycle_transport x₀ (hh_mem g₂ q)
    (by group : g₂ * s q = s (g₂ • q) * ((s (g₂ • q))⁻¹ * g₂ * s q))
    (by group : g₁ * s (g₂ • q) = s (g₁ • (g₂ • q)) * ((s (g₁ • (g₂ • q)))⁻¹ * g₁ * s (g₂ • q)))
  change T.α g₁ g₂ (T.act.smul (s q) x₀) =
    T.α ((s (g₁ • (g₂ • q)))⁻¹ * g₁ * s (g₂ • q)) ((s (g₂ • q))⁻¹ * g₂ * s q) x₀ *
      ε g₁ (g₂ • q) * ε g₂ q * star (ε (g₁ * g₂) q)
  dsimp only [ε]; rw [h12, mul_smul]; exact ht

private lemma ostrikPair_eq {H₁ H₂ : Subgroup G} {ψ₁ : Cocycle2Mult H₁} {ψ₂ : Cocycle2Mult H₂}
    (hH : H₁ = H₂) (hψ : ∀ a b : H₁, ψ₁.val a b = ψ₂.val ⟨a.1, hH ▸ a.2⟩ ⟨b.1, hH ▸ b.2⟩) :
    (⟨H₁, ψ₁⟩ : OstrikPair G) = ⟨H₂, ψ₂⟩ := by
  subst hH; congr 1; ext a b; exact hψ a b

/-- Equivalent Ostrik pairs induce equivalent twisted `G`-sets. -/
theorem induced_equiv_of_ostrikEquiv [Fintype G] {p₁ p₂ : OstrikPair G} (h : OstrikEquiv p₁ p₂) :
    (induced p₁).Equiv (induced p₂) := by
  classical
  rcases h with ⟨g, hH, ε, hε, heq⟩
  let T₂ := induced p₂; let q₀ : T₂.X := ((g⁻¹ : G) : G ⧸ p₂.H)
  have hrig : (induced (T₂.pointPair q₀)).Equiv T₂ :=
    induced_pointPair_equiv_of_transitive T₂ q₀ fun y => Quotient.inductionOn' y fun a =>
      ⟨a * g, by change ((a * g * g⁻¹ : G) : G ⧸ p₂.H) = ((a : G) : G ⧸ p₂.H); simp⟩
  have hsub : (T₂.pointPair q₀).H = p₁.H := by
    ext k; change ((k * g⁻¹ : G) : G ⧸ p₂.H) = ((g⁻¹ : G) : G ⧸ p₂.H) ↔ k ∈ p₁.H
    rw [QuotientGroup.eq, ← hH, mem_conjSubgroup_iff, show g⁻¹ * ((k * g⁻¹)⁻¹ * g⁻¹) * g = k⁻¹ by group, p₁.H.inv_mem_iff]
  have hsub_mem : ∀ {x : G}, x ∈ p₁.H → x ∈ (T₂.pointPair q₀).H := fun hx => by rwa [hsub]
  have hcoh : Is2CohomologousMult p₁.ψ.val
      (fun a b : p₁.H => (T₂.pointPair q₀).ψ.val ⟨a.1, hsub_mem a.2⟩ ⟨b.1, hsub_mem b.2⟩) := by
    have h1 : Is2CohomologousMult p₁.ψ.val
        (fun a b : p₁.H => p₂.ψ.val ⟨g * a.1 * g⁻¹, conj_mem_of_conjSubgroup_eq hH a.2⟩
          ⟨g * b.1 * g⁻¹, conj_mem_of_conjSubgroup_eq hH b.2⟩) := by
      refine ⟨fun x => ε ⟨g * x.1 * g⁻¹, conj_mem_of_conjSubgroup_eq hH x.2⟩,
        fun _ => hε _, fun a b => ?_⟩
      let a' : p₂.H := ⟨g * a.1 * g⁻¹, conj_mem_of_conjSubgroup_eq hH a.2⟩
      let b' : p₂.H := ⟨g * b.1 * g⁻¹, conj_mem_of_conjSubgroup_eq hH b.2⟩
      have hab' : (⟨g * (a * b).1 * g⁻¹, conj_mem_of_conjSubgroup_eq hH (a * b).2⟩ : p₂.H) = a' * b' :=
        Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group)
      have ha : (⟨g⁻¹ * a'.1 * g, mem_of_conjSubgroup_eq hH a'.2⟩ : p₁.H) = a :=
        Subtype.ext (by change g⁻¹ * (g * a.1 * g⁻¹) * g = a.1; group)
      have hb : (⟨g⁻¹ * b'.1 * g, mem_of_conjSubgroup_eq hH b'.2⟩ : p₁.H) = b :=
        Subtype.ext (by change g⁻¹ * (g * b.1 * g⁻¹) * g = b.1; group)
      have h0 := heq a' b'; dsimp only at h0; rw [ha, hb] at h0
      dsimp only [coboundary2Mult]; rw [hab']; exact h0
    have h2 : Is2CohomologousMult
        (fun a b : p₁.H => p₂.ψ.val ⟨g * a.1 * g⁻¹, conj_mem_of_conjSubgroup_eq hH a.2⟩
          ⟨g * b.1 * g⁻¹, conj_mem_of_conjSubgroup_eq hH b.2⟩)
        (fun a b : p₁.H => (T₂.pointPair q₀).ψ.val ⟨a.1, hsub_mem a.2⟩ ⟨b.1, hsub_mem b.2⟩) := by
      let q1₂ : T₂.X := ((1 : G) : G ⧸ p₂.H)
      refine is2CohomologousMult_symm ⟨fun a => T₂.α a.1 g⁻¹ q1₂ * star (T₂.α g⁻¹ (g * a.1 * g⁻¹) q1₂),
        fun a => by rw [norm_mul, norm_star, T₂.unit, T₂.unit, mul_one], fun a b => ?_⟩
      have hb_mem : g * b.1 * g⁻¹ ∈ p₂.H := conj_mem_of_conjSubgroup_eq hH b.2
      have hhb : T₂.act.smul (g * b.1 * g⁻¹) q1₂ = q1₂ := by
        change ((g * b.1 * g⁻¹ * 1 : G) : G ⧸ p₂.H) = ((1 : G) : G ⧸ p₂.H)
        rw [mul_one, QuotientGroup.eq]
        simpa [show (g * b.1 * g⁻¹)⁻¹ * 1 = (g * b.1 * g⁻¹)⁻¹ by simp] using p₂.H.inv_mem hb_mem
      have ht := T₂.cocycle_transport q1₂ hhb
        (by group : b.1 * g⁻¹ = g⁻¹ * (g * b.1 * g⁻¹)) (by group : a.1 * g⁻¹ = g⁻¹ * (g * a.1 * g⁻¹))
      have ha_mem : g * a.1 * g⁻¹ ∈ p₂.H := conj_mem_of_conjSubgroup_eq hH a.2
      rw [induced_alpha_one p₂ ⟨g * a.1 * g⁻¹, ha_mem⟩ ⟨g * b.1 * g⁻¹, hb_mem⟩] at ht
      have h12 : g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹) := by group
      have hsm : T₂.act.smul g⁻¹ q1₂ = q₀ := by
        change ((g⁻¹ * 1 : G) : G ⧸ p₂.H) = ((g⁻¹ : G) : G ⧸ p₂.H); simp
      rw [hsm] at ht
      have hm : (a * b).1 = a.1 * b.1 := rfl
      change T₂.α a.1 b.1 q₀ = p₂.ψ.val ⟨g * a.1 * g⁻¹, ha_mem⟩ ⟨g * b.1 * g⁻¹, hb_mem⟩ *
        coboundary2Mult (fun x : p₁.H => T₂.α x.1 g⁻¹ q1₂ * star (T₂.α g⁻¹ (g * x.1 * g⁻¹) q1₂)) a b
      unfold coboundary2Mult; dsimp only; rw [hm, h12]; simpa [mul_assoc] using ht
    exact is2CohomologousMult_trans h1 h2
  rcases hcoh with ⟨η, hη, hηeq⟩
  let p₁' : OstrikPair G := ⟨p₁.H, ⟨fun a b => (T₂.pointPair q₀).ψ.val ⟨a.1, hsub_mem a.2⟩ ⟨b.1, hsub_mem b.2⟩,
    ⟨fun _ _ => (T₂.pointPair q₀).ψ.isCocycle.unit _ _, fun _ => (T₂.pointPair q₀).ψ.isCocycle.norm_left _,
     fun _ => (T₂.pointPair q₀).ψ.isCocycle.norm_right _, fun _ _ _ => (T₂.pointPair q₀).ψ.isCocycle.cocycle _ _ _⟩⟩⟩
  have hstep1 : (induced p₁).Equiv (induced p₁') := by
    let q1 : G ⧸ p₁.H := ((1 : G) : G ⧸ p₁.H)
    let s : G ⧸ p₁.H → G := fun q => if q = q1 then 1 else Quotient.out q
    have hs_coe : ∀ q : G ⧸ p₁.H, (s q : G ⧸ p₁.H) = q := fun q => by
      by_cases h : q = q1
      · subst h; simp [s, q1]
      · simp only [s, h, ↓reduceIte]; exact Quotient.out_eq' q
    have hh_mem : ∀ (k : G) (q : G ⧸ p₁.H), (s (k • q))⁻¹ * k * s q ∈ p₁.H := fun k q => by
      have hq : ((s (k • q) : G) : G ⧸ p₁.H) = ((k * s q : G) : G ⧸ p₁.H) := by
        rw [hs_coe]; change k • q = k • (s q : G ⧸ p₁.H); rw [hs_coe]
      rw [QuotientGroup.eq] at hq; simpa [mul_assoc] using hq
    refine ⟨_root_.Equiv.refl _, fun k (q : G ⧸ p₁.H) => star (η ⟨(s (k • q))⁻¹ * k * s q, hh_mem k q⟩),
      fun _ _ => rfl, fun _ _ => by rw [norm_star, hη], fun g₁ g₂ (q : G ⧸ p₁.H) => ?_⟩
    let a : p₁.H := ⟨(s (g₁ • (g₂ • q)))⁻¹ * g₁ * s (g₂ • q), hh_mem g₁ (g₂ • q)⟩
    let b : p₁.H := ⟨(s (g₂ • q))⁻¹ * g₂ * s q, hh_mem g₂ q⟩
    have hab : (⟨(s ((g₁ * g₂) • q))⁻¹ * (g₁ * g₂) * s q, hh_mem (g₁ * g₂) q⟩ : p₁.H) = a * b :=
      Subtype.ext (by
        change (s ((g₁ * g₂) • q))⁻¹ * (g₁ * g₂) * s q =
          ((s (g₁ • (g₂ • q)))⁻¹ * g₁ * s (g₂ • q)) * ((s (g₂ • q))⁻¹ * g₂ * s q)
        rw [mul_smul]; group)
    change (T₂.pointPair q₀).ψ.val ⟨a.1, hsub_mem a.2⟩ ⟨b.1, hsub_mem b.2⟩ =
      p₁.ψ.val a b * star (η a) * star (η b) *
        star (star (η ⟨(s ((g₁ * g₂) • q))⁻¹ * (g₁ * g₂) * s q, hh_mem (g₁ * g₂) q⟩))
    have h0 := hηeq a b; dsimp only at h0
    rw [hab, star_star, h0]; unfold coboundary2Mult
    have u1 := unit_mul_star (hη a); have u2 := unit_mul_star (hη b); have u3 := unit_mul_star (hη (a * b))
    calc (T₂.pointPair q₀).ψ.val ⟨a.1, hsub_mem a.2⟩ ⟨b.1, hsub_mem b.2⟩
        = (T₂.pointPair q₀).ψ.val ⟨a.1, hsub_mem a.2⟩ ⟨b.1, hsub_mem b.2⟩ *
            (η a * star (η a)) * (η b * star (η b)) * (η (a * b) * star (η (a * b))) := by rw [u1, u2, u3]; ring
      _ = _ := by ring
  have hstep2 : (induced p₁').Equiv (induced (T₂.pointPair q₀)) := by
    have hp : p₁' = T₂.pointPair q₀ := ostrikPair_eq hsub.symm fun _ _ => rfl
    rw [hp]; exact equiv_refl _
  exact equiv_trans (equiv_trans hstep1 hstep2) hrig

/-- Orbit-multiplicity class of a finite twisted `G`-set in `SimpleTwoRep G →₀ ℕ`. -/
noncomputable def classOf [Fintype G] (T : TwistedGSet G) : SimpleTwoRep G →₀ ℕ :=
  ∑ O : OrbitQuot T, Finsupp.single (T.orbitSimple O) 1

theorem classOf_eq_of_equiv [Fintype G] {T₁ T₂ : TwistedGSet G} (h : T₁.Equiv T₂) :
    T₁.classOf = T₂.classOf := by
  rcases h with ⟨e, ε, he, hε, hα⟩
  let s₁ : Setoid T₁.X := @MulAction.orbitRel G T₁.X _ T₁.act
  let s₂ : Setoid T₂.X := @MulAction.orbitRel G T₂.X _ T₂.act
  let eOrb : OrbitQuot T₁ ≃ OrbitQuot T₂ :=
    { toFun := @Quotient.map T₁.X T₂.X s₁ s₂ e fun _ y ⟨g, h⟩ => ⟨g, h ▸ (he g y).symm⟩
      invFun := @Quotient.map T₂.X T₁.X s₂ s₁ e.symm fun _ y ⟨g, h⟩ =>
        ⟨g, e.injective (by
          change e (T₁.act.smul g (e.symm y)) = e (e.symm _)
          rw [he, e.apply_symm_apply, e.apply_symm_apply]; exact h)⟩
      left_inv := fun O => Quotient.inductionOn O fun x => by
        change mkOrbit T₁ (e.symm (e x)) = mkOrbit T₁ x; simp
      right_inv := fun O => Quotient.inductionOn O fun y => by
        change mkOrbit T₂ (e (e.symm y)) = mkOrbit T₂ y; simp }
  unfold classOf
  refine Fintype.sum_equiv eOrb _ _ fun O => Quotient.inductionOn O fun x => ?_
  congr 1; apply Quotient.sound
  have hH : conjSubgroup (1 : G) (T₁.pointPair x).H = (T₂.pointPair (e x)).H := by
    ext k; rw [mem_conjSubgroup_iff]; simp only [inv_one, one_mul, mul_one]
    change T₁.act.smul k x = x ↔ T₂.act.smul k (e x) = e x
    rw [← he k x]; exact e.injective.eq_iff.symm
  refine ⟨1, hH, is2CohomologousMult_symm ⟨fun k => ε k.1 x, fun k => hε k.1 x, fun k₁ k₂ => ?_⟩⟩
  have hk₂ : T₁.act.smul k₂.1 x = x := by
    have hm : (1 : G)⁻¹ * k₂.1 * 1 ∈ (T₁.pointPair x).H := mem_of_conjSubgroup_eq hH k₂.2
    have hm' : k₂.1 ∈ (T₁.pointPair x).H := by simpa only [inv_one, one_mul, mul_one] using hm
    exact hm'
  have h0 := hα k₁.1 k₂.1 x; rw [hk₂] at h0
  have hmul : (k₁ * k₂).1 = k₁.1 * k₂.1 := rfl
  change T₂.α k₁.1 k₂.1 (e x) = T₁.α ((1 : G)⁻¹ * k₁.1 * 1) ((1 : G)⁻¹ * k₂.1 * 1) x *
    coboundary2Mult (fun k : (T₂.pointPair (e x)).H => ε k.1 x) k₁ k₂
  unfold coboundary2Mult; dsimp only; rw [hmul]; simpa [mul_assoc] using h0

theorem classOf_induced [Fintype G] (p : OstrikPair G) :
    (induced p).classOf = Finsupp.single (Quotient.mk (ostrikSetoid G) p) 1 := by
  let T := induced p
  have hsub : Subsingleton (OrbitQuot T) := ⟨fun a b =>
    Quotient.inductionOn₂ a b fun x y => Quotient.sound (Quotient.inductionOn₂' x y fun g₁ g₂ =>
      ⟨g₁ * g₂⁻¹, by change ((g₁ * g₂⁻¹ * g₂ : G) : G ⧸ p.H) = ((g₁ : G) : G ⧸ p.H); simp⟩)⟩
  let O₀ : OrbitQuot T := mkOrbit T ((1 : G) : G ⧸ p.H)
  have huniv : (Finset.univ : Finset (OrbitQuot T)) = {O₀} := by ext O; simp [Subsingleton.elim O O₀]
  change ∑ O : OrbitQuot T, Finsupp.single (T.orbitSimple O) 1 = _
  rw [huniv, Finset.sum_singleton]; congr 1; exact Quotient.sound (induced_pointPair_one p)

theorem classOf_sigmaSum [Fintype G] {ι : Type u} [Fintype ι] (F : ι → TwistedGSet G) :
    (sigmaSum F).classOf = ∑ i : ι, (F i).classOf := by
  let T := sigmaSum F
  let eOrb : (Σ i : ι, OrbitQuot (F i)) ≃ OrbitQuot T :=
    { toFun := fun ⟨i, O⟩ => Quotient.liftOn O (fun x => mkOrbit T ⟨i, x⟩) fun _ _ ⟨g, h⟩ =>
        Quotient.sound ⟨g, Sigma.ext rfl (heq_of_eq h)⟩
      invFun := Quotient.lift (fun p : T.X => ⟨p.1, mkOrbit (F p.1) p.2⟩) fun ⟨i₁, _⟩ ⟨i₂, _⟩ ⟨g, h⟩ => by
        have hi : i₁ = i₂ := (Sigma.mk.inj_iff.mp h).1.symm; subst hi
        exact Sigma.ext rfl (heq_of_eq (Quotient.sound ⟨g, eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩))
      left_inv := fun ⟨_, O⟩ => Quotient.inductionOn O fun _ => rfl
      right_inv := fun O => Quotient.inductionOn O fun ⟨_, _⟩ => rfl }
  unfold classOf
  rw [← Fintype.sum_equiv eOrb (fun p => Finsupp.single (T.orbitSimple (eOrb p)) 1) _ (fun _ => rfl), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun O _ => Quotient.inductionOn O fun x => ?_
  congr 1; apply Quotient.sound
  have hH : conjSubgroup (1 : G) (T.pointPair ⟨i, x⟩).H = ((F i).pointPair x).H := by
    ext k; rw [mem_conjSubgroup_iff]; simp only [inv_one, one_mul, mul_one]
    change (⟨i, (F i).act.smul k x⟩ : T.X) = ⟨i, x⟩ ↔ (F i).act.smul k x = x; simp
  refine ⟨1, hH, fun _ => 1, fun _ => by simp, fun _ _ => by simp [T, sigmaSum, pointPair, coboundary2Mult]⟩

private lemma subtype_heq_of_eq {α β : Type*} {f : α → β} {b₁ b₂ : β} {a : α}
    (h₁ : f a = b₁) (h₂ : f a = b₂) (hb : b₁ = b₂) :
    HEq (⟨a, h₁⟩ : {x : α // f x = b₁}) (⟨a, h₂⟩ : {x : α // f x = b₂}) := by
  subst hb; rfl

/-- **Orbit Decomposition Theorem:** Every finite twisted `G`-set is equivalent to the disjoint
union of induced transitive twisted `G`-sets over its `G`-orbits. -/
theorem equiv_orbit_sigmaSum [Fintype G] (T : TwistedGSet G) :
    T.Equiv (sigmaSum fun O : OrbitQuot T => induced (T.pointPair (Quotient.out O))) := by
  classical
  let _ := T.finX
  let orbSet : OrbitQuot T → TwistedGSet G := fun O =>
    { X := {x : T.X // mkOrbit T x = O}, finX := inferInstance
      act := { smul := fun g y => ⟨T.act.smul g y.1, (T.mkOrbit_smul g y.1).trans y.2⟩
               one_smul := fun y => Subtype.ext (T.act.one_smul y.1)
               mul_smul := fun g₁ g₂ y => Subtype.ext (T.act.mul_smul g₁ g₂ y.1) }
      α := fun g₁ g₂ y => T.α g₁ g₂ y.1, unit := fun g₁ g₂ y => T.unit g₁ g₂ y.1
      norm_left := fun g y => T.norm_left g y.1, norm_right := fun g y => T.norm_right g y.1
      cocycle := fun g₁ g₂ g₃ y => T.cocycle g₁ g₂ g₃ y.1 }
  have hsplit : T.Equiv (sigmaSum orbSet) :=
    ⟨{ toFun := fun x => ⟨mkOrbit T x, ⟨x, rfl⟩⟩, invFun := fun p => p.2.1
       left_inv := fun _ => rfl, right_inv := fun ⟨_, ⟨_, hx⟩⟩ => by subst hx; rfl },
     fun _ _ => 1, fun g x => by
       have hO : mkOrbit T (T.act.smul g x) = mkOrbit T x := T.mkOrbit_smul g x
       exact Sigma.ext hO (subtype_heq_of_eq rfl _ hO),
     fun _ _ => by simp, fun g₁ g₂ x => by
       change T.α g₁ g₂ x = T.α g₁ g₂ x * 1 * 1 * star 1; simp only [mul_one, star_one]⟩
  have hpiece : ∀ O : OrbitQuot T, (orbSet O).Equiv (induced (T.pointPair (Quotient.out O))) := fun O => by
    let x₀ : (orbSet O).X := ⟨Quotient.out O, Quotient.out_eq O⟩
    have htrans : ∀ y : (orbSet O).X, ∃ g : G, (orbSet O).act.smul g x₀ = y := fun ⟨y, hy⟩ =>
      let ⟨g, hg⟩ := Quotient.exact (hy.trans (Quotient.out_eq O).symm); ⟨g, Subtype.ext hg⟩
    have hpair : OstrikEquiv ((orbSet O).pointPair x₀) (T.pointPair (Quotient.out O)) := by
      refine ⟨1, by ext k; rw [mem_conjSubgroup_iff]; simp only [inv_one, one_mul, mul_one]; exact Subtype.ext_iff,
        fun _ => 1, fun _ => by simp, fun _ _ => by simp [pointPair, orbSet, x₀, coboundary2Mult]⟩
    exact equiv_trans (equiv_symm (induced_pointPair_equiv_of_transitive (orbSet O) x₀ htrans))
      (induced_equiv_of_ostrikEquiv hpair)
  choose e ε he hε hα using hpiece
  exact equiv_trans hsplit ⟨_root_.Equiv.sigmaCongrRight e, fun g p => ε p.1 g p.2,
    fun g p => Sigma.ext rfl (heq_of_eq (he p.1 g p.2)), fun g p => hε p.1 g p.2, fun g₁ g₂ p => hα p.1 g₁ g₂ p.2⟩

end TwistedGSet

/-- Inner conjugation acts trivially on `H²(G, U(1))` for every group `G`. -/
theorem inner_conj_cohomologous {G : Type u} [Group G] (ψ : Cocycle2Mult G) (g : G) :
    Is2CohomologousMult (fun a b => ψ.val (g⁻¹ * a * g) (g⁻¹ * b * g)) ψ.val := by
  let T : TwistedGSet G :=
    { X := PUnit, finX := inferInstance
      act := { smul := fun _ _ => PUnit.unit, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
      α := fun a b _ => ψ.val a b, unit := fun a b _ => ψ.isCocycle.unit a b
      norm_left := fun b _ => ψ.isCocycle.norm_left b, norm_right := fun a _ => ψ.isCocycle.norm_right a
      cocycle := fun a b c _ => ψ.isCocycle.cocycle a b c }
  refine is2CohomologousMult_symm ⟨fun k => ψ.val k g * star (ψ.val g (g⁻¹ * k * g)),
    fun k => by simp only [norm_mul, norm_star, ψ.isCocycle.unit, mul_one], fun k₁ k₂ => ?_⟩
  have h12 : g⁻¹ * (k₁ * k₂) * g = (g⁻¹ * k₁ * g) * (g⁻¹ * k₂ * g) := by group
  have ht := T.cocycle_transport PUnit.unit rfl (by group : k₂ * g = g * (g⁻¹ * k₂ * g))
    (by group : k₁ * g = g * (g⁻¹ * k₁ * g))
  simpa [T, coboundary2Mult, h12, mul_assoc] using ht

end EverythingIsALie.GeneralizedSymmetries.TwoRepG
