/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.TwoRepGTwistedSets

/-!
# The General Finite-Group Mackey 2-Fusion Ring `K₀(2Rep(G))`

Constructs the Grothendieck 2-fusion semiring `TwoRepK0 G` for any finite group `G` from
`TwistedGSet G` and proves all structural theorems:
1. `CommSemiring (TwoRepK0 G)`: associativity, commutativity, distributivity, and unit
   `1 = [(⊤, 1)]` proved conceptually via Cartesian product of finite twisted `G`-sets.
2. **Mackey Double-Coset Tensor Product (`mackey_mul_simple`, `mackey_mul_simple_of_equiv`):**
   `(H₁, ψ₁) ⊠ (H₂, ψ₂) = ∑_{g ∈ H₁ \ G / H₂} (H₁ ∩ g H₂ g⁻¹, ψ₁|_{∩} · (g · ψ₂)|_{∩})`.
3. **Exact 2-Dimension Semiring Homomorphism (`dim2Hom : TwoRepK0 G →+* ℕ`):**
   `dim₂(H, ψ) = [G : H]`.
4. **Exact Invertible-Surface Classification (`invertible_iff_top_subgroup`,
   `simpleTwoRep_invertible_iff`, `unitsEquivH2`):**
   A simple object `(H, ψ)` is invertible in `2Rep(G)` iff `H = ⊤` (`dim₂ = 1`), and the full
   group of units satisfies `(TwoRepK0 G)ˣ ≃* H2U1 G`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.TwoRepG

universe u

/-- The Grothendieck 2-fusion semiring `K₀(2Rep(G)) = SimpleTwoRep G →₀ ℕ`. -/
@[ext] structure TwoRepK0 (G : Type u) [Group G] [Fintype G] where
  toFinsupp : SimpleTwoRep G →₀ ℕ

namespace TwoRepK0

variable {G : Type u} [Group G] [Fintype G]

/-- Basis element `[s]` in `K₀(2Rep(G))` for a simple object `s : SimpleTwoRep G`. -/
noncomputable def ofSimple (s : SimpleTwoRep G) : TwoRepK0 G := ⟨Finsupp.single s 1⟩

/-- Class of a finite twisted `G`-set in `K₀(2Rep(G))`. -/
noncomputable def ofTwisted (T : TwistedGSet G) : TwoRepK0 G := ⟨T.classOf⟩

/-- Multiplication of two simple objects via Cartesian product of induced twisted `G`-sets. -/
noncomputable def mulSimple (a b : SimpleTwoRep G) : TwoRepK0 G :=
  ofTwisted ((TwistedGSet.induced (Quotient.out a)).prod (TwistedGSet.induced (Quotient.out b)))

theorem mulSimple_mk (p₁ p₂ : OstrikPair G) :
    mulSimple (Quotient.mk (ostrikSetoid G) p₁) (Quotient.mk (ostrikSetoid G) p₂) =
      ofTwisted ((TwistedGSet.induced p₁).prod (TwistedGSet.induced p₂)) := by
  unfold mulSimple ofTwisted; congr 1
  have h1 : OstrikEquiv (Quotient.out (Quotient.mk (ostrikSetoid G) p₁)) p₁ :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (ostrikSetoid G) p₁))
  have h2 : OstrikEquiv (Quotient.out (Quotient.mk (ostrikSetoid G) p₂)) p₂ :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (ostrikSetoid G) p₂))
  exact TwistedGSet.classOf_eq_of_equiv (TwistedGSet.prod_congr
    (TwistedGSet.induced_equiv_of_ostrikEquiv h1)
    (TwistedGSet.induced_equiv_of_ostrikEquiv h2))

noncomputable instance : Zero (TwoRepK0 G) := ⟨⟨0⟩⟩
noncomputable instance : Add (TwoRepK0 G) := ⟨fun x y => ⟨x.toFinsupp + y.toFinsupp⟩⟩
noncomputable instance : SMul ℕ (TwoRepK0 G) := ⟨fun n x => ⟨n • x.toFinsupp⟩⟩

noncomputable instance : AddCommMonoid (TwoRepK0 G) where
  add_assoc _ _ _ := TwoRepK0.ext (add_assoc _ _ _)
  zero_add _ := TwoRepK0.ext (zero_add _); add_zero _ := TwoRepK0.ext (add_zero _)
  add_comm _ _ := TwoRepK0.ext (add_comm _ _)
  nsmul n x := n • x; nsmul_zero _ := TwoRepK0.ext (zero_smul _ _); nsmul_succ _ _ := TwoRepK0.ext (succ_nsmul _ _)

noncomputable instance : One (TwoRepK0 G) := ⟨ofTwisted (TwistedGSet.unitObj G)⟩
noncomputable instance : Mul (TwoRepK0 G) :=
  ⟨fun x y => x.toFinsupp.sum fun a m => y.toFinsupp.sum fun b n => (m * n) • mulSimple a b⟩

private lemma toFinsupp_sum {ι : Type*} (s : Finset ι) (f : ι → TwoRepK0 G) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

theorem ofSimple_mul_ofSimple (a b : SimpleTwoRep G) : ofSimple a * ofSimple b = mulSimple a b := by
  change (Finsupp.single a 1).sum (fun a' m => (Finsupp.single b 1).sum fun b' n => (m * n) • mulSimple a' b') = _
  simp [Finsupp.sum_single_index]

private lemma zero_mul' (x : TwoRepK0 G) : (0 : TwoRepK0 G) * x = 0 := by
  change (0 : SimpleTwoRep G →₀ ℕ).sum _ = 0; simp
private lemma mul_zero' (x : TwoRepK0 G) : x * (0 : TwoRepK0 G) = 0 := by
  change x.toFinsupp.sum (fun _ _ => (0 : SimpleTwoRep G →₀ ℕ).sum _) = 0; simp
private lemma right_distrib' (x y z : TwoRepK0 G) : (x + y) * z = x * z + y * z := by
  change (x.toFinsupp + y.toFinsupp).sum (fun a m => z.toFinsupp.sum fun b n => (m * n) • mulSimple a b) =
    x.toFinsupp.sum (fun a m => z.toFinsupp.sum fun b n => (m * n) • mulSimple a b) +
    y.toFinsupp.sum (fun a m => z.toFinsupp.sum fun b n => (m * n) • mulSimple a b)
  rw [Finsupp.sum_add_index' (fun _ => by simp) fun a m₁ m₂ => by
    rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun b _ => by rw [add_mul, add_smul]]
private lemma left_distrib' (x y z : TwoRepK0 G) : x * (y + z) = x * y + x * z := by
  change x.toFinsupp.sum (fun a m => (y.toFinsupp + z.toFinsupp).sum fun b n => (m * n) • mulSimple a b) =
    x.toFinsupp.sum (fun a m => y.toFinsupp.sum fun b n => (m * n) • mulSimple a b) +
    x.toFinsupp.sum (fun a m => z.toFinsupp.sum fun b n => (m * n) • mulSimple a b)
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun _ _ => Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [mul_add, add_smul]
private lemma sum_mul' {ι : Type*} (s : Finset ι) (f : ι → TwoRepK0 G) (y : TwoRepK0 G) :
    (∑ i ∈ s, f i) * y = ∑ i ∈ s, f i * y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_mul'] | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, right_distrib', ih]
private lemma mul_sum' {ι : Type*} (x : TwoRepK0 G) (s : Finset ι) (f : ι → TwoRepK0 G) :
    x * (∑ i ∈ s, f i) = ∑ i ∈ s, x * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mul_zero'] | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, left_distrib', ih]
private lemma mul_comm' (x y : TwoRepK0 G) : x * y = y * x := by
  change x.toFinsupp.sum _ = y.toFinsupp.sum _; rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun a _ => Finsupp.sum_congr fun b _ => ?_
  rw [mul_comm (x.toFinsupp b) (y.toFinsupp a)]; congr 1
  exact TwoRepK0.ext (TwistedGSet.classOf_eq_of_equiv (TwistedGSet.prod_comm_equiv _ _))

private lemma eq_sum_ofSimple (x : TwoRepK0 G) :
    x = ∑ a ∈ x.toFinsupp.support, x.toFinsupp a • ofSimple a := by
  apply TwoRepK0.ext; rw [toFinsupp_sum]
  have h : ∑ a ∈ x.toFinsupp.support, (x.toFinsupp a • ofSimple a).toFinsupp =
      x.toFinsupp.sum Finsupp.single := by
    refine Finset.sum_congr rfl fun a _ => ?_
    change x.toFinsupp a • Finsupp.single a 1 = Finsupp.single a (x.toFinsupp a)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h, Finsupp.sum_single]

/-- Functoriality of `ofTwisted`: `ofTwisted (T₁.prod T₂) = ofTwisted T₁ * ofTwisted T₂`. -/
theorem ofTwisted_prod (T₁ T₂ : TwistedGSet G) : ofTwisted (T₁.prod T₂) = ofTwisted T₁ * ofTwisted T₂ := by
  classical
  let _ := T₁.finX; let _ : Setoid T₁.X := @MulAction.orbitRel G T₁.X _ T₁.act
  let _ := T₂.finX; let _ : Setoid T₂.X := @MulAction.orbitRel G T₂.X _ T₂.act
  have hprod : (T₁.prod T₂).Equiv (TwistedGSet.sigmaSum fun O₁ : TwistedGSet.OrbitQuot T₁ =>
      TwistedGSet.sigmaSum fun O₂ : TwistedGSet.OrbitQuot T₂ =>
        (TwistedGSet.induced (T₁.pointPair (Quotient.out O₁))).prod
        (TwistedGSet.induced (T₂.pointPair (Quotient.out O₂)))) := by
    refine TwistedGSet.equiv_trans (TwistedGSet.prod_congr T₁.equiv_orbit_sigmaSum T₂.equiv_orbit_sigmaSum)
      (TwistedGSet.equiv_trans (TwistedGSet.prod_comm_equiv _ _)
        (TwistedGSet.equiv_trans (TwistedGSet.prod_sigmaSum_equiv _ _) ?_))
    have hinner : ∀ O₁ : TwistedGSet.OrbitQuot T₁,
        ((TwistedGSet.sigmaSum fun O₂ : TwistedGSet.OrbitQuot T₂ =>
            TwistedGSet.induced (T₂.pointPair (Quotient.out O₂))).prod
          (TwistedGSet.induced (T₁.pointPair (Quotient.out O₁)))).Equiv
        (TwistedGSet.sigmaSum fun O₂ : TwistedGSet.OrbitQuot T₂ =>
          (TwistedGSet.induced (T₁.pointPair (Quotient.out O₁))).prod
          (TwistedGSet.induced (T₂.pointPair (Quotient.out O₂)))) := fun _ =>
      TwistedGSet.equiv_trans (TwistedGSet.prod_comm_equiv _ _) (TwistedGSet.prod_sigmaSum_equiv _ _)
    choose e ε he hε hα using hinner
    exact ⟨_root_.Equiv.sigmaCongrRight e, fun g p => ε p.1 g p.2,
      fun g p => Sigma.ext rfl (heq_of_eq (he p.1 g p.2)), fun g p => hε p.1 g p.2, fun g₁ g₂ p => hα p.1 g₁ g₂ p.2⟩
  have hlhs : ofTwisted (T₁.prod T₂) =
      ∑ O₁ : TwistedGSet.OrbitQuot T₁, ∑ O₂ : TwistedGSet.OrbitQuot T₂,
        ofTwisted ((TwistedGSet.induced (T₁.pointPair (Quotient.out O₁))).prod
                   (TwistedGSet.induced (T₂.pointPair (Quotient.out O₂)))) := by
    apply TwoRepK0.ext; rw [toFinsupp_sum]; simp_rw [toFinsupp_sum]
    change (T₁.prod T₂).classOf = _
    rw [TwistedGSet.classOf_eq_of_equiv hprod, TwistedGSet.classOf_sigmaSum]
    exact Finset.sum_congr rfl fun _ _ => TwistedGSet.classOf_sigmaSum _
  have hrhs₁ : ofTwisted T₁ = ∑ O₁ : TwistedGSet.OrbitQuot T₁, ofSimple (T₁.orbitSimple O₁) :=
    TwoRepK0.ext (by rw [toFinsupp_sum]; rfl)
  have hrhs₂ : ofTwisted T₂ = ∑ O₂ : TwistedGSet.OrbitQuot T₂, ofSimple (T₂.orbitSimple O₂) :=
    TwoRepK0.ext (by rw [toFinsupp_sum]; rfl)
  rw [hlhs, hrhs₁, hrhs₂, sum_mul']
  refine Finset.sum_congr rfl fun O₁ _ => ?_; rw [mul_sum']
  refine Finset.sum_congr rfl fun O₂ _ => ?_; rw [ofSimple_mul_ofSimple]
  have hO₁ : T₁.orbitSimple O₁ = Quotient.mk (ostrikSetoid G) (T₁.pointPair (Quotient.out O₁)) := by
    conv_lhs => rw [← Quotient.out_eq O₁]
    rfl
  have hO₂ : T₂.orbitSimple O₂ = Quotient.mk (ostrikSetoid G) (T₂.pointPair (Quotient.out O₂)) := by
    conv_lhs => rw [← Quotient.out_eq O₂]
    rfl
  rw [hO₁, hO₂, mulSimple_mk]

private lemma one_mul' (x : TwoRepK0 G) : (1 : TwoRepK0 G) * x = x := by
  have h1 : ∀ a : SimpleTwoRep G, (1 : TwoRepK0 G) * ofSimple a = ofSimple a := fun a =>
    Quotient.inductionOn a fun p => by
      have hi : ofSimple (Quotient.mk (ostrikSetoid G) p) = ofTwisted (TwistedGSet.induced p) :=
        (TwoRepK0.ext (TwistedGSet.classOf_induced p)).symm
      rw [hi]; change ofTwisted (TwistedGSet.unitObj G) * ofTwisted (TwistedGSet.induced p) = _
      rw [← ofTwisted_prod]; exact TwoRepK0.ext (TwistedGSet.classOf_eq_of_equiv (TwistedGSet.unit_prod_equiv _))
  have hsm : ∀ (n : ℕ) (u v : TwoRepK0 G), u * (n • v) = n • (u * v) := fun n u v => by
    induction n with | zero => simp [mul_zero'] | succ n ih => rw [succ_nsmul, left_distrib', ih, succ_nsmul]
  conv_lhs => rw [eq_sum_ofSimple x]
  rw [mul_sum']
  conv_rhs => rw [eq_sum_ofSimple x]
  exact Finset.sum_congr rfl fun _ _ => by rw [hsm, h1]

/-- `K₀(2Rep(G))` is a commutative semiring for every finite group `G`. -/
noncomputable instance : CommSemiring (TwoRepK0 G) where
  zero_mul := zero_mul'; mul_zero := mul_zero'; left_distrib := left_distrib'; right_distrib := right_distrib'
  mul_comm := mul_comm'; one_mul := one_mul'; mul_one x := (mul_comm' x 1).trans (one_mul' x)
  mul_assoc x y z := by
    have hsimple : ∀ a b c : SimpleTwoRep G,
        (ofSimple a * ofSimple b) * ofSimple c = ofSimple a * (ofSimple b * ofSimple c) := fun a b c =>
      Quotient.inductionOn₃ a b c fun p₁ p₂ p₃ => by
        have hi : ∀ p : OstrikPair G, ofSimple (Quotient.mk (ostrikSetoid G) p) = ofTwisted (TwistedGSet.induced p) :=
          fun p => (TwoRepK0.ext (TwistedGSet.classOf_induced p)).symm
        rw [hi p₁, hi p₂, hi p₃, ← ofTwisted_prod, ← ofTwisted_prod, ← ofTwisted_prod, ← ofTwisted_prod]
        exact TwoRepK0.ext (TwistedGSet.classOf_eq_of_equiv (TwistedGSet.prod_assoc_equiv _ _ _))
    have hsmL : ∀ (n : ℕ) (u v : TwoRepK0 G), (n • u) * v = n • (u * v) := fun n u v => by
      induction n with | zero => simp [zero_mul'] | succ n ih => rw [succ_nsmul, right_distrib', ih, succ_nsmul]
    have hsmR : ∀ (n : ℕ) (u v : TwoRepK0 G), u * (n • v) = n • (u * v) := fun n u v => by
      induction n with | zero => simp [mul_zero'] | succ n ih => rw [succ_nsmul, left_distrib', ih, succ_nsmul]
    conv_lhs => rw [eq_sum_ofSimple x]
    conv_rhs => rw [eq_sum_ofSimple x]
    rw [sum_mul', sum_mul', sum_mul']
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsmL, hsmL, hsmL]; congr 1
    conv_lhs => rw [eq_sum_ofSimple y]
    conv_rhs => rw [eq_sum_ofSimple y]
    rw [mul_sum', sum_mul', sum_mul', mul_sum']
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hsmR, hsmL, hsmL, hsmR]; congr 1
    conv_lhs => rw [eq_sum_ofSimple z]
    conv_rhs => rw [eq_sum_ofSimple z]
    rw [mul_sum', mul_sum', mul_sum']
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hsmR, hsmR, hsmR, hsimple]

/-! ### 2. Exact Mackey Double-Coset Formula, `dim₂` Homomorphism, and Invertibles `= H²(G, U(1))` -/

/-- Double coset equivalence `H₁ g₁ H₂ = H₁ g₂ H₂` and quotient `H₁ \ G / H₂`. -/
def doubleCosetSetoid (H₁ H₂ : Subgroup G) : Setoid G where
  r g₁ g₂ := ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂, h₁ * g₁ * h₂ = g₂
  iseqv :=
    ⟨fun g => ⟨1, H₁.one_mem, 1, H₂.one_mem, by simp⟩,
     fun ⟨h₁, hh₁, h₂, hh₂, heq⟩ => ⟨h₁⁻¹, H₁.inv_mem hh₁, h₂⁻¹, H₂.inv_mem hh₂, by rw [← heq]; group⟩,
     fun ⟨h₁, hh₁, h₂, hh₂, e₁⟩ ⟨k₁, hk₁, k₂, hk₂, e₂⟩ =>
       ⟨k₁ * h₁, H₁.mul_mem hk₁ hh₁, h₂ * k₂, H₂.mul_mem hh₂ hk₂, by rw [← e₂, ← e₁]; group⟩⟩

def DoubleCosetQuot (H₁ H₂ : Subgroup G) := Quotient (doubleCosetSetoid H₁ H₂)

/-- Mackey intersection pair `(H₁ ∩ g H₂ g⁻¹, ψ₁|_{∩} · (g · ψ₂)|_{∩})`. -/
def mackeyPair (p₁ p₂ : OstrikPair G) (g : G) : OstrikPair G where
  H := p₁.H ⊓ conjSubgroup g p₂.H
  ψ := Cocycle2Mult.pullback (Subgroup.inclusion inf_le_left) p₁.ψ *
       Cocycle2Mult.pullback (Subgroup.inclusion inf_le_right) (conjCocycle g p₂.H p₂.ψ)

/-- **Mackey Double-Coset Tensor Product Theorem (explicit representatives):**
For any complete irredundant set of double-coset representatives `reps : ι → G` for `H₁ \ G / H₂`,
`(H₁, ψ₁) ⊠ (H₂, ψ₂) = ∑_{i : ι} (H₁ ∩ reps(i) H₂ reps(i)⁻¹, ψ₁ · (reps(i) · ψ₂))`. -/
theorem mackey_mul_simple_of_equiv {ι : Type*} [Fintype ι] (p₁ p₂ : OstrikPair G) (reps : ι → G)
    (hbij : Function.Bijective (fun i : ι => Quotient.mk (doubleCosetSetoid p₁.H p₂.H) (reps i))) :
    ofSimple (Quotient.mk (ostrikSetoid G) p₁) * ofSimple (Quotient.mk (ostrikSetoid G) p₂) =
      ∑ i : ι, ofSimple (Quotient.mk (ostrikSetoid G) (mackeyPair p₁ p₂ (reps i))) := by
  classical
  let T₁ := TwistedGSet.induced p₁; let T₂ := TwistedGSet.induced p₂; let T := T₁.prod T₂
  let _ := T.finX; let _ : Setoid T.X := @MulAction.orbitRel G T.X _ T.act
  rw [ofSimple_mul_ofSimple, mulSimple_mk]
  let eDC : DoubleCosetQuot p₁.H p₂.H ≃ TwistedGSet.OrbitQuot T :=
    { toFun := Quotient.lift (fun g => TwistedGSet.mkOrbit T (((1 : G) : G ⧸ p₁.H), (g : G ⧸ p₂.H)))
        fun g₁ g₂ ⟨h₁, hh₁, h₂, hh₂, heq⟩ => Quotient.sound ⟨h₁⁻¹, Prod.ext
          (by change ((h₁⁻¹ * 1 : G) : G ⧸ p₁.H) = ((1 : G) : G ⧸ p₁.H); rw [mul_one, QuotientGroup.eq]; simpa using hh₁)
          (by change ((h₁⁻¹ * g₂ : G) : G ⧸ p₂.H) = ((g₁ : G) : G ⧸ p₂.H); rw [QuotientGroup.eq, ← heq]
              rw [show (h₁⁻¹ * (h₁ * g₁ * h₂))⁻¹ * g₁ = h₂⁻¹ by group]; exact p₂.H.inv_mem hh₂)⟩
      invFun := Quotient.lift (fun p : (G ⧸ p₁.H) × (G ⧸ p₂.H) =>
          Quotient.liftOn₂' p.1 p.2 (fun a b => Quotient.mk (doubleCosetSetoid p₁.H p₂.H) (a⁻¹ * b))
            fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound
              ⟨a₂⁻¹ * a₁, by rw [QuotientGroup.leftRel_apply] at ha; simpa [mul_assoc] using p₁.H.inv_mem ha,
               b₁⁻¹ * b₂, by rw [QuotientGroup.leftRel_apply] at hb; exact hb, by group⟩)
        fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨k, hk⟩ => Quotient.inductionOn₂' a₁ b₁ (fun x₁ y₁ =>
          Quotient.inductionOn₂' a₂ b₂ (fun x₂ y₂ hk' => by
            have h1 := congrArg Prod.fst hk'; have h2 := congrArg Prod.snd hk'
            change ((k * x₂ : G) : G ⧸ p₁.H) = ((x₁ : G) : G ⧸ p₁.H) at h1
            change ((k * y₂ : G) : G ⧸ p₂.H) = ((y₁ : G) : G ⧸ p₂.H) at h2
            rw [QuotientGroup.eq] at h1 h2
            exact Quotient.sound ⟨(k * x₂)⁻¹ * x₁, h1, ((k * y₂)⁻¹ * y₁)⁻¹, p₂.H.inv_mem h2, by group⟩)) hk
      left_inv := fun d => Quotient.inductionOn d fun g => by
        change Quotient.mk (doubleCosetSetoid p₁.H p₂.H) ((1 : G)⁻¹ * g) = _; simp
      right_inv := fun O => Quotient.inductionOn O fun ⟨a, b⟩ => Quotient.inductionOn₂' a b fun x y =>
        Quotient.sound ⟨x⁻¹, Prod.ext
          (by change ((x⁻¹ * x : G) : G ⧸ p₁.H) = ((1 : G) : G ⧸ p₁.H); simp)
          (by change ((x⁻¹ * y : G) : G ⧸ p₂.H) = ((x⁻¹ * y : G) : G ⧸ p₂.H); rfl)⟩ }
  let eIdx : ι ≃ TwistedGSet.OrbitQuot T := (Equiv.ofBijective _ hbij).trans eDC
  apply TwoRepK0.ext; rw [toFinsupp_sum]; change T.classOf = _; unfold TwistedGSet.classOf
  rw [← Fintype.sum_equiv eIdx (fun i => Finsupp.single (T.orbitSimple (eIdx i)) 1) _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun i _ => ?_; congr 1
  have heIdx : eIdx i = TwistedGSet.mkOrbit T (((1 : G) : G ⧸ p₁.H), (reps i : G ⧸ p₂.H)) := by
    change eDC ((Equiv.ofBijective _ hbij) i) = _; rfl
  rw [heIdx]; apply Quotient.sound
  let g := reps i
  let q1₁ : T₁.X := ((1 : G) : G ⧸ p₁.H)
  let q1₂ : T₂.X := ((1 : G) : G ⧸ p₂.H)
  have hH : (T.pointPair (q1₁, (g : G ⧸ p₂.H))).H = (mackeyPair p₁ p₂ g).H := by
    ext k
    change (((k * 1 : G) : G ⧸ p₁.H), ((k * g : G) : G ⧸ p₂.H)) =
      (((1 : G) : G ⧸ p₁.H), (g : G ⧸ p₂.H)) ↔ k ∈ p₁.H ∧ k ∈ conjSubgroup g p₂.H
    rw [Prod.mk.injEq, mul_one, mem_conjSubgroup_iff, QuotientGroup.eq, QuotientGroup.eq]
    have h1 : k⁻¹ * 1 ∈ p₁.H ↔ k ∈ p₁.H := by rw [mul_one, p₁.H.inv_mem_iff]
    have h2 : (k * g)⁻¹ * g ∈ p₂.H ↔ g⁻¹ * k * g ∈ p₂.H := by
      rw [show (k * g)⁻¹ * g = (g⁻¹ * k * g)⁻¹ by group, p₂.H.inv_mem_iff]
    rw [h1, h2]
  refine ⟨1, by ext x; rw [mem_conjSubgroup_iff, hH]; simp [g],
    ⟨fun k => T₂.α k.1 g q1₂ * star (T₂.α g (g⁻¹ * k.1 * g) q1₂),
     fun k => by rw [norm_mul, norm_star, T₂.unit, T₂.unit, mul_one], fun a b => ?_⟩⟩
  have hb₂ : g⁻¹ * b.1 * g ∈ p₂.H := (mem_conjSubgroup_iff g p₂.H b.1).mp b.2.2
  have ha₂ : g⁻¹ * a.1 * g ∈ p₂.H := (mem_conjSubgroup_iff g p₂.H a.1).mp a.2.2
  have hhb : T₂.act.smul (g⁻¹ * b.1 * g) q1₂ = q1₂ := by
    change ((g⁻¹ * b.1 * g * 1 : G) : G ⧸ p₂.H) = ((1 : G) : G ⧸ p₂.H)
    rw [mul_one, QuotientGroup.eq]
    simpa [show (g⁻¹ * b.1 * g)⁻¹ * 1 = (g⁻¹ * b.1 * g)⁻¹ by simp] using p₂.H.inv_mem hb₂
  have ht := T₂.cocycle_transport q1₂ hhb
    (by group : b.1 * g = g * (g⁻¹ * b.1 * g)) (by group : a.1 * g = g * (g⁻¹ * a.1 * g))
  rw [TwistedGSet.induced_alpha_one p₂ ⟨g⁻¹ * a.1 * g, ha₂⟩ ⟨g⁻¹ * b.1 * g, hb₂⟩] at ht
  have h12 : g⁻¹ * (a.1 * b.1) * g = (g⁻¹ * a.1 * g) * (g⁻¹ * b.1 * g) := by group
  have hm : (a * b).1 = a.1 * b.1 := rfl
  change T₁.α ((1 : G)⁻¹ * a.1 * 1) ((1 : G)⁻¹ * b.1 * 1) q1₁ *
      T₂.α ((1 : G)⁻¹ * a.1 * 1) ((1 : G)⁻¹ * b.1 * 1) (g : G ⧸ p₂.H) =
    (p₁.ψ.val ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ *
      p₂.ψ.val ⟨g⁻¹ * a.1 * g, ha₂⟩ ⟨g⁻¹ * b.1 * g, hb₂⟩) *
      coboundary2Mult (fun k : (mackeyPair p₁ p₂ g).H => T₂.α k.1 g q1₂ * star (T₂.α g (g⁻¹ * k.1 * g) q1₂)) a b
  simp only [inv_one, one_mul, mul_one]
  rw [TwistedGSet.induced_alpha_one p₁ ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩]
  have hg1 : T₂.act.smul g q1₂ = (g : G ⧸ p₂.H) := by
    change ((g * 1 : G) : G ⧸ p₂.H) = ((g : G) : G ⧸ p₂.H); simp
  rw [← hg1, ht]; unfold coboundary2Mult; dsimp only; rw [hm, h12]; ring

/-- Canonical Mackey double-coset tensor product indexed by `DoubleCosetQuot p₁.H p₂.H`. -/
theorem mackey_mul_simple (p₁ p₂ : OstrikPair G) :
    let _ : Fintype (DoubleCosetQuot p₁.H p₂.H) := by classical exact Quotient.fintype _
    ofSimple (Quotient.mk (ostrikSetoid G) p₁) * ofSimple (Quotient.mk (ostrikSetoid G) p₂) =
      ∑ d : DoubleCosetQuot p₁.H p₂.H,
        ofSimple (Quotient.mk (ostrikSetoid G) (mackeyPair p₁ p₂ (Quotient.out d))) := by
  classical
  exact mackey_mul_simple_of_equiv p₁ p₂ Quotient.out
    ⟨fun d₁ d₂ h => by simpa [Quotient.out_eq] using h, fun d => ⟨d, Quotient.out_eq d⟩⟩

/-- 2-dimension `dim₂(H, ψ) = [G : H]` of a simple object of `2Rep(G)`. -/
noncomputable def dim2Simple (s : SimpleTwoRep G) : ℕ :=
  Quotient.lift (fun p : OstrikPair G => p.H.index) (fun p₁ p₂ h => by
    rcases h with ⟨g, hH, _⟩; rw [← hH]; exact (Subgroup.index_map_equiv p₁.H (MulAut.conj g)).symm) s

theorem dim2Simple_pos (s : SimpleTwoRep G) : 0 < dim2Simple s :=
  Quotient.inductionOn s fun p => by
    change 0 < p.H.index; have h := p.H.index_mul_card; have hG : 0 < Nat.card G := Nat.card_pos
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at h; omega

noncomputable def dim2 (x : TwoRepK0 G) : ℕ := x.toFinsupp.sum fun s m => m * dim2Simple s

theorem dim2_ofSimple (s : SimpleTwoRep G) : dim2 (ofSimple s) = dim2Simple s := by
  simp [dim2, ofSimple, Finsupp.sum_single_index]

theorem dim2_add (x y : TwoRepK0 G) : dim2 (x + y) = dim2 x + dim2 y := by
  unfold dim2; exact Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem dim2_sum {ι : Type*} (s : Finset ι) (f : ι → TwoRepK0 G) :
    dim2 (∑ i ∈ s, f i) = ∑ i ∈ s, dim2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dim2]; rfl | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dim2_add, ih]

theorem dim2_ofTwisted (T : TwistedGSet G) : dim2 (ofTwisted T) = @Fintype.card T.X T.finX := by
  classical
  let _ := T.finX
  rcases T.equiv_orbit_sigmaSum with ⟨e, _, _, _, _⟩
  let _ := (TwistedGSet.sigmaSum fun O : TwistedGSet.OrbitQuot T =>
    TwistedGSet.induced (T.pointPair (Quotient.out O))).finX
  have hcard : Fintype.card T.X = ∑ O : TwistedGSet.OrbitQuot T, (T.pointPair (Quotient.out O)).H.index := by
    rw [Fintype.card_congr e]
    change Fintype.card (Σ O : TwistedGSet.OrbitQuot T, G ⧸ (T.pointPair (Quotient.out O)).H) = _
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun O _ => ?_
    rw [← Nat.card_eq_fintype_card]; rfl
  have hcls : ofTwisted T = ∑ O : TwistedGSet.OrbitQuot T, ofSimple (T.orbitSimple O) :=
    TwoRepK0.ext (by rw [toFinsupp_sum]; rfl)
  rw [hcard, hcls, dim2_sum]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [dim2_ofSimple]; conv_lhs => rw [← Quotient.out_eq O]
  rfl

/-- **2-Dimension Ring Homomorphism `dim₂ : K₀(2Rep(G)) →+* ℕ`** with `dim₂(H, ψ) = [G : H]`. -/
noncomputable def dim2Hom : TwoRepK0 G →+* ℕ where
  toFun := dim2
  map_zero' := by simp [dim2]; rfl
  map_add' := dim2_add
  map_one' := by
    change dim2 (ofTwisted (TwistedGSet.unitObj G)) = 1
    rw [dim2_ofTwisted]; exact Fintype.card_punit
  map_mul' x y := by
    classical
    have hsm : ∀ a b : SimpleTwoRep G, dim2 (ofSimple a * ofSimple b) = dim2Simple a * dim2Simple b := fun a b =>
      Quotient.inductionOn₂ a b fun p₁ p₂ => by
        rw [ofSimple_mul_ofSimple, mulSimple_mk, dim2_ofTwisted]
        change Fintype.card ((G ⧸ p₁.H) × (G ⧸ p₂.H)) = p₁.H.index * p₂.H.index
        rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; rfl
    have hsmD : ∀ (n : ℕ) (u : TwoRepK0 G), dim2 (n • u) = n * dim2 u := fun n u => by
      induction n with | zero => simp [dim2]; rfl | succ n ih => rw [succ_nsmul, dim2_add, ih, Nat.succ_mul]
    have hsmL : ∀ (n : ℕ) (u v : TwoRepK0 G), (n • u) * v = n • (u * v) := fun n u v => by
      induction n with | zero => simp | succ n ih => rw [succ_nsmul, right_distrib', ih, succ_nsmul]
    have hsmR : ∀ (n : ℕ) (u v : TwoRepK0 G), u * (n • v) = n • (u * v) := fun n u v => by
      induction n with | zero => simp | succ n ih => rw [succ_nsmul, left_distrib', ih, succ_nsmul]
    conv_lhs => rw [eq_sum_ofSimple x, eq_sum_ofSimple y]
    simp_rw [sum_mul', mul_sum', dim2_sum, hsmL, hsmR, hsmD, hsm]
    have hdx : dim2 x = ∑ a ∈ x.toFinsupp.support, x.toFinsupp a * dim2Simple a := rfl
    have hdy : dim2 y = ∑ b ∈ y.toFinsupp.support, y.toFinsupp b * dim2Simple b := rfl
    rw [hdx, hdy, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring

/-- Canonical embedding `H²(G, U(1)) ↪ SimpleTwoRep G` sending `[ψ] ↦ [(⊤, ψ)]`. -/
def topSimple : H2U1 G → SimpleTwoRep G :=
  Quotient.lift (fun ψ => Quotient.mk (ostrikSetoid G) ⟨⊤, Cocycle2Mult.pullback (Subgroup.subtype ⊤) ψ⟩)
    fun _ _ ⟨ε, hε, heq⟩ => Quotient.sound (ostrikEquiv_of_same_subgroup
      ⟨fun x => ε x.1, fun x => hε x.1, fun a b => heq a.1 b.1⟩)

omit [Fintype G] in
theorem topSimple_injective : Function.Injective (topSimple (G := G)) := fun c₁ c₂ h =>
  Quotient.inductionOn₂ c₁ c₂ (fun ψ₁ ψ₂ h' => Quotient.sound (by
    rcases Quotient.exact h' with ⟨g, _, ε, hε, heq⟩
    have h1 : Is2CohomologousMult (fun a b => ψ₁.val (g⁻¹ * a * g) (g⁻¹ * b * g)) ψ₂.val :=
      ⟨fun a => ε ⟨a, trivial⟩, fun a => hε ⟨a, trivial⟩, fun a b => heq ⟨a, trivial⟩ ⟨b, trivial⟩⟩
    exact is2CohomologousMult_trans (is2CohomologousMult_symm (inner_conj_cohomologous ψ₁ g)) h1)) h

theorem ofSimple_topSimple_one : ofSimple (topSimple (1 : H2U1 G)) = (1 : TwoRepK0 G) := by
  have hi : ofSimple (topSimple (1 : H2U1 G)) = ofTwisted (TwistedGSet.induced ⟨⊤, Cocycle2Mult.pullback (Subgroup.subtype ⊤) 1⟩) :=
    (TwoRepK0.ext (TwistedGSet.classOf_induced _)).symm
  rw [hi]; apply TwoRepK0.ext
  change (TwistedGSet.induced _).classOf = (TwistedGSet.unitObj G).classOf
  apply TwistedGSet.classOf_eq_of_equiv
  refine ⟨{ toFun := fun _ => PUnit.unit, invFun := fun _ => ((1 : G) : G ⧸ (⊤ : Subgroup G))
            left_inv := fun q => Quotient.inductionOn' q fun g => by
              change ((1 : G) : G ⧸ (⊤ : Subgroup G)) = ((g : G) : G ⧸ (⊤ : Subgroup G)); rw [QuotientGroup.eq]; trivial
            right_inv := fun _ => rfl },
    fun _ _ => 1, fun _ _ => rfl, fun _ _ => by simp, fun _ _ _ => by
      change (1 : ℂ) = (1 : ℂ) * 1 * 1 * star 1; simp⟩

theorem ofSimple_topSimple_mul (c₁ c₂ : H2U1 G) :
    ofSimple (topSimple c₁) * ofSimple (topSimple c₂) = ofSimple (topSimple (c₁ * c₂)) :=
  Quotient.inductionOn₂ c₁ c₂ fun ψ₁ ψ₂ => by
    have hbij : Function.Bijective (fun _ : Unit => Quotient.mk (doubleCosetSetoid (⊤ : Subgroup G) ⊤) (1 : G)) :=
      ⟨fun _ _ _ => rfl, fun d => Quotient.inductionOn d fun g => ⟨(), Quotient.sound ⟨g, trivial, 1, trivial, by simp⟩⟩⟩
    change ofSimple (Quotient.mk (ostrikSetoid G) ⟨⊤, Cocycle2Mult.pullback (Subgroup.subtype ⊤) ψ₁⟩) *
      ofSimple (Quotient.mk (ostrikSetoid G) ⟨⊤, Cocycle2Mult.pullback (Subgroup.subtype ⊤) ψ₂⟩) = _
    rw [mackey_mul_simple_of_equiv _ _ (fun _ : Unit => (1 : G)) hbij, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul]
    congr 1; apply Quotient.sound
    have hH : conjSubgroup (1 : G) (mackeyPair ⟨⊤, Cocycle2Mult.pullback (Subgroup.subtype ⊤) ψ₁⟩
        ⟨⊤, Cocycle2Mult.pullback (Subgroup.subtype ⊤) ψ₂⟩ 1).H = ⊤ := by ext x; simp [mackeyPair, mem_conjSubgroup_iff]
    refine ⟨1, hH, fun _ => 1, fun _ => by simp, fun _ _ => by
      simp [mackeyPair, Cocycle2Mult.pullback, conjCocycle, coboundary2Mult]; rfl⟩

/-- **Exact Invertibility Classification:** An element of `K₀(2Rep(G))` is invertible iff it is
a simple SPT surface `[(⊤, ψ)]` (`H = ⊤`, `dim₂ = 1`). -/
theorem invertible_iff_top_subgroup (x : TwoRepK0 G) :
    (∃ y : TwoRepK0 G, x * y = 1) ↔ ∃ c : H2U1 G, x = ofSimple (topSimple c) := by
  classical
  constructor
  · rintro ⟨y, hxy⟩
    have hd : dim2 x = 1 := Nat.eq_one_of_mul_eq_one_right (n := dim2 y) (by
      change dim2Hom x * dim2Hom y = 1; rw [← dim2Hom.map_mul, hxy, dim2Hom.map_one])
    have hsupp : x.toFinsupp.support.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : x = 0 := TwoRepK0.ext (Finsupp.support_eq_empty.mp h)
      rw [h0] at hd; exact absurd hd (by change ¬dim2Hom (0 : TwoRepK0 G) = 1; rw [dim2Hom.map_zero]; decide)
    rcases hsupp with ⟨s, hs⟩
    have hm_pos : 0 < x.toFinsupp s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
    have hle : x.toFinsupp s * dim2Simple s ≤ dim2 x :=
      Finset.single_le_sum (f := fun a => x.toFinsupp a * dim2Simple a) (fun _ _ => Nat.zero_le _) hs
    have hdim_s : dim2Simple s = 1 := by have := dim2Simple_pos s; nlinarith
    have hm_eq : x.toFinsupp s = 1 := by nlinarith
    have huniq : ∀ t ∈ x.toFinsupp.support, t = s := fun t ht => by
      by_contra hne
      have hsum2 : x.toFinsupp s * dim2Simple s + x.toFinsupp t * dim2Simple t ≤ dim2 x := by
        have hsub : ({s, t} : Finset (SimpleTwoRep G)) ⊆ x.toFinsupp.support := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        have := Finset.sum_le_sum_of_subset (f := fun a => x.toFinsupp a * dim2Simple a) hsub
        rwa [Finset.sum_pair (Ne.symm hne)] at this
      have ht_pos : 0 < x.toFinsupp t := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ht)
      have := dim2Simple_pos t; nlinarith
    have hx_eq : x = ofSimple s := by
      apply TwoRepK0.ext; ext t
      by_cases ht : t = s
      · subst ht; simp [ofSimple, hm_eq]
      · have h0t : x.toFinsupp t = 0 := by
          by_contra hne; exact ht (huniq t (Finsupp.mem_support_iff.mpr hne))
        simp [ofSimple, ht, h0t]
    refine Quotient.inductionOn s (fun p hp hxs => ?_) hdim_s hx_eq
    have htop : p.H = ⊤ := Subgroup.index_eq_one.mp hp
    let ψG : Cocycle2Mult G :=
      { val := fun a b => p.ψ.val ⟨a, htop ▸ trivial⟩ ⟨b, htop ▸ trivial⟩
        isCocycle := ⟨fun _ _ => p.ψ.isCocycle.unit _ _, fun _ => p.ψ.isCocycle.norm_left _,
          fun _ => p.ψ.isCocycle.norm_right _, fun _ _ _ => p.ψ.isCocycle.cocycle _ _ _⟩ }
    refine ⟨Quotient.mk (cocycle2Setoid G) ψG, ?_⟩
    rw [hxs]; congr 1; apply Quotient.sound
    refine ⟨1, by ext z; simp [mem_conjSubgroup_iff, htop], fun _ => 1, fun _ => by simp, fun _ _ => ?_⟩
    simp [ψG, Cocycle2Mult.pullback, coboundary2Mult]
  · rintro ⟨c, rfl⟩
    exact ⟨ofSimple (topSimple c⁻¹), by rw [ofSimple_topSimple_mul, mul_inv_cancel, ofSimple_topSimple_one]⟩

/-- A simple object `[(H, ψ)]` is invertible in `2Rep(G)` iff `H = ⊤`. -/
theorem simpleTwoRep_invertible_iff (p : OstrikPair G) :
    (∃ y : TwoRepK0 G, ofSimple (Quotient.mk (ostrikSetoid G) p) * y = 1) ↔ p.H = ⊤ := by
  rw [invertible_iff_top_subgroup]; constructor
  · rintro ⟨c, hc⟩
    have hd : dim2Simple (Quotient.mk (ostrikSetoid G) p) = dim2Simple (topSimple c) := by
      rw [← dim2_ofSimple, hc, dim2_ofSimple]
    have htop : dim2Simple (topSimple c) = 1 := Quotient.inductionOn c fun _ => Subgroup.index_top
    exact Subgroup.index_eq_one.mp (hd.trans htop)
  · intro htop
    let ψG : Cocycle2Mult G :=
      { val := fun a b => p.ψ.val ⟨a, htop ▸ trivial⟩ ⟨b, htop ▸ trivial⟩
        isCocycle := ⟨fun _ _ => p.ψ.isCocycle.unit _ _, fun _ => p.ψ.isCocycle.norm_left _,
          fun _ => p.ψ.isCocycle.norm_right _, fun _ _ _ => p.ψ.isCocycle.cocycle _ _ _⟩ }
    refine ⟨Quotient.mk (cocycle2Setoid G) ψG, ?_⟩
    congr 1; apply Quotient.sound
    refine ⟨1, by ext z; simp [mem_conjSubgroup_iff, htop], fun _ => 1, fun _ => by simp, fun _ _ => ?_⟩
    simp [ψG, Cocycle2Mult.pullback, coboundary2Mult]

/-- **Invertible-Surface Group Isomorphism:** `(TwoRepK0 G)ˣ ≃* H2U1 G`. -/
noncomputable def unitsEquivH2 : (TwoRepK0 G)ˣ ≃* H2U1 G := by
  classical
  let fwd : H2U1 G →* (TwoRepK0 G)ˣ :=
    { toFun := fun c => ⟨ofSimple (topSimple c), ofSimple (topSimple c⁻¹),
        by rw [ofSimple_topSimple_mul, mul_inv_cancel, ofSimple_topSimple_one],
        by rw [ofSimple_topSimple_mul, inv_mul_cancel, ofSimple_topSimple_one]⟩
      map_one' := Units.ext ofSimple_topSimple_one
      map_mul' := fun c₁ c₂ => Units.ext (ofSimple_topSimple_mul c₁ c₂).symm }
  have hbij : Function.Bijective fwd :=
    ⟨fun c₁ c₂ h => topSimple_injective (by
        have hv : ofSimple (topSimple c₁) = ofSimple (topSimple c₂) := congrArg Units.val h
        have h1 : (ofSimple (topSimple c₁)).toFinsupp (topSimple c₁) = (ofSimple (topSimple c₂)).toFinsupp (topSimple c₁) :=
          congrArg (fun x : TwoRepK0 G => x.toFinsupp (topSimple c₁)) hv
        simp only [ofSimple, Finsupp.single_eq_same] at h1
        by_contra hne; rw [Finsupp.single_apply, if_neg (Ne.symm hne)] at h1; exact one_ne_zero h1),
     fun u => by
       rcases (invertible_iff_top_subgroup u.val).mp ⟨u.inv, u.val_inv⟩ with ⟨c, hc⟩
       exact ⟨c, Units.ext hc.symm⟩⟩
  exact (MulEquiv.ofBijective fwd hbij).symm

end TwoRepK0
end EverythingIsALie.GeneralizedSymmetries.TwoRepG
