/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterOrbits
import SymmetryPhysics.LatticeGauge.LatticeQCD.WilsonDiracAlgebra4D

/-!
# Even Grassmann Commutative Subalgebra, Matthews–Salam Factorization & Monomial Symmetries

Builds the Grassmann algebra infrastructure on 4D open boxes `L : Fin 4 → ℕ`:

1. **Commutative Subalgebra of Even Grassmann Elements (`EvenGrassmann`, `evenProd`):**
   Provides a `CommRing` instance on `{ a : Grassmann m // IsEven a }`, enabling native
   commutative `Finset.prod` manipulations (`Finset.prod_add`, `Finset.prod_biUnion`, etc.).
2. **Multi-Flavor Matthews–Salam Factorization (`qBar`, `qPsi`, `massAt`, `linkHoppingG`,
   `wilsonDirac_det_pow_eq_berezinInt`):**
   Proves `((wilsonDirac U κ).det) ^ Nf = berezinInt (gExp massAll * (∏ e, gExpEven (linkHoppingEven e (U e) κ)).1)`.
3. **Unitary Monomial Pair Automorphisms (`monomialPairAut`, `berezinInt_monomialPairAut`,
   `refl1GrassAut`, `refl2GrassAut`, `conjKGrassAut`):**
   Exact Berezin-integral-preserving realizations of transverse reflections `S₁, S₂` and
   reality conjugation `K = γ₀ γ₂`, with exact covariance of `linkHoppingG`, `fwdHopG`, `bwdHopG`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Grassmann
open SymmetryPhysics.LatticeGauge.FradkinShenkerSUN
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Commutative Subalgebra of Even Grassmann Elements -/

section EvenGrassmannAlg

lemma isEven_mul {m : ℕ} {a b : Grassmann m} (ha : IsEven a) (hb : IsEven b) : IsEven (a * b) := by
  intro U hU; rw [mul_apply]; refine Finset.sum_eq_zero fun S hS => ?_
  have hcard : (U \ S).card + S.card = U.card := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hS)
  by_cases hSodd : Odd S.card
  · rw [ha S hSodd, mul_zero, zero_mul]
  · rw [hb (U \ S) (by rw [Nat.not_odd_iff_even] at hSodd; obtain ⟨k, hk⟩ := hSodd; obtain ⟨j, hj⟩ := hU; exact ⟨j - k, by omega⟩), mul_zero]

lemma isEven_sub {m : ℕ} {a b : Grassmann m} (ha : IsEven a) (hb : IsEven b) : IsEven (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

lemma isEven_pow {m : ℕ} {a : Grassmann m} (ha : IsEven a) : ∀ k : ℕ, IsEven (a ^ k)
  | 0 => isEven_one
  | k + 1 => by rw [pow_succ]; exact isEven_mul (isEven_pow ha k) ha

lemma isEven_gExp {m : ℕ} {a : Grassmann m} (ha : IsEven a) : IsEven (gExp a) :=
  IsEven.sum fun k _ => (isEven_pow ha k).smul _

/-- The commutative subring of even elements in `Grassmann m`. -/
def EvenGrassmann (m : ℕ) := { a : Grassmann m // IsEven a }

namespace EvenGrassmann
variable {m : ℕ}

lemma ext {a b : EvenGrassmann m} (h : a.1 = b.1) : a = b := Subtype.ext h

instance : Zero (EvenGrassmann m) := ⟨⟨0, isEven_zero⟩⟩
instance : One (EvenGrassmann m) := ⟨⟨1, isEven_one⟩⟩
instance : Add (EvenGrassmann m) := ⟨fun a b => ⟨a.1 + b.1, a.2.add b.2⟩⟩
instance : Neg (EvenGrassmann m) := ⟨fun a => ⟨-a.1, a.2.neg⟩⟩
instance : Sub (EvenGrassmann m) := ⟨fun a b => ⟨a.1 - b.1, isEven_sub a.2 b.2⟩⟩
instance : Mul (EvenGrassmann m) := ⟨fun a b => ⟨a.1 * b.1, isEven_mul a.2 b.2⟩⟩
instance : SMul ℂ (EvenGrassmann m) := ⟨fun c a => ⟨c • a.1, a.2.smul c⟩⟩

@[simp] lemma val_zero : (0 : EvenGrassmann m).1 = 0 := rfl
@[simp] lemma val_one : (1 : EvenGrassmann m).1 = 1 := rfl
@[simp] lemma val_add (a b : EvenGrassmann m) : (a + b).1 = a.1 + b.1 := rfl
@[simp] lemma val_neg (a : EvenGrassmann m) : (-a).1 = -a.1 := rfl
@[simp] lemma val_sub (a b : EvenGrassmann m) : (a - b).1 = a.1 - b.1 := rfl
@[simp] lemma val_mul (a b : EvenGrassmann m) : (a * b).1 = a.1 * b.1 := rfl
@[simp] lemma val_smul (c : ℂ) (a : EvenGrassmann m) : (c • a).1 = c • a.1 := rfl

instance : CommRing (EvenGrassmann m) where
  add_assoc a b c := ext (add_assoc a.1 b.1 c.1)
  zero_add a := ext (zero_add a.1)
  add_zero a := ext (add_zero a.1)
  add_comm a b := ext (add_comm a.1 b.1)
  neg_add_cancel a := ext (neg_add_cancel a.1)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.1 b.1)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := ext (mul_assoc a.1 b.1 c.1)
  one_mul a := ext (one_mul a.1)
  mul_one a := ext (mul_one a.1)
  left_distrib a b c := ext (left_distrib a.1 b.1 c.1)
  right_distrib a b c := ext (right_distrib a.1 b.1 c.1)
  zero_mul a := ext (zero_mul a.1)
  mul_zero a := ext (mul_zero a.1)
  mul_comm a b := ext (a.2.commute b.1)

lemma val_sum {ι : Type*} (s : Finset ι) (f : ι → EvenGrassmann m) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, val_add, ih]

/-- Exponential inside `EvenGrassmann m`. -/
def gExpE (a : EvenGrassmann m) : EvenGrassmann m := ⟨gExp a.1, isEven_gExp a.2⟩

@[simp] lemma val_gExpE (a : EvenGrassmann m) : (gExpE a).1 = gExp a.1 := rfl
lemma gExpE_zero : gExpE (0 : EvenGrassmann m) = 1 := ext gExp_zero
lemma gExpE_add {a b : EvenGrassmann m} (ha0 : a.1 ∅ = 0) (hb0 : b.1 ∅ = 0) :
    gExpE (a + b) = gExpE a * gExpE b := ext (gExp_add ha0 hb0 (a.2.mul_comm b.1))

lemma gExpE_sum {ι : Type*} (s : Finset ι) (f : ι → EvenGrassmann m) (h0 : ∀ i ∈ s, (f i).1 ∅ = 0) :
    gExpE (∑ i ∈ s, f i) = ∏ i ∈ s, gExpE (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gExpE_zero]
  | insert i s hi ih =>
    have hs0 : (∑ j ∈ s, f j).1 ∅ = 0 := by
      rw [val_sum, Grassmann.sum_apply]
      exact Finset.sum_eq_zero fun j hj => h0 j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi, gExpE_add (h0 i (Finset.mem_insert_self _ _)) hs0,
      ih fun j hj => h0 j (Finset.mem_insert_of_mem hj)]

end EvenGrassmann
end EvenGrassmannAlg

/-! ### 2. Multi-Flavor Grassmann QCD Algebra & Matthews–Salam Factorization -/

section GrassmannQCD
variable {L : Fin 4 → ℕ} {Nf N : ℕ}

abbrev QIdx (L : Fin 4 → ℕ) (Nf N : ℕ) := Site4D L × Fin Nf × Fin 4 × Fin N
def nQ (L : Fin 4 → ℕ) (Nf N : ℕ) : ℕ := Fintype.card (QIdx L Nf N)
def qcdEquiv (L : Fin 4 → ℕ) (Nf N : ℕ) : QIdx L Nf N ≃ Fin (nQ L Nf N) := Fintype.equivFin (QIdx L Nf N)

def qBar (x : Site4D L) (f : Fin Nf) (α : Fin 4) (a : Fin N) : Grassmann (2 * nQ L Nf N) :=
  psiBar (qcdEquiv L Nf N (x, f, α, a))
def qPsi (x : Site4D L) (f : Fin Nf) (α : Fin 4) (a : Fin N) : Grassmann (2 * nQ L Nf N) :=
  psi (qcdEquiv L Nf N (x, f, α, a))

def massAt (x : Site4D L) : Grassmann (2 * nQ L Nf N) :=
  ∑ f : Fin Nf, ∑ α : Fin 4, ∑ a : Fin N, qBar x f α a * qPsi x f α a
def massOn (S : Finset (Site4D L)) : Grassmann (2 * nQ L Nf N) :=
  ∑ x ∈ S, massAt (Nf := Nf) (N := N) x
def massAll (L : Fin 4 → ℕ) (Nf N : ℕ) : Grassmann (2 * nQ L Nf N) :=
  massOn (L := L) (Nf := Nf) (N := N) Finset.univ

lemma isEven_massAt (x : Site4D L) : IsEven (massAt (Nf := Nf) (N := N) x) :=
  IsEven.sum fun _ _ => IsEven.sum fun _ _ => IsEven.sum fun _ _ => isEven_psiBar_mul_psi _ _
lemma isEven_massOn (S : Finset (Site4D L)) : IsEven (massOn (Nf := Nf) (N := N) S) :=
  IsEven.sum fun _ _ => isEven_massAt _

def fwdHopG (e : Link4D L) (u : CompactSU N) (κ : ℝ) : Grassmann (2 * nQ L Nf N) :=
  let x := e.2.1; let y := stepSite x e.1 e.2.2
  ∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
    (-(κ : ℂ) * stepSpinMat (e.1, false) α β * u.1 a b) • (qBar x f α a * qPsi y f β b)

def bwdHopG (e : Link4D L) (u : CompactSU N) (κ : ℝ) : Grassmann (2 * nQ L Nf N) :=
  let x := e.2.1; let y := stepSite x e.1 e.2.2
  ∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
    (-(κ : ℂ) * stepSpinMat (e.1, true) α β * (star u.1) a b) • (qBar y f α a * qPsi x f β b)

def linkHoppingG (e : Link4D L) (u : CompactSU N) (κ : ℝ) : Grassmann (2 * nQ L Nf N) :=
  fwdHopG (Nf := Nf) e u κ + bwdHopG (Nf := Nf) e u κ

lemma isEven_fwdHopG (e : Link4D L) (u : CompactSU N) (κ : ℝ) : IsEven (fwdHopG (Nf := Nf) e u κ) :=
  IsEven.sum fun _ _ => IsEven.sum fun _ _ => IsEven.sum fun _ _ =>
    IsEven.sum fun _ _ => IsEven.sum fun _ _ => (isEven_psiBar_mul_psi _ _).smul _

lemma isEven_bwdHopG (e : Link4D L) (u : CompactSU N) (κ : ℝ) : IsEven (bwdHopG (Nf := Nf) e u κ) :=
  IsEven.sum fun _ _ => IsEven.sum fun _ _ => IsEven.sum fun _ _ =>
    IsEven.sum fun _ _ => IsEven.sum fun _ _ => (isEven_psiBar_mul_psi _ _).smul _

lemma isEven_linkHoppingG (e : Link4D L) (u : CompactSU N) (κ : ℝ) : IsEven (linkHoppingG (Nf := Nf) e u κ) :=
  (isEven_fwdHopG e u κ).add (isEven_bwdHopG e u κ)

def linkHoppingE (e : Link4D L) (u : CompactSU N) (κ : ℝ) : EvenGrassmann (2 * nQ L Nf N) :=
  ⟨linkHoppingG (Nf := Nf) e u κ, isEven_linkHoppingG e u κ⟩

lemma fwdHopG_empty (e : Link4D L) (u : CompactSU N) (κ : ℝ) : (fwdHopG (Nf := Nf) e u κ) ∅ = 0 := by
  simp [fwdHopG, qBar, qPsi, psiBar_mul_psi_empty]
lemma bwdHopG_empty (e : Link4D L) (u : CompactSU N) (κ : ℝ) : (bwdHopG (Nf := Nf) e u κ) ∅ = 0 := by
  simp [bwdHopG, qBar, qPsi, psiBar_mul_psi_empty]
lemma linkHoppingG_empty (e : Link4D L) (u : CompactSU N) (κ : ℝ) : (linkHoppingG (Nf := Nf) e u κ) ∅ = 0 := by
  simp [linkHoppingG, fwdHopG_empty, bwdHopG_empty]

private lemma stepSite_eq_step4D' (v : Site4D L) (μ : Fin 4) (h : (v μ).1 < L μ) :
    stepSite v μ h = step4D v μ h :=
  funext fun ρ => by by_cases hρ : ρ = μ <;> simp [stepSite, step4D, hρ]

private lemma sum_comm_3 {α β γ δ G : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid G]
    (F : α → β → γ → δ → G) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, F a b c d)
      = ∑ a, ∑ b, ∑ d, ∑ c, F a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, F a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := Finset.sum_comm

private lemma link_sum_eq {L : Fin 4 → ℕ} {G : Type*} [AddCommMonoid G] (F : Link4D L → G) :
    (∑ e : Link4D L, F e) = ∑ μ : Fin 4, ∑ x : Site4D L, if h : (x μ).1 < L μ then F ⟨μ, ⟨x, h⟩⟩ else 0 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun μ _ => ?_
  symm; rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_bij (fun x _ => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : {v : Site4D L // (v μ).1 < L μ} => z.1) h))
    (fun y _ => ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ => rfl)

private lemma wilsonHopping_action_gen {L : Fin 4 → ℕ} {Nf N : ℕ} {G : Type*} [AddCommMonoid G] [Module ℂ G]
    (B : Site4D L → Fin Nf → Fin 4 → Fin N → Site4D L → Fin 4 → Fin N → G)
    (U : Config4D N L) (κ : ℝ) :
    (∑ x : Site4D L, ∑ f : Fin Nf, ∑ α : Fin 4, ∑ a : Fin N, ∑ y : Site4D L, ∑ β : Fin 4, ∑ b : Fin N,
      (-(κ : ℂ) * wilsonHopping U (x, α, a) (y, β, b)) • B x f α a y β b) =
    ∑ e : Link4D L,
      ((∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
          (-(κ : ℂ) * stepSpinMat (e.1, false) α β * (U e).1 a b) • B e.2.1 f α a (stepSite e.2.1 e.1 e.2.2) β b) +
       (∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
          (-(κ : ℂ) * stepSpinMat (e.1, true) α β * (star (U e).1) a b) • B (stepSite e.2.1 e.1 e.2.2) f α a e.2.1 β b)) := by
  have hinner : ∀ x f α a,
      (∑ y : Site4D L, ∑ β : Fin 4, ∑ b : Fin N, (-(κ : ℂ) * wilsonHopping U (x, α, a) (y, β, b)) • B x f α a y β b) =
      (∑ μ : Fin 4, if h : (x μ).1 < L μ then ∑ β : Fin 4, ∑ b : Fin N,
        (-(κ : ℂ) * stepSpinMat (μ, false) α β * (U ⟨μ, ⟨x, h⟩⟩).1 a b) • B x f α a (stepSite x μ h) β b else 0) +
      (∑ μ : Fin 4, ∑ y : Site4D L, if h : (y μ).1 < L μ then if x = stepSite y μ h then ∑ β : Fin 4, ∑ b : Fin N,
        (-(κ : ℂ) * stepSpinMat (μ, true) α β * (star (U ⟨μ, ⟨y, h⟩⟩).1) a b) • B (stepSite y μ h) f α a y β b else 0 else 0) := fun x f α a => by
    have hstep : ∀ y β b, (-(κ : ℂ) * wilsonHopping U (x, α, a) (y, β, b)) • B x f α a y β b =
        (∑ μ : Fin 4, (-(κ : ℂ) * if h : (x μ).1 < L μ then if y = stepSite x μ h then (stepSpinMat (μ, false) α β * (U ⟨μ, ⟨x, h⟩⟩).1 a b) else 0 else 0) • B x f α a y β b) +
        (∑ μ : Fin 4, (-(κ : ℂ) * if h : (y μ).1 < L μ then if x = stepSite y μ h then (stepSpinMat (μ, true) α β * (star (U ⟨μ, ⟨y, h⟩⟩).1) a b) else 0 else 0) • B x f α a y β b) := fun y β b => by
      rw [← Finset.sum_add_distrib]
      change (-(κ : ℂ) * (∑ μ : Fin 4, wilsonHoppingDir U μ) (x, α, a) (y, β, b)) • _ = _
      rw [Matrix.sum_apply, Finset.mul_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun μ _ => by
        simp only [wilsonHoppingDir, mul_add, add_smul, stepSite_eq_step4D', stepSpinMat, Bool.false_eq_true, ↓reduceIte, mkLink4D]
    simp_rw [hstep, Finset.sum_add_distrib]; congr 1
    · rw [sum_comm_3]; refine Finset.sum_congr rfl fun μ _ => ?_
      by_cases h : (x μ).1 < L μ
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single (stepSite x μ h) (fun y _ hy => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hy])
          (fun hm => absurd (Finset.mem_univ _) hm)]
        simp only [↓reduceIte, mul_assoc]
      · simp [h]
    · rw [sum_comm_3]; refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : (y μ).1 < L μ
      · by_cases hx : x = stepSite y μ h
        · subst hx; simp only [h, ↓reduceDIte, ↓reduceIte, mul_assoc]
        · simp [h, hx]
      · simp [h]
  simp_rw [hinner, Finset.sum_add_distrib]; congr 1
  · rw [link_sum_eq]
    trans ∑ x : Site4D L, ∑ μ : Fin 4, if h : (x μ).1 < L μ then ∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
        (-(κ : ℂ) * stepSpinMat (μ, false) α β * (U ⟨μ, ⟨x, h⟩⟩).1 a b) • B x f α a (stepSite x μ h) β b else 0
    · refine Finset.sum_congr rfl fun x _ => ?_; rw [sum_comm_3]; refine Finset.sum_congr rfl fun μ _ => ?_
      by_cases h : (x μ).1 < L μ
      · simp only [h, ↓reduceDIte]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · simp [h]
    · exact Finset.sum_comm
  · rw [link_sum_eq]
    trans ∑ x : Site4D L, ∑ μ : Fin 4, ∑ y : Site4D L, if h : (y μ).1 < L μ then if x = stepSite y μ h then
        ∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
          (-(κ : ℂ) * stepSpinMat (μ, true) α β * (star (U ⟨μ, ⟨y, h⟩⟩).1) a b) • B (stepSite y μ h) f α a y β b else 0 else 0
    · refine Finset.sum_congr rfl fun x _ => ?_; rw [sum_comm_3]; refine Finset.sum_congr rfl fun μ _ => ?_
      rw [sum_comm_3]; refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : (y μ).1 < L μ
      · by_cases hx : x = stepSite y μ h
        · simp only [h, hx, ↓reduceDIte, ↓reduceIte]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · simp [h, hx]
      · simp [h]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : (y μ).1 < L μ
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single (stepSite y μ h) (fun _ _ hx => if_neg hx) (fun hm => absurd (Finset.mem_univ _) hm), if_pos rfl]
      · simp [h]

private lemma wilsonDirac_action_gen {L : Fin 4 → ℕ} {Nf N : ℕ} {G : Type*} [AddCommMonoid G] [Module ℂ G]
    (B : Site4D L → Fin Nf → Fin 4 → Fin N → Site4D L → Fin 4 → Fin N → G)
    (U : Config4D N L) (κ : ℝ) :
    (∑ x : Site4D L, ∑ f : Fin Nf, ∑ α : Fin 4, ∑ a : Fin N, ∑ y : Site4D L, ∑ β : Fin 4, ∑ b : Fin N,
      wilsonDirac U κ (x, α, a) (y, β, b) • B x f α a y β b) =
    (∑ x : Site4D L, ∑ f : Fin Nf, ∑ α : Fin 4, ∑ a : Fin N, B x f α a x α a) +
    ∑ e : Link4D L,
      ((∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
          (-(κ : ℂ) * stepSpinMat (e.1, false) α β * (U e).1 a b) • B e.2.1 f α a (stepSite e.2.1 e.1 e.2.2) β b) +
       (∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
          (-(κ : ℂ) * stepSpinMat (e.1, true) α β * (star (U e).1) a b) • B (stepSite e.2.1 e.1 e.2.2) f α a e.2.1 β b)) := by
  have hsplit : ∀ x f α a y β b, wilsonDirac U κ (x, α, a) (y, β, b) • B x f α a y β b =
      ((1 : Matrix (FermionIdx L N) (FermionIdx L N) ℂ) (x, α, a) (y, β, b)) • B x f α a y β b +
      (-(κ : ℂ) * wilsonHopping U (x, α, a) (y, β, b)) • B x f α a y β b := fun x f α a y β b => by
    simp only [wilsonDirac, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_add_neg, neg_mul, add_smul]
  simp_rw [hsplit, Finset.sum_add_distrib]; congr 1
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single x (fun y _ hyx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hyx])
          (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single α (fun β _ hβα => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hβα])
          (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · rw [← Finset.sum_add_distrib]; exact wilsonHopping_action_gen B U κ

/-- **Exact Multi-Flavor Matthews–Salam Representation:**
`((wilsonDirac U κ).det) ^ Nf = berezinInt (gExp massAll * (∏ e, gExpEven (linkHoppingEven e (U e) κ)).1)`. -/
theorem wilsonDirac_det_pow_eq_berezinInt (U : Config4D N L) (κ : ℝ) :
    (wilsonDirac U κ).det ^ Nf =
      berezinInt (gExp (massAll L Nf N) *
        (∏ e : Link4D L, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) e (U e) κ)).1) := by
  let eBlock : FermionIdx L N × Fin Nf ≃ QIdx L Nf N :=
    { toFun := fun ⟨⟨x, α, a⟩, f⟩ => (x, f, α, a)
      invFun := fun ⟨x, f, α, a⟩ => ((x, α, a), f)
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  let Dblock : Matrix (FermionIdx L N × Fin Nf) (FermionIdx L N × Fin Nf) ℂ :=
    Matrix.blockDiagonal (fun _ : Fin Nf => wilsonDirac U κ)
  let eqAll : FermionIdx L N × Fin Nf ≃ Fin (nQ L Nf N) := eBlock.trans (qcdEquiv L Nf N)
  let M : Matrix (Fin (nQ L Nf N)) (Fin (nQ L Nf N)) ℂ := Matrix.reindex eqAll eqAll Dblock
  have hdet : M.det = (wilsonDirac U κ).det ^ Nf := by
    rw [Matrix.det_reindex_self, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hdet, ← berezinInt_exp_fermionAction M]
  have hMentry : ∀ (x y : Site4D L) (f g : Fin Nf) (α β : Fin 4) (a b : Fin N),
      M (qcdEquiv L Nf N (x, f, α, a)) (qcdEquiv L Nf N (y, g, β, b)) =
        if f = g then wilsonDirac U κ (x, α, a) (y, β, b) else 0 := fun x y f g α β a b => by
    have h1 : eqAll.symm (qcdEquiv L Nf N (x, f, α, a)) = ((x, α, a), f) := by
      apply eqAll.injective; simp [eqAll, eBlock]
    have h2 : eqAll.symm (qcdEquiv L Nf N (y, g, β, b)) = ((y, β, b), g) := by
      apply eqAll.injective; simp [eqAll, eBlock]
    change Dblock (eqAll.symm (qcdEquiv L Nf N (x, f, α, a))) (eqAll.symm (qcdEquiv L Nf N (y, g, β, b))) = _
    rw [h1, h2]; simp only [Dblock, Matrix.blockDiagonal_apply]
  have hact : fermionAction M = massAll L Nf N + ∑ e : Link4D L, linkHoppingG (Nf := Nf) e (U e) κ := by
    unfold fermionAction
    rw [Fintype.sum_equiv (qcdEquiv L Nf N).symm _
      (fun p => ∑ q : QIdx L Nf N, M (qcdEquiv L Nf N p) (qcdEquiv L Nf N q) • (psiBar (qcdEquiv L Nf N p) * psi (qcdEquiv L Nf N q)))
      (fun i => Fintype.sum_equiv (qcdEquiv L Nf N).symm _ _ fun j => by simp)]
    simp_rw [Fintype.sum_prod_type]
    have hcollapse : ∀ x f α a,
        (∑ y : Site4D L, ∑ g : Fin Nf, ∑ β : Fin 4, ∑ b : Fin N,
          M (qcdEquiv L Nf N (x, f, α, a)) (qcdEquiv L Nf N (y, g, β, b)) • (qBar x f α a * qPsi y g β b)) =
        ∑ y : Site4D L, ∑ β : Fin 4, ∑ b : Fin N,
          wilsonDirac U κ (x, α, a) (y, β, b) • (qBar x f α a * qPsi y f β b) := fun x f α a =>
      Finset.sum_congr rfl fun y _ => by
        rw [Finset.sum_eq_single f (fun g _ hgf => Finset.sum_eq_zero fun β _ => Finset.sum_eq_zero fun b _ => by
          rw [hMentry, if_neg hgf.symm, zero_smul]) (fun h => absurd (Finset.mem_univ _) h)]
        exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun b _ => by rw [hMentry, if_pos rfl]
    change ∑ x : Site4D L, ∑ f : Fin Nf, ∑ α : Fin 4, ∑ a : Fin N,
        ∑ y : Site4D L, ∑ g : Fin Nf, ∑ β : Fin 4, ∑ b : Fin N,
          M (qcdEquiv L Nf N (x, f, α, a)) (qcdEquiv L Nf N (y, g, β, b)) • (qBar x f α a * qPsi y g β b) = _
    trans ∑ x : Site4D L, ∑ f : Fin Nf, ∑ α : Fin 4, ∑ a : Fin N,
        ∑ y : Site4D L, ∑ β : Fin 4, ∑ b : Fin N, wilsonDirac U κ (x, α, a) (y, β, b) • (qBar x f α a * qPsi y f β b)
    · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun f _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun a _ => hcollapse x f α a
    · exact wilsonDirac_action_gen (fun x f α a y β b => qBar x f α a * qPsi y f β b) U κ
  have hmass0 : massAll L Nf N ∅ = 0 := by
    simp [massAll, massOn, massAt, qBar, qPsi, psiBar_mul_psi_empty]
  have hhop0 : (∑ e : Link4D L, linkHoppingG (Nf := Nf) e (U e) κ) ∅ = 0 := by
    rw [Grassmann.sum_apply]; exact Finset.sum_eq_zero fun e _ => linkHoppingG_empty e (U e) κ
  rw [hact, gExp_add hmass0 hhop0 ((isEven_massOn _).mul_comm _)]
  congr 1; congr 1
  rw [← EvenGrassmann.gExpE_sum Finset.univ _ (fun e _ => linkHoppingG_empty e (U e) κ),
    EvenGrassmann.val_gExpE, EvenGrassmann.val_sum]; rfl

theorem wilsonDirac_det_re_pow_eq_berezinInt (U : Config4D N L) (κ : ℝ) :
    (((wilsonDirac U κ).det.re ^ Nf : ℝ) : ℂ) =
      berezinInt (gExp (massAll L Nf N) *
        (∏ e : Link4D L, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) e (U e) κ)).1) := by
  rw [Complex.ofReal_pow, ← wilsonDirac_det_eq_ofReal, wilsonDirac_det_pow_eq_berezinInt]

end GrassmannQCD

/-! ### 3. Unitary Monomial Pair Automorphisms & Exact Symmetries -/

section MonomialAut

/-- Unitary monomial paired-variable automorphism `ψ̄_i ↦ c_i ψ̄_{pPerm i}`, `ψ_i ↦ c_i* ψ_{pPerm i}`. -/
def monomialPairAut {n : ℕ} (pPerm : Equiv.Perm (Fin n)) (c : Fin n → ℂ) :
    Grassmann (2 * n) →ₐ[ℂ] Grassmann (2 * n) :=
  evalOdd (fun r : Fin (2 * n) =>
    if r.1 % 2 = 0 then c ⟨r.1 / 2, by omega⟩ • psiBar (pPerm ⟨r.1 / 2, by omega⟩)
    else star (c ⟨r.1 / 2, by omega⟩) • psi (pPerm ⟨r.1 / 2, by omega⟩))
    (fun r => by split_ifs <;> simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm])
    (fun r s => by
      split_ifs <;>
        (simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← neg_smul, psiBar, psi]
         rw [gen_mul_comm, smul_neg, ← neg_smul]; congr 1; ring))

lemma monomialPairAut_psiBar {n : ℕ} (pPerm : Equiv.Perm (Fin n)) (c : Fin n → ℂ) (i : Fin n) :
    monomialPairAut pPerm c (psiBar i) = c i • psiBar (pPerm i) := by
  simp only [monomialPairAut, psiBar, evalOdd_gen, psiBarIdx]
  have hmod : (2 * i.1) % 2 = 0 := by omega
  have hfin : (⟨2 * i.1 / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  rw [if_pos hmod, hfin]

lemma monomialPairAut_psi {n : ℕ} (pPerm : Equiv.Perm (Fin n)) (c : Fin n → ℂ) (i : Fin n) :
    monomialPairAut pPerm c (psi i) = star (c i) • psi (pPerm i) := by
  simp only [monomialPairAut, psi, evalOdd_gen, psiIdx]
  have hmod : (2 * i.1 + 1) % 2 ≠ 0 := by omega
  have hfin : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  rw [if_neg hmod, hfin]

lemma monomialPairAut_psiBar_mul_psi {n : ℕ} (pPerm : Equiv.Perm (Fin n)) (c : Fin n → ℂ)
    (hc : ∀ i, c i * star (c i) = 1) (i : Fin n) :
    monomialPairAut pPerm c (psiBar i * psi i) = psiBar (pPerm i) * psi (pPerm i) := by
  rw [map_mul, monomialPairAut_psiBar, monomialPairAut_psi, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_smul, hc i, one_smul]

/-- Every unitary monomial paired-variable automorphism preserves `berezinInt` with exact sign `+1`. -/
theorem berezinInt_monomialPairAut {n : ℕ} (pPerm : Equiv.Perm (Fin n)) (c : Fin n → ℂ)
    (hc : ∀ i, c i * star (c i) = 1) (a : Grassmann (2 * n)) :
    berezinInt (monomialPairAut pPerm c a) = berezinInt a := by
  have htop : monomialPairAut pPerm c (monomial Finset.univ) = monomial Finset.univ := by
    rw [← finProd_psiBar_mul_psi]
    have hmap : ∀ (f : Fin n → Grassmann (2 * n)),
        monomialPairAut pPerm c (finProd f) = finProd (fun i => monomialPairAut pPerm c (f i)) := fun f => by
      simp only [finProd, map_list_prod, List.map_map]; rfl
    rw [hmap]
    have h1 : finProd (fun i : Fin n => monomialPairAut pPerm c (psiBar i * psi i)) =
        finProd (fun i : Fin n => psiBar (pPerm i) * psi (pPerm i)) := by
      congr 1; funext i; exact monomialPairAut_psiBar_mul_psi pPerm c hc i
    rw [h1]
    have hperm : ((List.finRange n).map (fun i => psiBar (pPerm i) * psi (pPerm i))).Perm
        ((List.finRange n).map (fun i => psiBar i * psi i)) := by
      have hp : ((List.finRange n).map pPerm).Perm (List.finRange n) := by
        rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map pPerm.injective) (List.nodup_finRange n)]
        intro x; simp only [List.mem_map, List.mem_finRange, true_and, iff_true]; exact ⟨pPerm.symm x, pPerm.apply_symm_apply x⟩
      have hmp := hp.map (fun i : Fin n => psiBar i * psi i); rwa [List.map_map] at hmp
    exact hperm.prod_eq' (List.pairwise_map.mpr (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ =>
      (isEven_psiBar_mul_psi _ _).commute _))
  have hmono : ∀ S : Finset (Fin (2 * n)), S ≠ Finset.univ → berezinInt (monomialPairAut pPerm c (monomial S)) = 0 := fun S hS => by
    rw [monomialPairAut, evalOdd_monomial]
    have hdeg : HasMaxDeg S.card (((S.sort (· ≤ ·)).map fun r : Fin (2 * n) =>
        if r.1 % 2 = 0 then c ⟨r.1 / 2, by omega⟩ • psiBar (pPerm ⟨r.1 / 2, by omega⟩)
        else star (c ⟨r.1 / 2, by omega⟩) • psi (pPerm ⟨r.1 / 2, by omega⟩)).prod) := by
      have hL : ∀ (Ls : List (Fin (2 * n))), HasMaxDeg Ls.length ((Ls.map fun r : Fin (2 * n) =>
          if r.1 % 2 = 0 then c ⟨r.1 / 2, by omega⟩ • psiBar (pPerm ⟨r.1 / 2, by omega⟩)
          else star (c ⟨r.1 / 2, by omega⟩) • psi (pPerm ⟨r.1 / 2, by omega⟩)).prod) := by
        intro Ls; induction Ls with
        | nil => simp; exact hasMaxDeg_one
        | cons r t ih =>
          rw [List.length_cons, List.map_cons, List.prod_cons, add_comm]
          refine HasMaxDeg.mul ?_ ih
          have hsm : ∀ (c' : ℂ) (i : Fin (2 * n)), HasMaxDeg 1 (c' • gen i) := fun c' i T hT => by
            rw [Grassmann.smul_apply, hasMaxDeg_gen i T hT, mul_zero]
          split_ifs <;> exact hsm _ _
      simpa only [Finset.length_sort] using hL (S.sort (· ≤ ·))
    rw [berezinInt_apply]
    exact hdeg Finset.univ (by
      rw [Finset.card_univ, Fintype.card_fin]
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS))
  conv_lhs => rw [eq_sum_monomial a]
  rw [map_sum, berezinInt_apply, Grassmann.sum_apply]
  rw [Finset.sum_eq_single Finset.univ (fun S _ hS => by
      rw [map_smul, Grassmann.smul_apply]
      change a S * berezinInt (monomialPairAut pPerm c (monomial S)) = 0
      rw [hmono S hS, mul_zero])
    (fun hm => absurd (Finset.mem_univ _) hm)]
  rw [map_smul, htop, Grassmann.smul_apply, monomial_apply, if_pos rfl, mul_one, berezinInt_apply]

lemma monomialPairAut_gExp {n : ℕ} (pPerm : Equiv.Perm (Fin n)) (c : Fin n → ℂ) (a : Grassmann (2 * n)) :
    monomialPairAut pPerm c (gExp a) = gExp (monomialPairAut pPerm c a) := by
  unfold gExp; rw [map_sum]; refine Finset.sum_congr rfl fun k _ => ?_; rw [map_smul, map_pow]

def spinSwap0123 : Equiv.Perm (Fin 4) :=
  ⟨fun α => match α with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2,
   fun α => match α with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2,
   fun α => by fin_cases α <;> rfl, fun α => by fin_cases α <;> rfl⟩

def spinRefl1Phase : Fin 4 → ℂ | 0 => -1 | 1 => 1 | 2 => 1 | 3 => -1
def spinRefl2Phase : Fin 4 → ℂ | 0 => Complex.I | 1 => -Complex.I | 2 => -Complex.I | 3 => Complex.I
def spinConjKPhase : Fin 4 → ℂ | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1

lemma spinRefl1_eq_monomial (α β : Fin 4) :
    spinRefl1 α β = if α = spinSwap0123 β then spinRefl1Phase β else 0 := by
  fin_cases α <;> fin_cases β <;> simp [spinRefl1, γE, γ5E_eq, spinSwap0123, spinRefl1Phase, Matrix.mul_apply, Fin.sum_univ_four]

lemma spinRefl2_eq_monomial (α β : Fin 4) :
    spinRefl2 α β = if α = β then spinRefl2Phase β else 0 := by
  fin_cases α <;> fin_cases β <;> simp [spinRefl2, γE, γ5E_eq, spinRefl2Phase, Matrix.mul_apply, Fin.sum_univ_four]

lemma spinConjK_eq_monomial (α β : Fin 4) :
    spinConjK α β = if α = spinSwap0123 β then spinConjKPhase β else 0 := by
  fin_cases α <;> fin_cases β <;> simp [spinConjK, γE, spinSwap0123, spinConjKPhase, Matrix.mul_apply, Fin.sum_univ_four]

lemma spinRefl1Phase_unit (α : Fin 4) : spinRefl1Phase α * star (spinRefl1Phase α) = 1 := by fin_cases α <;> simp [spinRefl1Phase]
lemma spinRefl2Phase_unit (α : Fin 4) : spinRefl2Phase α * star (spinRefl2Phase α) = 1 := by fin_cases α <;> simp [spinRefl2Phase]
lemma spinConjKPhase_unit (α : Fin 4) : spinConjKPhase α * star (spinConjKPhase α) = 1 := by fin_cases α <;> simp [spinConjKPhase]

def siteSpinAut {L : Fin 4 → ℕ} {Nf N : ℕ} (σ : Equiv.Perm (Site4D L))
    (τ : Equiv.Perm (Fin 4)) (ph : Fin 4 → ℂ) :
    Grassmann (2 * nQ L Nf N) →ₐ[ℂ] Grassmann (2 * nQ L Nf N) :=
  monomialPairAut
    ((qcdEquiv L Nf N).symm.trans ((Equiv.prodCongr σ (Equiv.prodCongr (Equiv.refl (Fin Nf)) (Equiv.prodCongr τ (Equiv.refl (Fin N))))).trans (qcdEquiv L Nf N)))
    (fun i => ph ((qcdEquiv L Nf N).symm i).2.2.1)

lemma siteSpinAut_qBar {L : Fin 4 → ℕ} {Nf N : ℕ} (σ : Equiv.Perm (Site4D L))
    (τ : Equiv.Perm (Fin 4)) (ph : Fin 4 → ℂ) (x : Site4D L) (f : Fin Nf) (α : Fin 4) (a : Fin N) :
    siteSpinAut (Nf := Nf) (N := N) σ τ ph (qBar x f α a) = ph α • qBar (σ x) f (τ α) a := by
  unfold siteSpinAut qBar; rw [monomialPairAut_psiBar]; simp

lemma siteSpinAut_qPsi {L : Fin 4 → ℕ} {Nf N : ℕ} (σ : Equiv.Perm (Site4D L))
    (τ : Equiv.Perm (Fin 4)) (ph : Fin 4 → ℂ) (x : Site4D L) (f : Fin Nf) (α : Fin 4) (a : Fin N) :
    siteSpinAut (Nf := Nf) (N := N) σ τ ph (qPsi x f α a) = star (ph α) • qPsi (σ x) f (τ α) a := by
  unfold siteSpinAut qPsi; rw [monomialPairAut_psi]; simp

lemma siteSpinAut_massAt {L : Fin 4 → ℕ} {Nf N : ℕ} (σ : Equiv.Perm (Site4D L))
    (τ : Equiv.Perm (Fin 4)) (ph : Fin 4 → ℂ) (hph : ∀ α, ph α * star (ph α) = 1) (x : Site4D L) :
    siteSpinAut (Nf := Nf) (N := N) σ τ ph (massAt x) = massAt (σ x) := by
  unfold massAt
  simp only [map_sum, map_mul, siteSpinAut_qBar, siteSpinAut_qPsi,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  refine Finset.sum_congr rfl fun f _ => Fintype.sum_equiv τ _ (fun α => ∑ a : Fin N, qBar (σ x) f α a * qPsi (σ x) f α a) fun α => ?_
  refine Finset.sum_congr rfl fun a _ => by rw [mul_comm (star (ph α)) (ph α), hph α, one_smul]

lemma siteSpinAut_massAll {L : Fin 4 → ℕ} {Nf N : ℕ} (σ : Equiv.Perm (Site4D L))
    (τ : Equiv.Perm (Fin 4)) (ph : Fin 4 → ℂ) (hph : ∀ α, ph α * star (ph α) = 1) :
    siteSpinAut (Nf := Nf) (N := N) σ τ ph (massAll L Nf N) = massAll L Nf N := by
  unfold massAll massOn; rw [map_sum]; simp_rw [siteSpinAut_massAt σ τ ph hph]
  exact Fintype.sum_equiv σ _ _ fun _ => rfl

lemma berezinInt_siteSpinAut {L : Fin 4 → ℕ} {Nf N : ℕ} (σ : Equiv.Perm (Site4D L))
    (τ : Equiv.Perm (Fin 4)) (ph : Fin 4 → ℂ) (hph : ∀ α, ph α * star (ph α) = 1)
    (a : Grassmann (2 * nQ L Nf N)) :
    berezinInt (siteSpinAut (Nf := Nf) (N := N) σ τ ph a) = berezinInt a :=
  berezinInt_monomialPairAut _ _ (fun _ => hph _) a

lemma siteSpinAut_bilinear {L : Fin 4 → ℕ} {Nf N : ℕ} (σ : Equiv.Perm (Site4D L))
    (τ : Equiv.Perm (Fin 4)) (ph : Fin 4 → ℂ) (S : Matrix (Fin 4) (Fin 4) ℂ)
    (hS : ∀ α β, S α β = if α = τ β then ph β else 0)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (x y : Site4D L) (f : Fin Nf) (a b : Fin N) :
    siteSpinAut (Nf := Nf) (N := N) σ τ ph
      (∑ α : Fin 4, ∑ β : Fin 4, M α β • (qBar x f α a * qPsi y f β b)) =
    ∑ α' : Fin 4, ∑ β' : Fin 4, (S * M * Sᴴ) α' β' • (qBar (σ x) f α' a * qPsi (σ y) f β' b) := by
  simp only [map_sum, map_smul, map_mul, siteSpinAut_qBar, siteSpinAut_qPsi,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  exact Fintype.sum_equiv τ _ _ fun α => Fintype.sum_equiv τ _ _ fun β => by
    congr 1; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hS]
    rw [Finset.sum_eq_single β (fun γ _ hγ => by simp [Ne.symm hγ]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single α (fun δ _ hδ => by simp [Ne.symm hδ]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]; ring

def reflSitePerm {L : Fin 4 → ℕ} (j : Fin 4) : Equiv.Perm (Site4D L) :=
  ⟨reflAxisSite j, reflAxisSite j, reflAxisSite_invol j, reflAxisSite_invol j⟩
def refl1GrassAut {L : Fin 4 → ℕ} {Nf N : ℕ} : Grassmann (2 * nQ L Nf N) →ₐ[ℂ] Grassmann (2 * nQ L Nf N) :=
  siteSpinAut (reflSitePerm 1) spinSwap0123 spinRefl1Phase
def refl2GrassAut {L : Fin 4 → ℕ} {Nf N : ℕ} : Grassmann (2 * nQ L Nf N) →ₐ[ℂ] Grassmann (2 * nQ L Nf N) :=
  siteSpinAut (reflSitePerm 2) (Equiv.refl (Fin 4)) spinRefl2Phase
def conjKGrassAut {L : Fin 4 → ℕ} {Nf N : ℕ} : Grassmann (2 * nQ L Nf N) →ₐ[ℂ] Grassmann (2 * nQ L Nf N) :=
  siteSpinAut (Equiv.refl (Site4D L)) spinSwap0123 spinConjKPhase

lemma hop_reord {L : Fin 4 → ℕ} {Nf N : ℕ} (κ : ℝ) (S : Matrix (Fin 4) (Fin 4) ℂ)
    (M_c : Matrix (Fin N) (Fin N) ℂ) (u v : Site4D L) (f : Fin Nf) :
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N, (-(κ : ℂ) * S α β * M_c a b) • (qBar u f α a * qPsi v f β b)) =
    ∑ a : Fin N, ∑ b : Fin N, (-(κ : ℂ) * M_c a b) • ∑ α : Fin 4, ∑ β : Fin 4, S α β • (qBar u f α a * qPsi v f β b) := by
  simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]; conv_lhs => arg 2; ext β; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext a; rw [Finset.sum_comm]; arg 2; ext α; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; ring

end MonomialAut

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
