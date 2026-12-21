/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.TQFT.ToricCode.ToricCode3DZNCohomology
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.TwistedTwoGroup

/-!
# 3+1D Discrete Abelian 2-Group Lattice Gauge Theory on `T³(Lx, Ly, Lz)`: Cochain Algebra & Gauge Shifts

Constructs the algebraic and local gauge-theoretic core of the 3+1D discrete abelian 2-group
`(G = ℤ₂³, A = ℤ₂, β_c)` lattice gauge theory on an arbitrary periodic cubic 3-torus
`T³(Lx, Ly, Lz)` (`Lx, Ly, Lz ≥ 2`), where `c : ZMod 2` selects either the untwisted 2-group
(`c = 0`, `β = 0`) or the nontrivial Type-III Postnikov 3-cocycle (`c = 1`, `β(a, b, d) = a₁ b₂ d₃`):

1. **Postnikov 3-Cocycle `postnikovBeta c`:** Packages `β_c` as a `TwistedPostnikovCocycle` on
   `Multiplicative (ℤ₂³)` with trivial action on `ℤ₂` and proves `postnikovBeta 1` is nontrivial.
2. **Cubical Cup Products & Exact Leibniz Rules on `T³`:** Defines `cup01`, `cup10`, `cup11`,
   `cup02`, `cup20`, `cup12`, `cup21` over `ZMod 2`, proves exact associativity
   `cup12 a (cup11 b c) = cup21 (cup11 a b) c`, and proves all six discrete Leibniz identities.
3. **2-Group Flatness, Local Gauge Shifts, and Commutator Identities:** Defines the Postnikov-twisted
   3-cube curvature `betaCube c g = c • (g₀ ∪ g₁ ∪ g₂)`, proves local 2-group gauge invariance
   `d₂ (zetaComp c g i (deltaV v)) = betaCube c (shift1Comp g i (deltaV v)) + betaCube c g` on
   `locPlaqs v`, and proves that commutators of 0-form vertex gauge shifts equal local 1-form edge
   gauge shifts `d₁ (commWitness c u v i j g)` supported strictly on `starEdges u`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.HigherTwoGroup4D

open EverythingIsALie.Gauge EverythingIsALie.TQFT.ToricCode3DZN

/-! ### 1. Discrete 2-Group `(G = ℤ₂³, A = ℤ₂, β_c)` and Postnikov 3-Cocycle -/

/-- Three-component `ℤ₂` vector (`ℤ₂³`). -/
abbrev Vec3 := ZMod 2 × ZMod 2 × ZMod 2
/-- `3 × 3` holonomy matrix over `ℤ₂` (three row vectors in `Vec3`). -/
abbrev HolMat := Vec3 × Vec3 × Vec3

lemma z2_two : (2 : ZMod 2) = 0 := by decide
lemma z2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
lemma z2_neg_eq (a : ZMod 2) : -a = a := by revert a; decide
lemma z2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by revert a b; decide
lemma z2_add_eq_iff {a b c : ZMod 2} : a + b = c ↔ a = b + c := by revert a b c; decide
lemma z2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by revert a b h; decide

/-- Determinant of a `3 × 3` matrix over `ZMod 2`. -/
def detMat (H : HolMat) : ZMod 2 :=
  H.1.1 * (H.2.1.2.1 * H.2.2.2.2 + H.2.1.2.2 * H.2.2.2.1) +
  H.1.2.1 * (H.2.1.1 * H.2.2.2.2 + H.2.1.2.2 * H.2.2.1) +
  H.1.2.2 * (H.2.1.1 * H.2.2.2.1 + H.2.1.2.1 * H.2.2.1)

/-- Cross product on `Vec3 = (ZMod 2)³`. -/
def crossVec (u v : Vec3) : Vec3 :=
  (u.2.1 * v.2.2 + u.2.2 * v.2.1,
   u.2.2 * v.1 + u.1 * v.2.2,
   u.1 * v.2.1 + u.2.1 * v.1)

/-- The Type-III Postnikov 3-cocycle `β_c(a, b, d) = c * a₁ * b₂ * d₃` on `Multiplicative Vec3`
with trivial action on `ZMod 2`. -/
def postnikovBeta (c : ZMod 2) :
    TwistedPostnikovCocycle (1 : CoefficientAction (Multiplicative Vec3) (ZMod 2)) where
  toFun x y z := c * x.toAdd.1 * y.toAdd.2.1 * z.toAdd.2.2
  normalized := ⟨fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩
  cocycle g h k l := by
    simp only [twistedCoboundary3, MonoidHom.one_apply, toAdd_one, AddAut.zero_apply,
      toAdd_mul, Prod.fst_add, Prod.snd_add]
    ring

/-- The Postnikov class `postnikovBeta 1` is NOT a twisted 3-coboundary. -/
theorem postnikovBeta_one_nontrivial :
    ¬ IsTwistedCoboundary (1 : CoefficientAction (Multiplicative Vec3) (ZMod 2))
        (postnikovBeta 1).toFun := by
  rintro ⟨η, hη⟩
  let e₁ : Multiplicative Vec3 := Multiplicative.ofAdd (1, 0, 0)
  let e₂ : Multiplicative Vec3 := Multiplicative.ofAdd (0, 1, 0)
  let e₃ : Multiplicative Vec3 := Multiplicative.ofAdd (0, 0, 1)
  have hval : ∀ a b c, twistedCoboundary2 (1 : CoefficientAction (Multiplicative Vec3) (ZMod 2))
      η a b c = (postnikovBeta 1).toFun a b c := fun a b c => congrFun (congrFun (congrFun hη a) b) c
  have hsum :
      twistedCoboundary2 (1 : CoefficientAction (Multiplicative Vec3) (ZMod 2)) η e₁ e₂ e₃ +
      twistedCoboundary2 (1 : CoefficientAction (Multiplicative Vec3) (ZMod 2)) η e₁ e₃ e₂ +
      twistedCoboundary2 (1 : CoefficientAction (Multiplicative Vec3) (ZMod 2)) η e₂ e₁ e₃ +
      twistedCoboundary2 (1 : CoefficientAction (Multiplicative Vec3) (ZMod 2)) η e₂ e₃ e₁ +
      twistedCoboundary2 (1 : CoefficientAction (Multiplicative Vec3) (ZMod 2)) η e₃ e₁ e₂ +
      twistedCoboundary2 (1 : CoefficientAction (Multiplicative Vec3) (ZMod 2)) η e₃ e₂ e₁ = 0 := by
    simp only [twistedCoboundary2, MonoidHom.one_apply, toAdd_one, AddAut.zero_apply,
      show e₂ * e₁ = e₁ * e₂ by decide, show e₃ * e₁ = e₁ * e₃ by decide,
      show e₃ * e₂ = e₂ * e₃ by decide]
    ring_nf; simp [z2_two]
  rw [hval, hval, hval, hval, hval, hval] at hsum
  have h1 : (postnikovBeta 1).toFun e₁ e₂ e₃ + (postnikovBeta 1).toFun e₁ e₃ e₂ +
      (postnikovBeta 1).toFun e₂ e₁ e₃ + (postnikovBeta 1).toFun e₂ e₃ e₁ +
      (postnikovBeta 1).toFun e₃ e₁ e₂ + (postnikovBeta 1).toFun e₃ e₂ e₁ = 1 := by decide
  rw [h1] at hsum; exact absurd hsum (by decide)

/-! ### 2. Cubical Cochains, Cup Products, and Exact Leibniz Rules on `T³(Lx, Ly, Lz)` -/

abbrev C0 (Lx Ly Lz : ℕ) := V Lx Ly Lz → ZMod 2
abbrev C1 (Lx Ly Lz : ℕ) := Cfg3D 2 Lx Ly Lz
abbrev C2 (Lx Ly Lz : ℕ) := P Lx Ly Lz → ZMod 2
abbrev C3 (Lx Ly Lz : ℕ) := Q Lx Ly Lz → ZMod 2

section CupProducts
variable {Lx Ly Lz : ℕ}

def cup01 (f : C0 Lx Ly Lz) (g : C1 Lx Ly Lz) : C1 Lx Ly Lz := fun ⟨v, μ⟩ => f v * g (v, μ)
def cup10 (g : C1 Lx Ly Lz) (f : C0 Lx Ly Lz) : C1 Lx Ly Lz := fun ⟨v, μ⟩ => g (v, μ) * f (step μ v)
def cup11 (a b : C1 Lx Ly Lz) : C2 Lx Ly Lz
  | (v, d) =>
    let (d₁, d₂) := plaqDirs d
    a (v, d₁) * b (step d₁ v, d₂) + a (v, d₂) * b (step d₂ v, d₁)
def cup02 (f : C0 Lx Ly Lz) (w : C2 Lx Ly Lz) : C2 Lx Ly Lz := fun ⟨v, d⟩ => f v * w (v, d)
def cup20 (w : C2 Lx Ly Lz) (f : C0 Lx Ly Lz) : C2 Lx Ly Lz
  | (v, d) =>
    let (d₁, d₂) := plaqDirs d
    w (v, d) * f (step d₁ (step d₂ v))
def cup12 (a : C1 Lx Ly Lz) (w : C2 Lx Ly Lz) : C3 Lx Ly Lz :=
  fun c => ∑ μ : Fin 3, a (c, μ) * w (step μ c, μ)
def cup21 (w : C2 Lx Ly Lz) (a : C1 Lx Ly Lz) : C3 Lx Ly Lz :=
  fun c => ∑ μ : Fin 3,
    let (d₁, d₂) := plaqDirs μ
    w (c, μ) * a (step d₁ (step d₂ c), μ)

lemma cup01_add_left (f₁ f₂ : C0 Lx Ly Lz) (g : C1 Lx Ly Lz) :
    cup01 (f₁ + f₂) g = cup01 f₁ g + cup01 f₂ g := by funext ⟨v, μ⟩; simp [cup01, add_mul]
lemma cup01_smul_left (r : ZMod 2) (f : C0 Lx Ly Lz) (g : C1 Lx Ly Lz) :
    cup01 (r • f) g = r • cup01 f g := by funext ⟨v, μ⟩; simp [cup01, mul_assoc]
lemma cup10_add_right (g : C1 Lx Ly Lz) (f₁ f₂ : C0 Lx Ly Lz) :
    cup10 g (f₁ + f₂) = cup10 g f₁ + cup10 g f₂ := by funext ⟨v, μ⟩; simp [cup10, mul_add]
lemma cup10_add_left (g₁ g₂ : C1 Lx Ly Lz) (f : C0 Lx Ly Lz) :
    cup10 (g₁ + g₂) f = cup10 g₁ f + cup10 g₂ f := by funext ⟨v, μ⟩; simp [cup10, add_mul]
lemma cup10_smul_right (r : ZMod 2) (g : C1 Lx Ly Lz) (f : C0 Lx Ly Lz) :
    cup10 g (r • f) = r • cup10 g f := by funext ⟨v, μ⟩; simp only [cup10, Pi.smul_apply, smul_eq_mul]; ring
lemma cup11_add_left (a₁ a₂ b : C1 Lx Ly Lz) :
    cup11 (a₁ + a₂) b = cup11 a₁ b + cup11 a₂ b := by funext ⟨v, d⟩; simp only [cup11, Pi.add_apply]; ring
lemma cup11_add_right (a b₁ b₂ : C1 Lx Ly Lz) :
    cup11 a (b₁ + b₂) = cup11 a b₁ + cup11 a b₂ := by funext ⟨v, d⟩; simp only [cup11, Pi.add_apply]; ring
lemma cup11_smul_left (r : ZMod 2) (a b : C1 Lx Ly Lz) :
    cup11 (r • a) b = r • cup11 a b := by funext ⟨v, d⟩; simp only [cup11, Pi.smul_apply, smul_eq_mul]; ring
lemma cup02_add_left (f₁ f₂ : C0 Lx Ly Lz) (w : C2 Lx Ly Lz) :
    cup02 (f₁ + f₂) w = cup02 f₁ w + cup02 f₂ w := by funext ⟨v, d⟩; simp [cup02, add_mul]
lemma cup02_add_right (f : C0 Lx Ly Lz) (w₁ w₂ : C2 Lx Ly Lz) :
    cup02 f (w₁ + w₂) = cup02 f w₁ + cup02 f w₂ := by funext ⟨v, d⟩; simp [cup02, mul_add]
lemma cup02_smul_left (r : ZMod 2) (f : C0 Lx Ly Lz) (w : C2 Lx Ly Lz) :
    cup02 (r • f) w = r • cup02 f w := by funext ⟨v, d⟩; simp [cup02, mul_assoc]
lemma cup20_add_left (w₁ w₂ : C2 Lx Ly Lz) (f : C0 Lx Ly Lz) :
    cup20 (w₁ + w₂) f = cup20 w₁ f + cup20 w₂ f := by funext ⟨v, d⟩; simp [cup20, add_mul]
lemma cup20_add_right (w : C2 Lx Ly Lz) (f₁ f₂ : C0 Lx Ly Lz) :
    cup20 w (f₁ + f₂) = cup20 w f₁ + cup20 w f₂ := by funext ⟨v, d⟩; simp [cup20, mul_add]
lemma cup20_smul_right (r : ZMod 2) (w : C2 Lx Ly Lz) (f : C0 Lx Ly Lz) :
    cup20 w (r • f) = r • cup20 w f := by funext ⟨v, d⟩; simp only [cup20, Pi.smul_apply, smul_eq_mul]; ring
lemma cup20_zero_left (f : C0 Lx Ly Lz) : cup20 (0 : C2 Lx Ly Lz) f = 0 := by funext ⟨v, d⟩; simp [cup20]
lemma cup12_add_left (a₁ a₂ : C1 Lx Ly Lz) (w : C2 Lx Ly Lz) :
    cup12 (a₁ + a₂) w = cup12 a₁ w + cup12 a₂ w := by
  funext c; simp only [cup12, Pi.add_apply, add_mul, Finset.sum_add_distrib]
lemma cup12_add_right (a : C1 Lx Ly Lz) (w₁ w₂ : C2 Lx Ly Lz) :
    cup12 a (w₁ + w₂) = cup12 a w₁ + cup12 a w₂ := by
  funext c; simp only [cup12, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma cup12_zero_right (a : C1 Lx Ly Lz) : cup12 a (0 : C2 Lx Ly Lz) = 0 := by funext c; simp [cup12]
lemma cup21_add_left (w₁ w₂ : C2 Lx Ly Lz) (a : C1 Lx Ly Lz) :
    cup21 (w₁ + w₂) a = cup21 w₁ a + cup21 w₂ a := by
  funext c; simp only [cup21, Pi.add_apply, add_mul, Finset.sum_add_distrib]
lemma cup21_add_right (w : C2 Lx Ly Lz) (a₁ a₂ : C1 Lx Ly Lz) :
    cup21 w (a₁ + a₂) = cup21 w a₁ + cup21 w a₂ := by
  funext c; simp only [cup21, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma cup21_zero_left (a : C1 Lx Ly Lz) : cup21 (0 : C2 Lx Ly Lz) a = 0 := by funext c; simp [cup21]
lemma cup01_one_left (g : C1 Lx Ly Lz) : cup01 (fun _ => 1) g = g := by funext ⟨v, μ⟩; simp [cup01]
lemma cup10_one_right (g : C1 Lx Ly Lz) : cup10 g (fun _ => 1) = g := by funext ⟨v, μ⟩; simp [cup10]
lemma cup02_one_left (w : C2 Lx Ly Lz) : cup02 (fun _ => 1) w = w := by funext ⟨v, d⟩; simp [cup02]
lemma cup20_one_right (w : C2 Lx Ly Lz) : cup20 w (fun _ => 1) = w := by funext ⟨v, d⟩; simp [cup20]

/-- Exact associativity of the cubical cup product: `a ∪ (b ∪ c) = (a ∪ b) ∪ c` on 3-cubes. -/
theorem cup12_cup11_eq_cup21_cup11 (a b c : C1 Lx Ly Lz) :
    cup12 a (cup11 b c) = cup21 (cup11 a b) c := by
  funext ⟨x, y, z⟩
  simp only [cup12, cup21, cup11, Fin.sum_univ_three, plaqDirs, step]
  ring

lemma cup11_cup10_eq_cup20_cup11 (a b : C1 Lx Ly Lz) (f : C0 Lx Ly Lz) :
    cup11 a (cup10 b f) = cup20 (cup11 a b) f := by
  funext ⟨v, d⟩; simp only [cup11, cup10, cup20]; rw [step_comm (plaqDirs d).2 (plaqDirs d).1 v]; ring

lemma cup11_cup01_eq_cup02_cup11 (f : C0 Lx Ly Lz) (a b : C1 Lx Ly Lz) :
    cup11 (cup01 f a) b = cup02 f (cup11 a b) := by
  funext ⟨v, d⟩; simp only [cup11, cup01, cup02]; ring

/-- Exact Leibniz rule for `d₀ (f * g)`. -/
theorem d0_mul_eq (f g : C0 Lx Ly Lz) :
    d0 (fun v => f v * g v) = cup10 (d0 f) g + cup01 f (d0 g) := by
  funext ⟨v, μ⟩; simp only [d0, cup10, cup01, Pi.add_apply]; ring

/-- Exact Leibniz rule for `d₁ (f ∪ g)`. -/
theorem d1_cup01 (f : C0 Lx Ly Lz) (g : C1 Lx Ly Lz) :
    d1 (cup01 f g) = cup11 (d0 f) g + cup02 f (d1 g) := by
  funext ⟨v, d⟩
  simp only [d1, d0, cup01, cup11, cup02, Pi.add_apply, z2_sub_eq_add]
  ring_nf; simp [z2_two]

/-- Exact Leibniz rule for `d₁ (g ∪ f)`. -/
theorem d1_cup10 (g : C1 Lx Ly Lz) (f : C0 Lx Ly Lz) :
    d1 (cup10 g f) = cup20 (d1 g) f + cup11 g (d0 f) := by
  funext ⟨v, d⟩
  simp only [d1, d0, cup10, cup20, cup11, Pi.add_apply, z2_sub_eq_add]
  rw [step_comm (plaqDirs d).2 (plaqDirs d).1 v]
  ring_nf; simp [z2_two]

/-- Exact Leibniz rule for `d₂ (a ∪ b)` on 3-cubes. -/
theorem d2_cup11 (a b : C1 Lx Ly Lz) :
    d2 (cup11 a b) = cup21 (d1 a) b + cup12 a (d1 b) := by
  funext ⟨x, y, z⟩
  simp only [d2, d1, cup11, cup21, cup12, Fin.sum_univ_three, plaqDirs, step, Pi.add_apply,
    z2_sub_eq_add]
  ring_nf; simp [z2_two]

/-- Exact Leibniz rule for `d₂ (f ∪ w)` on 3-cubes. -/
theorem d2_cup02 (f : C0 Lx Ly Lz) (w : C2 Lx Ly Lz) (c : Q Lx Ly Lz) :
    d2 (cup02 f w) c = cup12 (d0 f) w c + f c * d2 w c := by
  simp only [d2, cup02, cup12, d0, Fin.sum_univ_three, z2_sub_eq_add]
  ring_nf; simp [z2_two]

/-- Exact Leibniz rule for `d₂ (w ∪ f)` on 3-cubes. -/
theorem d2_cup20 (w : C2 Lx Ly Lz) (f : C0 Lx Ly Lz) (c : Q Lx Ly Lz) :
    d2 (cup20 w f) c = cup21 w (d0 f) c + d2 w c * f (step 0 (step 1 (step 2 c))) := by
  rcases c with ⟨x, y, z⟩
  simp only [d2, cup20, cup21, d0, Fin.sum_univ_three, plaqDirs, step, z2_sub_eq_add]
  ring_nf; simp [z2_two]

end CupProducts

/-! ### 3. 2-Group Lattice Configurations, Local Neighborhoods, and Exact Gauge Shifts -/

/-- `G = ℤ₂³`-valued 1-form gauge field on edges of `T³`. -/
abbrev Cfg1 (Lx Ly Lz : ℕ) := Fin 3 → C1 Lx Ly Lz
/-- Full 2-group lattice configuration `(g, b) ∈ (ℤ₂³)^E × ℤ₂^P`. -/
abbrev Cfg2G (Lx Ly Lz : ℕ) := Cfg1 Lx Ly Lz × C2 Lx Ly Lz

section TwoGroupGauge
variable {Lx Ly Lz : ℕ}

/-- Postnikov-twisted 3-cube curvature `β_c(g)(q) = c * (g₀ ∪ g₁ ∪ g₂)(q)`. -/
def betaCube (c : ZMod 2) (g : Cfg1 Lx Ly Lz) : C3 Lx Ly Lz :=
  c • cup12 (g 0) (cup11 (g 1) (g 2))

/-- 0-form flatness on all plaquettes (`d₁ g_i = 0` for `i = 0, 1, 2`). -/
def IsFlat1 (g : Cfg1 Lx Ly Lz) : Prop := ∀ i : Fin 3, d1 (g i) = 0

/-- Full 2-group flatness (`d₁ g = 0` and `d₂ b = β_c(g)`). -/
def IsFlat2G (c : ZMod 2) (g : Cfg1 Lx Ly Lz) (b : C2 Lx Ly Lz) : Prop :=
  IsFlat1 g ∧ d2 b = betaCube c g

/-- Single-component 0-form gauge shift `g_i ↦ g_i + d₀ Λ`. -/
def shift1Comp (g : Cfg1 Lx Ly Lz) (i : Fin 3) (lam : C0 Lx Ly Lz) : Cfg1 Lx Ly Lz :=
  fun j => if j = i then g j + d0 lam else g j

/-- Exact Postnikov 2-form shift `ζ_i(c, g, Λ)` accompanying `g_i ↦ g_i + d₀ Λ`. -/
def zetaComp (c : ZMod 2) (g : Cfg1 Lx Ly Lz) (i : Fin 3) (lam : C0 Lx Ly Lz) : C2 Lx Ly Lz :=
  c • match i with
  | 0 => cup02 lam (cup11 (g 1) (g 2))
  | 1 => cup11 (cup10 (g 0) lam) (g 2)
  | 2 => cup20 (cup11 (g 0) (g 1)) lam

/-- Vertex-localized 0-form gauge parameter `δ_v : V → ZMod 2`. -/
def deltaV (v : V Lx Ly Lz) : C0 Lx Ly Lz := Pi.single v (1 : ZMod 2)

/-- The 8 cubes incident to vertex `v` (`v - (dx, dy, dz)` for `dx, dy, dz ∈ Bool`). -/
def cubeOfVert (v : V Lx Ly Lz) (dx dy dz : Bool) : Q Lx Ly Lz :=
  (if dx then v.1 - 1 else v.1, if dy then v.2.1 - 1 else v.2.1, if dz then v.2.2 - 1 else v.2.2)

/-- Explicit 8-element `Finset` of cubes incident to vertex `v`. -/
def locCubes (v : V Lx Ly Lz) : Finset (Q Lx Ly Lz) :=
  {cubeOfVert v false false false, cubeOfVert v true false false,
   cubeOfVert v false true false,  cubeOfVert v false false true,
   cubeOfVert v true true false,   cubeOfVert v true false true,
   cubeOfVert v false true true,   cubeOfVert v true true true}

/-- Strictly local plaquette neighborhood `locPlaqs v`: all plaquettes of the 8 cubes touching `v`. -/
def locPlaqs (v : V Lx Ly Lz) : Finset (P Lx Ly Lz) :=
  (locCubes v).biUnion fun q =>
    {(q, 0), (step 0 q, 0), (q, 1), (step 1 q, 1), (q, 2), (step 2 q, 2)}

/-- Strictly local star of 6 edges incident to vertex `v`. -/
def starEdges (v : V Lx Ly Lz) : Finset (E Lx Ly Lz) :=
  {(v, 0), (stepBack 0 v, 0), (v, 1), (stepBack 1 v, 1), (v, 2), (stepBack 2 v, 2)}

/-- Local flatness predicate around vertex `v`. -/
def IsLocFlat (v : V Lx Ly Lz) (g : Cfg1 Lx Ly Lz) : Prop :=
  ∀ i : Fin 3, ∀ p ∈ locPlaqs v, d1 (g i) p = 0

lemma mem_locCubes (v : V Lx Ly Lz) (dx dy dz : Bool) : cubeOfVert v dx dy dz ∈ locCubes v := by
  cases dx <;> cases dy <;> cases dz <;> simp [locCubes]

lemma mem_locPlaqs_cube (v : V Lx Ly Lz) (dx dy dz : Bool) (μ : Fin 3) :
    (cubeOfVert v dx dy dz, μ) ∈ locPlaqs v ∧ (step μ (cubeOfVert v dx dy dz), μ) ∈ locPlaqs v := by
  have hc := mem_locCubes v dx dy dz
  match μ with
  | 0 => exact ⟨Finset.mem_biUnion.mpr ⟨_, hc, by simp⟩, Finset.mem_biUnion.mpr ⟨_, hc, by simp⟩⟩
  | 1 => exact ⟨Finset.mem_biUnion.mpr ⟨_, hc, by simp⟩, Finset.mem_biUnion.mpr ⟨_, hc, by simp⟩⟩
  | 2 => exact ⟨Finset.mem_biUnion.mpr ⟨_, hc, by simp⟩, Finset.mem_biUnion.mpr ⟨_, hc, by simp⟩⟩

lemma mem_locPlaqs_self (v : V Lx Ly Lz) (μ : Fin 3) :
    (v, μ) ∈ locPlaqs v ∧ (step μ v, μ) ∈ locPlaqs v := by
  simpa [cubeOfVert] using mem_locPlaqs_cube v false false false μ

lemma mem_locPlaqs_stepBack2 (v : V Lx Ly Lz) (μ : Fin 3) :
    (stepBack (plaqDirs μ).1 (stepBack (plaqDirs μ).2 v), μ) ∈ locPlaqs v := by
  match μ with
  | 0 => simpa [plaqDirs, cubeOfVert, stepBack] using (mem_locPlaqs_cube v false true true 0).1
  | 1 => simpa [plaqDirs, cubeOfVert, stepBack] using (mem_locPlaqs_cube v true false true 1).1
  | 2 => simpa [plaqDirs, cubeOfVert, stepBack] using (mem_locPlaqs_cube v true true false 2).1

lemma mem_locPlaqs_stepBack3 (v : V Lx Ly Lz) (μ : Fin 3) :
    (stepBack 0 (stepBack 1 (stepBack 2 v)), μ) ∈ locPlaqs v ∧
      (step μ (stepBack 0 (stepBack 1 (stepBack 2 v))), μ) ∈ locPlaqs v := by
  simpa [cubeOfVert, stepBack] using mem_locPlaqs_cube v true true true μ

lemma step_stepBack_eq (μ : Fin 3) (v : V Lx Ly Lz) : step μ (stepBack μ v) = v := by
  rcases v with ⟨x, y, z⟩; match μ with | 0 | 1 | 2 => simp [step, stepBack]

lemma stepBack_step_eq (μ : Fin 3) (v : V Lx Ly Lz) : stepBack μ (step μ v) = v := by
  rcases v with ⟨x, y, z⟩; match μ with | 0 | 1 | 2 => simp [step, stepBack]

lemma stepBack_step_two (μ ν : Fin 3) (v : V Lx Ly Lz) :
    stepBack μ (stepBack ν (step μ (step ν v))) = v := by
  rw [step_comm μ ν v, stepBack_step_eq ν, stepBack_step_eq μ]

lemma mem_starEdges_out (v : V Lx Ly Lz) (μ : Fin 3) : (v, μ) ∈ starEdges v := by
  match μ with | 0 | 1 | 2 => simp [starEdges]

lemma mem_starEdges_in (v : V Lx Ly Lz) (μ : Fin 3) : (stepBack μ v, μ) ∈ starEdges v := by
  match μ with | 0 | 1 | 2 => simp [starEdges]

lemma shift1Comp_self (g : Cfg1 Lx Ly Lz) (i : Fin 3) (lam : C0 Lx Ly Lz) :
    shift1Comp (shift1Comp g i lam) i lam = g := by
  funext j e; simp only [shift1Comp]
  split_ifs
  · simp only [Pi.add_apply, add_assoc, z2_add_self, add_zero]
  · rfl

lemma d1_shift1Comp (g : Cfg1 Lx Ly Lz) (i : Fin 3) (lam : C0 Lx Ly Lz) (j : Fin 3) :
    d1 (shift1Comp g i lam j) = d1 (g j) := by
  simp only [shift1Comp]; split_ifs
  · exact d1_add_d0 (g j) lam
  · rfl

lemma zetaComp_shift1Comp_same (c : ZMod 2) (g : Cfg1 Lx Ly Lz) (i : Fin 3) (lam₁ lam₂ : C0 Lx Ly Lz) :
    zetaComp c (shift1Comp g i lam₁) i lam₂ = zetaComp c g i lam₂ := by
  match i with | 0 | 1 | 2 => simp [zetaComp, shift1Comp]

lemma zetaComp_add_same (c : ZMod 2) (g : Cfg1 Lx Ly Lz) (i : Fin 3) (lam₁ lam₂ : C0 Lx Ly Lz) :
    zetaComp c g i (lam₁ + lam₂) = zetaComp c g i lam₁ + zetaComp c g i lam₂ := by
  match i with
  | 0 => simp only [zetaComp, cup02_add_left, smul_add]
  | 1 => simp only [zetaComp, cup10_add_right, cup11_add_left, smul_add]
  | 2 => simp only [zetaComp, cup20_add_right, smul_add]

lemma d2_smul_z2 (c : ZMod 2) (w : C2 Lx Ly Lz) : d2 (c • w) = c • d2 w := by
  funext q; simp only [d2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Exact Local 2-Group Gauge Invariance:** whenever `g` is locally flat on `locPlaqs v`,
shifting `g_i ↦ g_i + d₀ δ_v` changes `betaCube c g` by `d₂ (zetaComp c g i (deltaV v))` on
EVERY 3-cube `q` of `T³`. -/
theorem d2_zetaComp_deltaV (c : ZMod 2) (v : V Lx Ly Lz) (i : Fin 3) (g : Cfg1 Lx Ly Lz)
    (hfl : IsLocFlat v g) :
    d2 (zetaComp c g i (deltaV v)) = betaCube c (shift1Comp g i (deltaV v)) + betaCube c g := by
  funext q
  match i with
  | 0 =>
    simp only [zetaComp, betaCube, shift1Comp, d2_smul_z2, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
    rw [cup12_add_left, Pi.add_apply, ← mul_add, add_right_comm, z2_add_self, zero_add,
      d2_cup02, d2_cup11, Pi.add_apply]
    have hrem : deltaV v q * (cup21 (d1 (g 1)) (g 2) q + cup12 (g 1) (d1 (g 2)) q) = 0 := by
      by_cases hqv : q = v
      · subst hqv
        have h1 : cup21 (d1 (g 1)) (g 2) q = 0 := Finset.sum_eq_zero fun μ _ => by
          simp [hfl 1 (q, μ) (mem_locPlaqs_self q μ).1]
        have h2 : cup12 (g 1) (d1 (g 2)) q = 0 := Finset.sum_eq_zero fun μ _ => by
          rw [hfl 2 (step μ q, μ) (mem_locPlaqs_self q μ).2, mul_zero]
        rw [h1, h2, add_zero, mul_zero]
      · simp [deltaV, Pi.single_eq_of_ne hqv]
    rw [hrem, add_zero]
  | 1 =>
    simp only [zetaComp, betaCube, shift1Comp, d2_smul_z2, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide]
    rw [cup11_add_left, cup12_add_right, Pi.add_apply, ← mul_add, add_right_comm, z2_add_self, zero_add,
      d2_cup11, d1_cup10, cup21_add_left, Pi.add_apply, Pi.add_apply, ← cup12_cup11_eq_cup21_cup11]
    have h1 : cup21 (cup20 (d1 (g 0)) (deltaV v)) (g 2) q = 0 :=
      Finset.sum_eq_zero fun μ _ => by
        dsimp only [cup20]
        by_cases hstep : step (plaqDirs μ).1 (step (plaqDirs μ).2 q) = v
        · have hq : q = stepBack (plaqDirs μ).1 (stepBack (plaqDirs μ).2 v) := by
            rw [← hstep, stepBack_step_two]
          rw [hq, hfl 0 _ (mem_locPlaqs_stepBack2 v μ), zero_mul, zero_mul]
        · simp [deltaV, Pi.single_eq_of_ne hstep]
    have h2 : cup12 (cup10 (g 0) (deltaV v)) (d1 (g 2)) q = 0 :=
      Finset.sum_eq_zero fun μ _ => by
        dsimp only [cup10]
        by_cases hstep : step μ q = v
        · rw [hstep, hfl 2 (v, μ) (mem_locPlaqs_self v μ).1, mul_zero]
        · simp [deltaV, Pi.single_eq_of_ne hstep]
    rw [h1, h2, zero_add, add_zero]
  | 2 =>
    simp only [zetaComp, betaCube, shift1Comp, d2_smul_z2, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
    rw [cup11_add_right, cup12_add_right, Pi.add_apply, ← mul_add, add_right_comm, z2_add_self, zero_add,
      cup12_cup11_eq_cup21_cup11, d2_cup20, d2_cup11, Pi.add_apply]
    have hrem : (cup21 (d1 (g 0)) (g 1) q + cup12 (g 0) (d1 (g 1)) q) *
        deltaV v (step 0 (step 1 (step 2 q))) = 0 := by
      by_cases hstep : step 0 (step 1 (step 2 q)) = v
      · have hq : q = stepBack 0 (stepBack 1 (stepBack 2 v)) := by
          rw [← hstep, step_comm 0 1, step_comm 0 2, step_comm 1 2, stepBack_step_eq 2,
            stepBack_step_eq 1, stepBack_step_eq 0]
        have h1 : cup21 (d1 (g 0)) (g 1) q = 0 := Finset.sum_eq_zero fun μ _ => by
          simp [hq, hfl 0 _ (mem_locPlaqs_stepBack3 v μ).1]
        have h2 : cup12 (g 0) (d1 (g 1)) q = 0 := Finset.sum_eq_zero fun μ _ => by
          rw [hq, hfl 1 _ (mem_locPlaqs_stepBack3 v μ).2, mul_zero]
        rw [h1, h2, add_zero, zero_mul]
      · simp [deltaV, Pi.single_eq_of_ne hstep]
    rw [hrem, add_zero]

/-- Exact 1-cochain witness for the commutator of `S_{u, i}` and `S_{v, j}`, supported
strictly inside `starEdges u`. -/
def commWitness (c : ZMod 2) (u v : V Lx Ly Lz) (i j : Fin 3) (g : Cfg1 Lx Ly Lz) : C1 Lx Ly Lz :=
  c • match i, j with
  | 0, 1 => cup01 (fun w => deltaV u w * deltaV v w) (g 2)
  | 1, 0 => cup01 (fun w => deltaV v w * deltaV u w) (g 2)
  | 1, 2 => cup10 (g 0) (fun w => deltaV u w * deltaV v w)
  | 2, 1 => cup10 (g 0) (fun w => deltaV v w * deltaV u w)
  | 0, 2 => cup01 (deltaV u) (cup10 (g 1) (deltaV v))
  | 2, 0 => cup01 (deltaV v) (cup10 (g 1) (deltaV u))
  | _, _ => 0

/-- The commutator witness `commWitness c u v i j g` is supported strictly on `starEdges u`. -/
theorem commWitness_support_starEdges (c : ZMod 2) (u v : V Lx Ly Lz) (i j : Fin 3)
    (g : Cfg1 Lx Ly Lz) (e : E Lx Ly Lz) (he : e ∉ starEdges u) :
    commWitness c u v i j g e = 0 := by
  rcases e with ⟨w, μ⟩
  have hwu : w ≠ u := fun h => he (h ▸ mem_starEdges_out u μ)
  have hsu : step μ w ≠ u := fun h => he (by
    have : w = stepBack μ u := by rw [← h, stepBack_step_eq]
    rw [this]; exact mem_starEdges_in u μ)
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [commWitness, cup01, cup10, deltaV, Pi.single_eq_of_ne hwu, Pi.single_eq_of_ne hsu]

private lemma zetaComp_comm_01 (a b : V Lx Ly Lz) (g : Cfg1 Lx Ly Lz) (ha : IsLocFlat a g) :
    cup02 (deltaV a) (cup11 (g 1) (g 2)) + cup11 (cup10 (g 0 + d0 (deltaV a)) (deltaV b)) (g 2) =
      cup11 (cup10 (g 0) (deltaV b)) (g 2) + cup02 (deltaV a) (cup11 (g 1 + d0 (deltaV b)) (g 2)) +
        d1 (cup01 (fun w => deltaV a w * deltaV b w) (g 2)) := by
  rw [cup10_add_left, cup11_add_left, cup11_add_left, cup02_add_right, d1_cup01, d0_mul_eq,
    cup11_add_left, cup11_cup01_eq_cup02_cup11]
  have hrem : cup02 (fun w => deltaV a w * deltaV b w) (d1 (g 2)) = 0 := by
    funext ⟨w, d⟩; simp only [cup02, Pi.zero_apply]
    by_cases hwa : w = a
    · subst hwa; rw [ha 2 (w, d) (mem_locPlaqs_self w d).1, mul_zero]
    · simp [deltaV, Pi.single_eq_of_ne hwa]
  rw [hrem, add_zero]; funext p; simp only [Pi.add_apply]; ring_nf; simp [z2_two]

private lemma zetaComp_comm_12 (a b : V Lx Ly Lz) (g : Cfg1 Lx Ly Lz) (ha : IsLocFlat a g) :
    cup11 (cup10 (g 0) (deltaV a)) (g 2) + cup20 (cup11 (g 0) (g 1 + d0 (deltaV a))) (deltaV b) =
      cup20 (cup11 (g 0) (g 1)) (deltaV b) + cup11 (cup10 (g 0) (deltaV a)) (g 2 + d0 (deltaV b)) +
        d1 (cup10 (g 0) (fun w => deltaV a w * deltaV b w)) := by
  rw [cup11_add_right, cup20_add_left, cup11_add_right, d1_cup10, d0_mul_eq, cup11_add_right,
    cup11_cup10_eq_cup20_cup11]
  have hrem : cup20 (d1 (g 0)) (fun w => deltaV a w * deltaV b w) = 0 := by
    funext ⟨w, d⟩; simp only [cup20, Pi.zero_apply]
    by_cases hs : step (plaqDirs d).1 (step (plaqDirs d).2 w) = a
    · have hw : w = stepBack (plaqDirs d).1 (stepBack (plaqDirs d).2 a) := by
        rw [← hs, stepBack_step_two]
      rw [hw, ha 0 _ (mem_locPlaqs_stepBack2 a d), zero_mul]
    · simp [deltaV, Pi.single_eq_of_ne hs]
  have hassoc : cup11 (cup10 (g 0) (deltaV a)) (d0 (deltaV b)) =
      cup11 (g 0) (cup01 (deltaV a) (d0 (deltaV b))) := by
    funext ⟨w, d⟩; simp only [cup11, cup10, cup01]; ring
  rw [hrem, zero_add, hassoc]; funext p; simp only [Pi.add_apply]; ring_nf; simp [z2_two]

private lemma zetaComp_comm_02 (a b : V Lx Ly Lz) (g : Cfg1 Lx Ly Lz) (ha : IsLocFlat a g) :
    cup02 (deltaV a) (cup11 (g 1) (g 2)) + cup20 (cup11 (g 0 + d0 (deltaV a)) (g 1)) (deltaV b) =
      cup20 (cup11 (g 0) (g 1)) (deltaV b) + cup02 (deltaV a) (cup11 (g 1) (g 2 + d0 (deltaV b))) +
        d1 (cup01 (deltaV a) (cup10 (g 1) (deltaV b))) := by
  rw [cup11_add_left, cup20_add_left, cup11_add_right, cup02_add_right, d1_cup01, d1_cup10,
    cup02_add_right, cup11_cup10_eq_cup20_cup11]
  have hrem : cup02 (deltaV a) (cup20 (d1 (g 1)) (deltaV b)) = 0 := by
    funext ⟨w, d⟩; simp only [cup02, cup20, Pi.zero_apply]
    by_cases hwa : w = a
    · subst hwa; rw [ha 1 (w, d) (mem_locPlaqs_self w d).1, zero_mul, mul_zero]
    · simp [deltaV, Pi.single_eq_of_ne hwa]
  rw [hrem, zero_add]; funext p; simp only [Pi.add_apply]; ring_nf; simp [z2_two]

private lemma z2_swap_comm {x y d : C2 Lx Ly Lz} (h : x = y + d) : y = x + d := by
  funext p; have hp := congrFun h p; simp only [Pi.add_apply] at hp ⊢
  rw [hp, add_assoc, z2_add_self, add_zero]

/-- **Exact 2-Group Vertex-Shift Commutator Identity:** whenever `g` is locally flat on `locPlaqs u`
and `locPlaqs v`, applying `S_{u, i}` then `S_{v, j}` differs from `S_{v, j}` then `S_{u, i}` by
the strictly local 1-form gauge shift `d₁ (commWitness c u v i j g)`. -/
theorem zetaComp_comm_eq_d1 (c : ZMod 2) (u v : V Lx Ly Lz) (i j : Fin 3) (g : Cfg1 Lx Ly Lz)
    (hu : IsLocFlat u g) (hv : IsLocFlat v g) :
    zetaComp c g i (deltaV u) + zetaComp c (shift1Comp g i (deltaV u)) j (deltaV v) =
      zetaComp c g j (deltaV v) + zetaComp c (shift1Comp g j (deltaV v)) i (deltaV u) +
        d1 (commWitness c u v i j g) := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 =>
    simp [zetaComp, shift1Comp, commWitness, d1_zero, add_comm]
  | 0, 1 =>
    simp only [zetaComp, shift1Comp, commWitness, d1_smul, ↓reduceIte,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ← smul_add]
    exact congrArg (c • ·) (zetaComp_comm_01 u v g hu)
  | 1, 0 =>
    simp only [zetaComp, shift1Comp, commWitness, d1_smul, ↓reduceIte,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ← smul_add]
    exact congrArg (c • ·) (z2_swap_comm (zetaComp_comm_01 v u g hv))
  | 1, 2 =>
    simp only [zetaComp, shift1Comp, commWitness, d1_smul, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, ← smul_add]
    exact congrArg (c • ·) (zetaComp_comm_12 u v g hu)
  | 2, 1 =>
    simp only [zetaComp, shift1Comp, commWitness, d1_smul, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, ← smul_add]
    exact congrArg (c • ·) (z2_swap_comm (zetaComp_comm_12 v u g hv))
  | 0, 2 =>
    simp only [zetaComp, shift1Comp, commWitness, d1_smul, ↓reduceIte,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ← smul_add]
    exact congrArg (c • ·) (zetaComp_comm_02 u v g hu)
  | 2, 0 =>
    simp only [zetaComp, shift1Comp, commWitness, d1_smul, ↓reduceIte,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ← smul_add]
    exact congrArg (c • ·) (z2_swap_comm (zetaComp_comm_02 v u g hv))

end TwoGroupGauge

end EverythingIsALie.GeneralizedSymmetries.HigherTwoGroup4D
