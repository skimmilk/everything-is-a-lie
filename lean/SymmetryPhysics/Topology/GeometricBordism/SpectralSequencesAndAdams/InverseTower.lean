/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel

/-!
# Inverse Towers of Modules, `lim`, `lim¹`, and the Mittag–Leffler Theorem

Defines inverse towers `InverseTower R` of `R`-modules `⋯ → T_{n+1} → T_n → ⋯ → T_0`,
their inverse limit `lim T = ker δ` and first derived limit `lim¹ T = coker δ` where
`(δ x)_n = x_n - f_n (x_{n+1})`.

Proves:
- `lim1_eq_zero_of_mittagLeffler`: every Mittag–Leffler tower satisfies `lim¹ T = 0`,
- `mittagLeffler_of_finite`: every tower of finite `R`-modules is Mittag–Leffler,
- Six-term exact sequence `0 → lim A → lim B → lim C → lim¹ A → lim¹ B → lim¹ C → 0` for any
  short exact sequence of inverse towers, and the resulting vanishing criterion
  `lim_subsingleton_of_shortExact`.
-/

noncomputable section

universe u v

namespace SymmetryPhysics.Topology.GeometricBordism.TowerConvergence

/-- An inverse tower `⋯ → obj (n + 1) → obj n → ⋯ → obj 0` of `R`-modules. -/
structure InverseTower (R : Type u) [CommRing R] where
  obj : ℕ → Type v
  [instAdd : ∀ n, AddCommGroup (obj n)]
  [instMod : ∀ n, Module R (obj n)]
  map : ∀ n, obj (n + 1) →ₗ[R] obj n

attribute [instance] InverseTower.instAdd InverseTower.instMod

namespace InverseTower

section SingleTower

variable {R : Type u} [CommRing R] (T : InverseTower.{u, v} R)

/-- Canonical `R`-linear equivalence transporting `obj` along equal indices. -/
def objCast {m n : ℕ} (h : m = n) : T.obj m ≃ₗ[R] T.obj n := by
  subst h; exact LinearEquiv.refl R _

@[simp] lemma objCast_self {n : ℕ} (h : n = n) (x : T.obj n) : T.objCast h x = x := rfl

@[simp] lemma objCast_objCast {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (x : T.obj a) :
    T.objCast h₂ (T.objCast h₁ x) = T.objCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

lemma objCast_apply {a b : ℕ} (h : a = b) (y : ∀ n, T.obj n) : T.objCast h (y a) = y b := by
  subst h; rfl

lemma map_objCast {m n : ℕ} (h : m = n) (x : T.obj (m + 1)) :
    T.map n (T.objCast (by omega) x) = T.objCast h (T.map m x) := by
  subst h; rfl

/-- `k`-step transition map `T.obj (m + k) →ₗ[R] T.obj m`. -/
def mapStep (m : ℕ) : (k : ℕ) → T.obj (m + k) →ₗ[R] T.obj m
  | 0 => LinearMap.id
  | k + 1 => (mapStep m k).comp (T.map (m + k))

@[simp] lemma mapStep_zero (m : ℕ) (x : T.obj m) : T.mapStep m 0 x = x := rfl

lemma mapStep_succ_right (m k : ℕ) (x : T.obj (m + (k + 1))) :
    T.mapStep m (k + 1) x = T.mapStep m k (T.map (m + k) x) := rfl

lemma mapStep_congr_apply (m : ℕ) {k₁ k₂ : ℕ} (hk : k₁ = k₂) (y : ∀ n, T.obj n) :
    T.mapStep m k₁ (y (m + k₁)) = T.mapStep m k₂ (y (m + k₂)) := by
  subst hk; rfl

lemma mapStep_succ_left (m k : ℕ) (x : T.obj (m + (k + 1))) :
    T.mapStep m (k + 1) x = T.map m (T.mapStep (m + 1) k (T.objCast (by omega) x)) := by
  induction k with
  | zero =>
    simp only [mapStep_succ_right, mapStep_zero]
    exact congrArg (T.map m) (by simp)
  | succ k ih =>
    rw [mapStep_succ_right, ih, mapStep_succ_right]
    congr 1; congr 1
    exact (T.map_objCast (m := m + (k + 1)) (n := m + 1 + k) (by omega) x).symm

lemma range_mapStep_antitone (m : ℕ) : Antitone (fun k => LinearMap.range (T.mapStep m k)) :=
  antitone_nat_of_succ_le fun k => by
    rintro _ ⟨x, rfl⟩; rw [mapStep_succ_right]; exact ⟨_, rfl⟩

/-- The shift-difference map `(δ x) n = x n - map n (x (n + 1))`. -/
def delta : (∀ n, T.obj n) →ₗ[R] (∀ n, T.obj n) where
  toFun x n := x n - T.map n (x (n + 1))
  map_add' x y := funext fun n => by simp [map_add]; abel
  map_smul' r x := funext fun n => by simp [map_smul, smul_sub]

/-- The inverse limit `lim T = ker δ`. -/
def lim : Submodule R (∀ n, T.obj n) := LinearMap.ker T.delta

/-- The first derived inverse limit `lim¹ T = coker δ`. -/
abbrev lim1 : Type v := (∀ n, T.obj n) ⧸ LinearMap.range T.delta

lemma mem_lim_iff (x : ∀ n, T.obj n) : x ∈ T.lim ↔ ∀ n, T.map n (x (n + 1)) = x n := by
  simp only [lim, LinearMap.mem_ker, funext_iff, delta, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.zero_apply, sub_eq_zero]
  exact forall_congr' fun _ => eq_comm

lemma lim1_subsingleton_iff_surjective : Subsingleton T.lim1 ↔ Function.Surjective T.delta := by
  constructor
  · intro h y
    have hq : (Submodule.Quotient.mk y : T.lim1) = 0 := Subsingleton.elim _ _
    rw [Submodule.Quotient.mk_eq_zero] at hq
    exact hq
  · intro hsurj
    refine ⟨fun q₁ q₂ => ?_⟩
    refine Submodule.Quotient.induction_on _ q₁ fun y₁ => ?_
    refine Submodule.Quotient.induction_on _ q₂ fun y₂ => ?_
    rw [Submodule.Quotient.eq]
    exact hsurj (y₁ - y₂)

/-- The Mittag–Leffler condition: at each level `m`, the descending chain of images
`im(T_{m + k} → T_m)` stabilizes. -/
def MittagLeffler : Prop :=
  ∀ m : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    LinearMap.range (T.mapStep m k) = LinearMap.range (T.mapStep m k₀)

/-- Every Mittag–Leffler inverse tower has vanishing `lim¹`. -/
theorem lim1_eq_zero_of_mittagLeffler (hML : T.MittagLeffler) : Subsingleton T.lim1 := by
  rw [T.lim1_subsingleton_iff_surjective]
  choose k₀ hk₀ using hML
  let S : ∀ m, Submodule R (T.obj m) := fun m => LinearMap.range (T.mapStep m (k₀ m))
  have hS_eq : ∀ m k, k₀ m ≤ k → LinearMap.range (T.mapStep m k) = S m := hk₀
  have hS_surj : ∀ m (s : S m), ∃ t : S (m + 1), T.map m t.1 = s.1 := by
    intro m ⟨x, hx⟩
    let k := max (k₀ m) (k₀ (m + 1) + 1)
    have hk_eq : k = (k - 1) + 1 := by omega
    have hx' : x ∈ LinearMap.range (T.mapStep m ((k - 1) + 1)) := by
      rw [hS_eq m ((k - 1) + 1) (by omega)]; exact hx
    rcases hx' with ⟨w, rfl⟩
    have hmem : T.mapStep (m + 1) (k - 1) (T.objCast (by omega) w) ∈ S (m + 1) := by
      rw [← hS_eq (m + 1) (k - 1) (by omega)]
      exact ⟨_, rfl⟩
    exact ⟨⟨_, hmem⟩, (T.mapStep_succ_left m (k - 1) w).symm⟩
  let d : ℕ → ℕ := Nat.rec (k₀ 0 + 1) fun m dm => max dm (k₀ (m + 1)) + 1
  have hd_ge : ∀ m, k₀ m ≤ d m := fun m => by
    cases m with
    | zero => dsimp [d]; omega
    | succ m => dsimp [d]; omega
  have hd_pos : ∀ m, 1 ≤ d m := fun m => by
    cases m with
    | zero => dsimp [d]; omega
    | succ m => dsimp [d]; omega
  have hd_mono : ∀ m, d m ≤ d (m + 1) + 1 := fun m => by dsimp [d]; omega
  intro y
  let v : ∀ m, T.obj m := fun m => ∑ j ∈ Finset.range (d m), T.mapStep m j (y (m + j))
  have hz_mem : ∀ m, y m - (v m - T.map m (v (m + 1))) ∈ S m := by
    intro m
    have hv1 : v m = y m + ∑ j ∈ Finset.Ico 1 (d m), T.mapStep m j (y (m + j)) := by
      have hsplit := Finset.sum_Ico_consecutive
        (f := fun j => T.mapStep m j (y (m + j))) (Nat.zero_le 1) (hd_pos m)
      rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at hsplit
      change ∑ j ∈ Finset.range (d m), T.mapStep m j (y (m + j)) = _
      rw [← hsplit, Finset.sum_range_one]
      rfl
    have hv2 : T.map m (v (m + 1)) =
        ∑ j ∈ Finset.Ico 1 (d (m + 1) + 1), T.mapStep m j (y (m + j)) := by
      dsimp [v]
      rw [map_sum]
      have hshift :
          ∑ j ∈ Finset.Ico 1 (d (m + 1) + 1), T.mapStep m j (y (m + j)) =
            ∑ j ∈ Finset.range (d (m + 1)), T.mapStep m (j + 1) (y (m + (j + 1))) := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        exact Finset.sum_congr rfl fun j _ => T.mapStep_congr_apply m (Nat.add_comm 1 j) y
      rw [hshift]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [T.mapStep_succ_left, T.objCast_apply (by omega) y]
    have hsplit2 := Finset.sum_Ico_consecutive
      (f := fun j => T.mapStep m j (y (m + j))) (hd_pos m) (hd_mono m)
    have hdiff : y m - (v m - T.map m (v (m + 1))) =
        ∑ j ∈ Finset.Ico (d m) (d (m + 1) + 1), T.mapStep m j (y (m + j)) := by
      rw [hv1, hv2, ← hsplit2]; abel
    rw [hdiff]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj_ge : k₀ m ≤ j := le_trans (hd_ge m) (Finset.mem_Ico.mp hj).1
    rw [← hS_eq m j hj_ge]
    exact ⟨_, rfl⟩
  let z : ∀ m, S m := fun m => ⟨y m - (v m - T.map m (v (m + 1))), hz_mem m⟩
  let u : ∀ m, S m :=
    Nat.rec 0 fun m um => Classical.choose (hS_surj m (um - z m))
  have hu : ∀ m, T.map m (u (m + 1)).1 = (u m).1 - (z m).1 := fun m =>
    Classical.choose_spec (hS_surj m (u m - z m))
  refine ⟨fun m => v m + (u m).1, funext fun m => ?_⟩
  change v m + (u m).1 - T.map m (v (m + 1) + (u (m + 1)).1) = y m
  rw [map_add, hu m]
  change v m + (u m).1 - (T.map m (v (m + 1)) + ((u m).1 - (y m - (v m - T.map m (v (m + 1)))))) =
    y m
  abel

/-- Every inverse tower of finite `R`-modules satisfies the Mittag–Leffler condition. -/
theorem mittagLeffler_of_finite (hfin : ∀ n, Finite (T.obj n)) : T.MittagLeffler := by
  intro m
  classical
  have : Fintype (T.obj m) := Fintype.ofFinite (T.obj m)
  let c : ℕ → ℕ := fun k => (LinearMap.range (T.mapStep m k) : Set (T.obj m)).toFinset.card
  obtain ⟨k₀, hk₀⟩ := WellFounded.has_min Nat.lt_wfRel.wf (Set.range c) ⟨c 0, 0, rfl⟩
  rcases hk₀.1 with ⟨n₀, hn₀⟩
  refine ⟨n₀, fun k hk => ?_⟩
  have hle : LinearMap.range (T.mapStep m k) ≤ LinearMap.range (T.mapStep m n₀) :=
    T.range_mapStep_antitone m hk
  have hcard : c n₀ ≤ c k := by
    by_contra hlt
    have hlt' : c k < c n₀ := Nat.lt_of_not_ge hlt
    rw [hn₀] at hlt'
    exact hk₀.2 (c k) ⟨k, rfl⟩ hlt'
  have hfeq : (LinearMap.range (T.mapStep m k) : Set (T.obj m)).toFinset =
      (LinearMap.range (T.mapStep m n₀) : Set (T.obj m)).toFinset :=
    Finset.eq_of_subset_of_card_le
      (fun x hx => Set.mem_toFinset.mpr (hle (Set.mem_toFinset.mp hx))) hcard
  ext x
  simpa using Finset.ext_iff.mp hfeq x

/-- Every inverse tower of finite `R`-modules has `lim¹ T = 0`. -/
theorem lim1_eq_zero_of_finite (hfin : ∀ n, Finite (T.obj n)) : Subsingleton T.lim1 :=
  T.lim1_eq_zero_of_mittagLeffler (T.mittagLeffler_of_finite hfin)

end SingleTower

/-! ### Morphisms and Six-Term `lim`–`lim¹` Exact Sequence -/

section Morphisms

variable {R : Type u} [CommRing R]

/-- A morphism of inverse towers commuting with the transition maps. -/
structure Hom (A B : InverseTower.{u, v} R) where
  level : ∀ n, A.obj n →ₗ[R] B.obj n
  comm : ∀ n x, B.map n (level (n + 1) x) = level n (A.map n x)

namespace Hom

variable {A B : InverseTower.{u, v} R} (φ : Hom A B)

/-- Induced map on products `∏ A_n →ₗ[R] ∏ B_n`. -/
def onProd : (∀ n, A.obj n) →ₗ[R] (∀ n, B.obj n) where
  toFun x n := φ.level n (x n)
  map_add' _ _ := funext fun n => map_add (φ.level n) _ _
  map_smul' _ _ := funext fun n => map_smul (φ.level n) _ _

lemma delta_comp_onProd (x : ∀ n, A.obj n) : B.delta (φ.onProd x) = φ.onProd (A.delta x) := by
  funext n
  simp [delta, onProd, map_sub, φ.comm]

/-- Induced map on inverse limits `lim A →ₗ[R] lim B`. -/
def onLim : A.lim →ₗ[R] B.lim where
  toFun x := ⟨φ.onProd x.1, by rw [lim, LinearMap.mem_ker, φ.delta_comp_onProd, x.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add φ.onProd _ _)
  map_smul' _ _ := Subtype.ext (map_smul φ.onProd _ _)

/-- Induced map on `lim¹`: `lim¹ A →ₗ[R] lim¹ B`. -/
def onLim1 : A.lim1 →ₗ[R] B.lim1 :=
  Submodule.liftQ _ ((Submodule.mkQ _).comp φ.onProd) (by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, ← φ.delta_comp_onProd]
    exact ⟨φ.onProd x, rfl⟩)

end Hom

/-- A short exact sequence `0 → A → B → C → 0` of inverse towers. -/
structure ShortExact (A B C : InverseTower.{u, v} R) where
  f : Hom A B
  g : Hom B C
  inj_f : ∀ n, Function.Injective (f.level n)
  surj_g : ∀ n, Function.Surjective (g.level n)
  exact_fg : ∀ n, LinearMap.range (f.level n) = LinearMap.ker (g.level n)

namespace ShortExact

variable {A B C : InverseTower.{u, v} R} (S : ShortExact A B C)

/-- Exactness at `lim C` via the connecting homomorphism `lim C → lim¹ A`:
if `lim B = 0` and `lim¹ A = 0`, then `lim C = 0`. -/
theorem lim_subsingleton (S : ShortExact A B C)
    (hB : Subsingleton B.lim) (hA1 : Subsingleton A.lim1) :
    Subsingleton C.lim := by
  refine ⟨fun c₁ c₂ => ?_⟩
  suffices h0 : ∀ c : C.lim, c = 0 by rw [h0 c₁, h0 c₂]
  intro c
  choose b hb using fun n => S.surj_g n (c.1 n)
  have hker : ∀ n, B.delta b n ∈ LinearMap.range (S.f.level n) := fun n => by
    rw [S.exact_fg n, LinearMap.mem_ker]
    change S.g.level n (b n - B.map n (b (n + 1))) = 0
    rw [map_sub, hb n, ← S.g.comm n, hb (n + 1)]
    have hc : C.map n (c.1 (n + 1)) = c.1 n := (C.mem_lim_iff c.1).mp c.2 n
    rw [hc, sub_self]
  choose a ha using hker
  have hsurjA : Function.Surjective A.delta := A.lim1_subsingleton_iff_surjective.mp hA1
  rcases hsurjA a with ⟨a', ha'⟩
  let b' : ∀ n, B.obj n := b - S.f.onProd a'
  have hb'_lim : b' ∈ B.lim := by
    rw [lim, LinearMap.mem_ker, map_sub, S.f.delta_comp_onProd, ha']
    funext n
    change B.delta b n - S.f.level n (a n) = 0
    rw [ha n, sub_self]
  have hb'_zero : (⟨b', hb'_lim⟩ : B.lim) = 0 := Subsingleton.elim _ _
  have hb'0 : b' = 0 := congrArg Subtype.val hb'_zero
  apply Subtype.ext
  funext n
  have hgn : S.g.level n (b' n) = 0 := by rw [hb'0]; exact map_zero _
  have hgf : S.g.level n (S.f.level n (a' n)) = 0 := by
    change S.f.level n (a' n) ∈ LinearMap.ker (S.g.level n)
    rw [← S.exact_fg n]; exact ⟨_, rfl⟩
  have hbn : S.g.level n (b n) = 0 := by
    have : S.g.level n (b n - S.f.level n (a' n)) = 0 := hgn
    rw [map_sub, hgf, sub_zero] at this
    exact this
  rw [← hb n, hbn]; rfl

/-- Surjectivity of `lim¹ B → lim¹ C` for a short exact sequence of towers. -/
theorem onLim1_surjective : Function.Surjective S.g.onLim1 := by
  intro q
  refine Submodule.Quotient.induction_on _ q fun c => ?_
  choose b hb using fun n => S.surj_g n (c n)
  exact ⟨Submodule.Quotient.mk b, congrArg Submodule.Quotient.mk (funext hb)⟩

/-- Injectivity of `lim A → lim B` for a short exact sequence of towers. -/
theorem onLim_injective : Function.Injective S.f.onLim := by
  intro a₁ a₂ h
  apply Subtype.ext; funext n
  exact S.inj_f n (congrFun (congrArg Subtype.val h) n)

/-- Exactness `range (lim f) = ker (lim g)` at `lim B`. -/
theorem exact_lim_fg : LinearMap.range S.f.onLim = LinearMap.ker S.g.onLim := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    rw [LinearMap.mem_ker]; apply Subtype.ext; funext n
    change S.f.level n (a.1 n) ∈ LinearMap.ker (S.g.level n)
    rw [← S.exact_fg n]; exact ⟨_, rfl⟩
  · intro hb
    have hmem : ∀ n, b.1 n ∈ LinearMap.range (S.f.level n) := fun n => by
      rw [S.exact_fg n, LinearMap.mem_ker]
      exact congrFun (congrArg Subtype.val hb) n
    choose a ha using hmem
    have ha_lim : a ∈ A.lim := by
      rw [A.mem_lim_iff]
      intro n
      apply S.inj_f n
      rw [← S.f.comm n, ha (n + 1), ha n]
      exact (B.mem_lim_iff b.1).mp b.2 n
    exact ⟨⟨a, ha_lim⟩, Subtype.ext (funext ha)⟩

end ShortExact

/-! ### Projection to Level `0` and Kernel–Image Short Exact Sequence -/

/-- Projection `T.obj r →ₗ[R] T.obj 0` without `0 + r` index casts. -/
def mapToZero (T : InverseTower.{u, v} R) : (r : ℕ) → T.obj r →ₗ[R] T.obj 0
  | 0 => LinearMap.id
  | r + 1 => (mapToZero T r).comp (T.map r)

@[simp] lemma mapToZero_zero (T : InverseTower.{u, v} R) (x : T.obj 0) :
    T.mapToZero 0 x = x := rfl

lemma mapToZero_succ (T : InverseTower.{u, v} R) (r : ℕ) (x : T.obj (r + 1)) :
    T.mapToZero (r + 1) x = T.mapToZero r (T.map r x) := rfl

lemma range_mapToZero_antitone (T : InverseTower.{u, v} R) :
    Antitone (fun r => LinearMap.range (T.mapToZero r)) :=
  antitone_nat_of_succ_le fun r => by
    rintro _ ⟨x, rfl⟩; rw [mapToZero_succ]; exact ⟨_, rfl⟩

/-- Kernel tower `K_r = ker(T_r → T_0)` of an inverse tower `T`. -/
def kernelTower (T : InverseTower.{u, v} R) : InverseTower.{u, v} R where
  obj r := LinearMap.ker (T.mapToZero r)
  map r :=
    { toFun := fun x => ⟨T.map r x.1, by
        rw [LinearMap.mem_ker]; exact x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }

/-- Image tower `Q_r = im(T_r → T_0) ⊆ T_0` of an inverse tower `T`, with inclusions. -/
def imageTower (T : InverseTower.{u, v} R) : InverseTower.{u, v} R where
  obj r := LinearMap.range (T.mapToZero r)
  map r :=
    { toFun := fun y => ⟨y.1, T.range_mapToZero_antitone (Nat.le_succ r) y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Short exact sequence `0 → kernelTower T → T → imageTower T → 0`. -/
def kernelImageShortExact (T : InverseTower.{u, v} R) :
    ShortExact (kernelTower T) T (imageTower T) where
  f := { level := fun r => (LinearMap.ker (T.mapToZero r)).subtype, comm := fun _ _ => rfl }
  g := { level := fun r => (T.mapToZero r).rangeRestrict, comm := fun _ _ => Subtype.ext rfl }
  inj_f _ := Subtype.val_injective
  surj_g _ := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  exact_fg r := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      rw [LinearMap.mem_ker]; exact Subtype.ext hy
    · intro hx
      rw [LinearMap.mem_ker] at hx
      exact ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩

/-- If `lim T = 0` and `lim¹ (kernelTower T) = 0`, then `⋂_r im(T_r → T_0) = ⊥`. -/
theorem iInf_range_mapToZero_eq_bot (T : InverseTower.{u, v} R)
    (hlim : Subsingleton T.lim) (hlim1 : Subsingleton (kernelTower T).lim1) :
    ⨅ r : ℕ, LinearMap.range (T.mapToZero r) = ⊥ := by
  have hQ : Subsingleton (imageTower T).lim :=
    (kernelImageShortExact T).lim_subsingleton hlim hlim1
  ext x
  simp only [Submodule.mem_iInf, Submodule.mem_bot]
  refine ⟨fun hx => ?_, fun h => by subst h; exact fun _ => Submodule.zero_mem _⟩
  let c : (imageTower T).lim :=
    ⟨fun r => ⟨x, hx r⟩, ((imageTower T).mem_lim_iff _).mpr fun _ => Subtype.ext rfl⟩
  exact congrArg Subtype.val (congrFun (congrArg Subtype.val (Subsingleton.elim c 0)) 0)

end Morphisms

end InverseTower

end SymmetryPhysics.Topology.GeometricBordism.TowerConvergence
