/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.ExactCoupleCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Pi

/-!
# Explicit Subquotient Pages `E_r ≃ₗ Z_r / B_r` and Sanity Check

Builds on `ExactCoupleCore` to define iterated filtration maps `iIter`, `iIterFrom`, explicit
cycle submodules `Z_{m+1} s t = k⁻¹(im i^m)` (`cycles m s t`), and boundary submodules
`B_{m+1} s t = j₀(ker i^m)` (`boundaries m s t`) for any bigraded exact couple at step `0`.

Proves by induction on `m` that the `m`-fold derived exact couple satisfies:
- `(C.derivedIter m).D s t ≃ₗ[R] LinearMap.range (C.iIter m s t)` (`derivedD_equiv_range_iIter`),
- `C.pageE r s t ≃ₗ[R] C.subquot (r - 1) s t` (`pageE_equiv_subquot`).

Includes a concrete 2-step exact couple `twoStepCouple` over `ZMod 2` with `d₁ = 0`,
`E₂ 0 1 ≃ₗ ZMod 2`, `E₂ 2 2 ≃ₗ ZMod 2`, `d₂ 0 1 ≠ 0`, and `E₃ = 0`.
-/

noncomputable section

universe u v

namespace SymmetryPhysics.Topology.GeometricBordism.ExactCouple

namespace BigradedExactCouple

section Subquotients

variable {R : Type u} [CommRing R] (C : BigradedExactCouple.{u, v} R 0)

/-- The page-1 map `j₀ : D s t →ₗ[R] E s t` at `step = 0`. -/
def j₀ (s t : ℤ) : C.D s t →ₗ[R] C.E s t :=
  (C.eCast (by omega) (by omega)).toLinearMap.comp (C.j s t)

lemma exact_ij₀ (s t : ℤ) : LinearMap.range (C.i s t) = LinearMap.ker (C.j₀ s t) := by
  rw [C.exact_ij s t]; ext x; simp [j₀]

lemma exact_j₀k (s t : ℤ) : LinearMap.range (C.j₀ s t) = LinearMap.ker (C.k s t) := by
  ext e
  simp only [j₀, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩; rw [C.k_eCast (by omega) (by omega), C.k_comp_j, map_zero]
  · intro hk
    have hmem : C.eCast (s₁ := s) (t₁ := t) (s₂ := s + (0 : ℕ)) (t₂ := t + (0 : ℕ))
        (by omega) (by omega) e ∈ LinearMap.range (C.j s t) := by
      rw [C.exact_jk s t, LinearMap.mem_ker, C.k_eCast (by omega) (by omega), hk, map_zero]
    rcases hmem with ⟨x, hx⟩
    have h1 := congrArg (C.eCast (s₁ := s + (0 : ℕ)) (t₁ := t + (0 : ℕ))
      (s₂ := s) (t₂ := t) (by omega) (by omega)) hx
    rw [eCast_eCast, eCast_self] at h1
    exact ⟨x, h1⟩

lemma j₀_comp_i (s t : ℤ) (x : C.D (s + 1) (t + 1)) : C.j₀ s t (C.i s t x) = 0 := by
  simp [j₀, C.j_comp_i]

lemma k_comp_j₀ (s t : ℤ) (x : C.D s t) : C.k s t (C.j₀ s t x) = 0 := by
  rw [← LinearMap.mem_ker, ← C.exact_j₀k s t]; exact ⟨x, rfl⟩

lemma j₀_dCast {s₁ t₁ s₂ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂) (x : C.D s₁ t₁) :
    C.j₀ s₂ t₂ (C.dCast hs ht x) = C.eCast hs ht (C.j₀ s₁ t₁ x) := by
  subst hs; subst ht; rfl

/-- `m`-fold composition `i^m : D (s + m) (t + m) →ₗ[R] D s t`. -/
def iIter : (m : ℕ) → (s t : ℤ) → C.D (s + m) (t + m) →ₗ[R] C.D s t
  | 0, s, t => (C.dCast (by omega) (by omega)).toLinearMap
  | m + 1, s, t =>
      (C.i s t).comp ((iIter m (s + 1) (t + 1)).comp (C.dCast (by omega) (by omega)).toLinearMap)

lemma iIter_zero (s t : ℤ) (x : C.D (s + (0 : ℕ)) (t + (0 : ℕ))) :
    C.iIter 0 s t x = C.dCast (by omega) (by omega) x := rfl
lemma iIter_succ_left (m : ℕ) (s t : ℤ) (x : C.D (s + (m + 1 : ℕ)) (t + (m + 1 : ℕ))) :
    C.iIter (m + 1) s t x =
      C.i s t (C.iIter m (s + 1) (t + 1) (C.dCast (by omega) (by omega) x)) := rfl
lemma iIter_dCast (m : ℕ) {s₁ t₁ s₂ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (x : C.D (s₁ + m) (t₁ + m)) :
    C.iIter m s₂ t₂ (C.dCast (by omega) (by omega) x) = C.dCast hs ht (C.iIter m s₁ t₁ x) := by
  subst hs; subst ht; rfl

lemma iIter_succ_right (m : ℕ) (s t : ℤ) (x : C.D (s + (m + 1 : ℕ)) (t + (m + 1 : ℕ))) :
    C.iIter (m + 1) s t x =
      C.iIter m s t (C.i (s + m) (t + m) (C.dCast (by omega) (by omega) x)) := by
  induction m generalizing s t with
  | zero =>
    simp only [iIter_succ_left, iIter_zero]
    rw [C.i_dCast (s₁ := s) (t₁ := t) (s₂ := s + (0 : ℕ)) (t₂ := t + (0 : ℕ)) (by omega) (by omega)]
    simp
  | succ m ih =>
    rw [iIter_succ_left, ih (s + 1) (t + 1), iIter_succ_left]
    congr 1; congr 1
    rw [← C.i_dCast (s₁ := s + (m + 1 : ℕ)) (t₁ := t + (m + 1 : ℕ))
      (s₂ := s + 1 + m) (t₂ := t + 1 + m) (by omega) (by omega), dCast_dCast, dCast_dCast]

/-- `m`-fold composition `i^m` starting from `D s t`: `D s t →ₗ[R] D (s - m) (t - m)`. -/
def iIterFrom (m : ℕ) (s t : ℤ) : C.D s t →ₗ[R] C.D (s - m) (t - m) :=
  (C.iIter m (s - m) (t - m)).comp (C.dCast (by omega) (by omega)).toLinearMap

lemma iIterFrom_succ (m : ℕ) (s t : ℤ) (x : C.D s t) :
    C.iIterFrom (m + 1) s t x =
      C.i (s - (m + 1 : ℕ)) (t - (m + 1 : ℕ))
        (C.dCast (by omega) (by omega) (C.iIterFrom m s t x)) := by
  simp only [iIterFrom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [iIter_succ_left]; congr 1
  rw [← C.iIter_dCast m (s₁ := s - m) (t₁ := t - m) (s₂ := s - (m + 1 : ℕ) + 1)
    (t₂ := t - (m + 1 : ℕ) + 1) (by omega) (by omega), dCast_dCast, dCast_dCast]

lemma range_iIter_antitone (m : ℕ) (s t : ℤ) :
    LinearMap.range (C.iIter (m + 1) s t) ≤ LinearMap.range (C.iIter m s t) := by
  rintro _ ⟨x, rfl⟩; rw [C.iIter_succ_right]; exact ⟨_, rfl⟩
lemma ker_iIterFrom_monotone (m : ℕ) (s t : ℤ) :
    LinearMap.ker (C.iIterFrom m s t) ≤ LinearMap.ker (C.iIterFrom (m + 1) s t) := by
  intro x hx; rw [LinearMap.mem_ker, C.iIterFrom_succ, hx, map_zero, map_zero]
/-- Explicit cycle submodule `Z_{m+1} s t = k⁻¹(im i^m)` inside `E s t`. -/
def cycles (m : ℕ) (s t : ℤ) : Submodule R (C.E s t) :=
  Submodule.comap (C.k s t) (LinearMap.range (C.iIter m (s + 1) t))
/-- Explicit boundary submodule `B_{m+1} s t = j₀(ker i^m)` inside `E s t`. -/
def boundaries (m : ℕ) (s t : ℤ) : Submodule R (C.E s t) :=
  Submodule.map (C.j₀ s t) (LinearMap.ker (C.iIterFrom m s t))
lemma j₀_mem_cycles (m : ℕ) (s t : ℤ) (x : C.D s t) : C.j₀ s t x ∈ C.cycles m s t := by
  change C.k s t (C.j₀ s t x) ∈ LinearMap.range _; rw [C.k_comp_j₀]; exact Submodule.zero_mem _

lemma cycles_zero (s t : ℤ) : C.cycles 0 s t = ⊤ := by
  ext e
  simp only [cycles, Submodule.mem_comap, LinearMap.mem_range, Submodule.mem_top, iff_true]
  exact ⟨C.dCast (by omega) (by omega) (C.k s t e), by
    change C.dCast (by omega) (by omega) (C.dCast (by omega) (by omega) (C.k s t e)) = C.k s t e
    simp⟩

lemma boundaries_zero (s t : ℤ) : C.boundaries 0 s t = ⊥ := by
  ext e
  simp only [boundaries, Submodule.mem_map, LinearMap.mem_ker, iIterFrom, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Submodule.mem_bot]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : C.dCast (s₁ := s) (t₁ := t) (s₂ := s - (0 : ℕ)) (t₂ := t - (0 : ℕ))
        (by omega) (by omega) x = 0 := by simpa [iIter] using hx
    have hx0 : x = 0 :=
      (C.dCast (s₁ := s) (t₁ := t) (s₂ := s - (0 : ℕ)) (t₂ := t - (0 : ℕ))
        (by omega) (by omega)).injective (by simpa using hx')
    rw [hx0, map_zero]
  · rintro rfl; exact ⟨0, by simp, map_zero _⟩

lemma cycles_antitone (s t : ℤ) : Antitone (fun m => C.cycles m s t) :=
  antitone_nat_of_succ_le fun m => Submodule.comap_mono (C.range_iIter_antitone m (s + 1) t)
lemma boundaries_monotone (s t : ℤ) : Monotone (fun m => C.boundaries m s t) :=
  monotone_nat_of_le_succ fun m => Submodule.map_mono (C.ker_iIterFrom_monotone m s t)
lemma boundaries_le_cycles (m n : ℕ) (s t : ℤ) : C.boundaries m s t ≤ C.cycles n s t := by
  rintro _ ⟨x, _, rfl⟩; exact C.j₀_mem_cycles n s t x

/-- Explicit subquotient `Z_{m+1} s t / B_{m+1} s t` modeling the `(m + 1)`-th page. -/
abbrev subquot (m : ℕ) (s t : ℤ) : Type v :=
  (C.cycles m s t) ⧸ (Submodule.comap (C.cycles m s t).subtype (C.boundaries m s t))

/-- Inductive compatibility bundle identifying `C.derivedIter m` with `(im i^m, Z_{m+1}/B_{m+1})`. -/
structure IterIsoData (m : ℕ) where
  dEquiv : ∀ s t, (C.derivedIter m).D s t ≃ₗ[R] LinearMap.range (C.iIter m s t)
  eEquiv : ∀ s t, C.subquot m s t ≃ₗ[R] (C.derivedIter m).E s t
  i_compat : ∀ s t (x : (C.derivedIter m).D (s + 1) (t + 1)),
    ((dEquiv s t ((C.derivedIter m).i s t x)) : C.D s t) =
      C.i s t ((dEquiv (s + 1) (t + 1) x) : C.D (s + 1) (t + 1))
  k_compat : ∀ s t (e : C.cycles m s t),
    ((dEquiv (s + 1) t ((C.derivedIter m).k s t (eEquiv s t (Submodule.Quotient.mk e)))) :
      C.D (s + 1) t) = C.k s t e.1
  j_compat : ∀ s t (x : C.D (s + m) (t + m)) (y : (C.derivedIter m).D s t),
    ((dEquiv s t y) : C.D s t) = C.iIter m s t x →
      (C.derivedIter m).j s t y =
        eEquiv (s + m) (t + m) (Submodule.Quotient.mk ⟨C.j₀ _ _ x, C.j₀_mem_cycles m _ _ x⟩)

/-- Base case `m = 0` of the subquotient isomorphism. -/
def iterIsoDataZero : C.IterIsoData 0 where
  dEquiv s t :=
    { toFun := fun (x : C.D s t) => ⟨x, ⟨C.dCast (by omega) (by omega) x, by
        change C.dCast (by omega) (by omega) (C.dCast (by omega) (by omega) x) = x
        rw [dCast_dCast, dCast_self]⟩⟩
      invFun := fun y => y.1
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  eEquiv s t :=
    LinearEquiv.ofBijective
      (Submodule.liftQ _ (C.cycles 0 s t).subtype (by
        rintro ⟨e, _⟩ he
        rw [Submodule.mem_comap, Submodule.coe_subtype, C.boundaries_zero, Submodule.mem_bot] at he
        exact he))
      ⟨by
        rw [← LinearMap.ker_eq_bot]; ext q
        refine Submodule.Quotient.induction_on _ q fun ⟨e, _⟩ => ?_
        simp [C.boundaries_zero],
       fun e => ⟨Submodule.Quotient.mk ⟨e, by rw [C.cycles_zero]; trivial⟩, rfl⟩⟩
  i_compat _ _ _ := rfl
  k_compat _ _ _ := rfl
  j_compat s t x y hy := by
    change C.j s t y = C.j₀ (s + (0 : ℕ)) (t + (0 : ℕ)) x
    have hy' : y = C.dCast (by omega) (by omega) x := hy
    rw [hy', j₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      C.j_dCast (s₁ := s + (0 : ℕ)) (t₁ := t + (0 : ℕ)) (s₂ := s) (t₂ := t) (by omega) (by omega)]

/-- Inductive step `m → m + 1` of the subquotient isomorphism. -/
def iterIsoDataSucc {m : ℕ} (H : C.IterIsoData m) : C.IterIsoData (m + 1) := by
  let Cm := C.derivedIter m
  have hd_mem : ∀ s t (y : Cm.derivedD s t),
      ((H.dEquiv s t y.1) : C.D s t) ∈ LinearMap.range (C.iIter (m + 1) s t) := by
    rintro s t ⟨_, z, rfl⟩
    rw [H.i_compat s t z]; rcases (H.dEquiv (s + 1) (t + 1) z).2 with ⟨w, hw⟩
    exact ⟨C.dCast (by omega) (by omega) w, by rw [iIter_succ_left, dCast_dCast, dCast_self, hw]⟩
  let dMap : ∀ s t, Cm.derivedD s t →ₗ[R] LinearMap.range (C.iIter (m + 1) s t) := fun s t =>
    { toFun := fun y => ⟨(H.dEquiv s t y.1).1, hd_mem s t y⟩
      map_add' := fun _ _ => Subtype.ext (by simp)
      map_smul' := fun _ _ => Subtype.ext (by simp) }
  let dEquiv' : ∀ s t, Cm.derivedD s t ≃ₗ[R] LinearMap.range (C.iIter (m + 1) s t) := fun s t =>
    LinearEquiv.ofBijective (dMap s t)
      ⟨fun y₁ y₂ h => by
        have hv : ((H.dEquiv s t y₁.1) : C.D s t) = ((H.dEquiv s t y₂.1) : C.D s t) :=
          congrArg (fun a : LinearMap.range (C.iIter (m + 1) s t) => a.1) h
        exact Subtype.ext ((H.dEquiv s t).injective (Subtype.ext hv)),
       fun ⟨_, x, hx⟩ => by
        let z := (H.dEquiv (s + 1) (t + 1)).symm
          ⟨C.iIter m (s + 1) (t + 1) (C.dCast (by omega) (by omega) x), ⟨_, rfl⟩⟩
        refine ⟨⟨Cm.i s t z, ⟨z, rfl⟩⟩, Subtype.ext ?_⟩
        change ((H.dEquiv s t (Cm.i s t z)) : C.D s t) = _
        rw [H.i_compat, LinearEquiv.apply_symm_apply, ← iIter_succ_left, hx]⟩
  have heCast_j₀ : ∀ {s₁ t₁ s₂ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂) (x : C.D s₁ t₁),
      Cm.eCast hs ht (H.eEquiv s₁ t₁ (Submodule.Quotient.mk ⟨C.j₀ s₁ t₁ x, C.j₀_mem_cycles m _ _ x⟩)) =
        H.eEquiv s₂ t₂ (Submodule.Quotient.mk
          ⟨C.j₀ s₂ t₂ (C.dCast hs ht x), C.j₀_mem_cycles m _ _ _⟩) := by
    intro s₁ t₁ s₂ t₂ hs ht x; subst hs; subst ht; rfl
  have hker_iff : ∀ s t (e : C.cycles m s t),
      Cm.dOut s t (H.eEquiv s t (Submodule.Quotient.mk e)) = 0 ↔ e.1 ∈ C.cycles (m + 1) s t := by
    intro s t e; rcases e.2 with ⟨x, hx⟩
    rw [dOut, LinearMap.comp_apply,
      H.j_compat (s + 1) t x _ (by rw [H.k_compat, hx]),
      map_eq_zero_iff _ (H.eEquiv _ _).injective, Submodule.Quotient.mk_eq_zero]
    change C.j₀ (s + 1 + m) (t + m) x ∈ C.boundaries m (s + 1 + m) (t + m) ↔
      C.k s t e.1 ∈ LinearMap.range (C.iIter (m + 1) (s + 1) t)
    constructor
    · rintro ⟨x', hx', hxx'⟩
      have hsub : x - x' ∈ LinearMap.range (C.i (s + 1 + m) (t + m)) := by
        rw [C.exact_ij₀, LinearMap.mem_ker, map_sub, hxx', sub_self]
      rcases hsub with ⟨w, hw⟩
      refine ⟨C.dCast (by omega) (by omega) w, ?_⟩
      rw [iIter_succ_right, dCast_dCast, dCast_self, hw, map_sub, hx]
      have hx'0 : C.iIter m (s + 1) t x' = 0 := by
        have h2 := congrArg
          (C.dCast (s₁ := s + 1 + m - m) (t₁ := t + m - m) (s₂ := s + 1) (t₂ := t)
            (by omega) (by omega)) (hx' : C.iIterFrom m _ _ x' = 0)
        simp only [iIterFrom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_zero] at h2
        rw [← C.iIter_dCast m (by omega) (by omega), dCast_dCast, dCast_self] at h2
        exact h2
      rw [hx'0, sub_zero]
    · rintro ⟨w, hw⟩; rw [iIter_succ_right] at hw
      refine ⟨x - C.i (s + 1 + m) (t + m) (C.dCast (by omega) (by omega) w), ?_, by
        rw [map_sub, C.j₀_comp_i, sub_zero]⟩
      change x - _ ∈ LinearMap.ker (C.iIterFrom m (s + 1 + m) (t + m))
      rw [LinearMap.mem_ker, iIterFrom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        C.iIter_dCast m (s₁ := s + 1) (t₁ := t) (s₂ := s + 1 + m - m) (t₂ := t + m - m)
          (by omega) (by omega), map_sub, hx, hw, sub_self, map_zero]
  have hmem_im_iff : ∀ s t (e : C.cycles (m + 1) s t),
      H.eEquiv s t (Submodule.Quotient.mk ⟨e.1, C.cycles_antitone s t (Nat.le_succ m) e.2⟩) ∈
        Cm.derivedB s t ↔ e.1 ∈ C.boundaries (m + 1) s t := by
    intro s t e; constructor
    · rintro ⟨q, hq⟩
      obtain ⟨e', rfl⟩ := (H.eEquiv _ _).surjective q
      refine Submodule.Quotient.induction_on _ e' (fun e' hq => ?_) hq
      rcases e'.2 with ⟨x, hx⟩
      have hd : Cm.dOut _ _ (H.eEquiv _ _ (Submodule.Quotient.mk e')) = _ :=
        H.j_compat _ _ x _ (by rw [H.k_compat, hx])
      have hq' : H.eEquiv s t (Submodule.Quotient.mk
          ⟨C.j₀ s t (C.dCast (by omega) (by omega) x), C.j₀_mem_cycles m _ _ _⟩) =
          H.eEquiv s t (Submodule.Quotient.mk
            ⟨e.1, C.cycles_antitone s t (Nat.le_succ m) e.2⟩) := by
        rw [← heCast_j₀ (by omega) (by omega) x, ← hd]; exact hq
      have hdiff : e.1 - C.j₀ s t (C.dCast (by omega) (by omega) x) ∈ C.boundaries m s t := by
        have h0 := (H.eEquiv s t).injective hq'; rw [eq_comm, Submodule.Quotient.eq] at h0; exact h0
      have hx_ker : C.dCast (by omega) (by omega) x ∈ LinearMap.ker (C.iIterFrom (m + 1) s t) := by
        rw [LinearMap.mem_ker, iIterFrom_succ]
        have hif : C.dCast (s₁ := s - m) (t₁ := t - m)
            (s₂ := s - (m + 1 : ℕ) + 1) (t₂ := t - (m + 1 : ℕ) + 1) (by omega) (by omega)
            (C.iIterFrom m s t (C.dCast (by omega) (by omega) x)) =
            C.dCast (s₁ := s - 1 - m + 1) (t₁ := t - m)
              (s₂ := s - (m + 1 : ℕ) + 1) (t₂ := t - (m + 1 : ℕ) + 1) (by omega) (by omega)
              (C.k (s - 1 - m) (t - m) e'.1) := by
          rw [← hx]; simp only [iIterFrom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [dCast_dCast, C.iIter_dCast m (s₁ := s - 1 - m + 1) (t₁ := t - m)
            (s₂ := s - m) (t₂ := t - m) (by omega) (by omega), dCast_dCast]
        rw [hif, ← C.k_eCast (s₁ := s - 1 - m) (t₁ := t - m) (s₂ := s - (m + 1 : ℕ))
          (t₂ := t - (m + 1 : ℕ) + 1) (by omega) (by omega), C.i_comp_k]
      simpa using Submodule.add_mem _ (C.boundaries_monotone s t (Nat.le_succ m) hdiff) ⟨_, hx_ker, rfl⟩
    · rintro ⟨x, hx, hxe⟩
      have hmemk : C.dCast (by omega) (by omega) (C.iIterFrom m s t x) ∈
          LinearMap.range (C.k (s - (m + 1 : ℕ)) (t - (m + 1 : ℕ) + 1)) := by
        rw [C.exact_ki, LinearMap.mem_ker, ← C.iIterFrom_succ]; exact hx
      rcases hmemk with ⟨e₀, he₀⟩
      let e₁ := C.eCast (s₁ := s - (m + 1 : ℕ)) (t₁ := t - (m + 1 : ℕ) + 1)
        (s₂ := s - 1 - m) (t₂ := t - m) (by omega) (by omega) e₀
      have he₁_k : C.k (s - 1 - m) (t - m) e₁ =
          C.iIter m ((s - 1 - m) + 1) (t - m) (C.dCast (by omega) (by omega) x) := by
        rw [C.k_eCast (by omega) (by omega), he₀, dCast_dCast]
        simp only [iIterFrom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [← C.iIter_dCast m (s₁ := s - m) (t₁ := t - m) (s₂ := s - 1 - m + 1) (t₂ := t - m)
          (by omega) (by omega), dCast_dCast]
      let e₁Z : C.cycles m (s - 1 - m) (t - m) := ⟨e₁, ⟨_, he₁_k.symm⟩⟩
      refine ⟨H.eEquiv _ _ (Submodule.Quotient.mk e₁Z), ?_⟩
      change Cm.eCast (by omega) (by omega) (Cm.dOut _ _ (H.eEquiv _ _ (Submodule.Quotient.mk e₁Z))) = _
      rw [dOut, LinearMap.comp_apply, H.j_compat _ _ _ _ (by rw [H.k_compat, he₁_k]),
        heCast_j₀ (by omega) (by omega)]
      congr 1; congr 1; apply Subtype.ext; simpa using hxe
  let ePre : ∀ s t, C.cycles (m + 1) s t →ₗ[R] Cm.derivedE s t := fun s t =>
    (Submodule.mkQ _).comp
      ({ toFun := fun e =>
          ⟨H.eEquiv s t (Submodule.Quotient.mk ⟨e.1, C.cycles_antitone s t (Nat.le_succ m) e.2⟩),
            (hker_iff s t ⟨e.1, C.cycles_antitone s t (Nat.le_succ m) e.2⟩).2 e.2⟩
         map_add' := fun e₁ e₂ => Subtype.ext (by
           change (H.eEquiv s t) (Submodule.Quotient.mk
             (⟨e₁.1, C.cycles_antitone s t (Nat.le_succ m) e₁.2⟩ +
              ⟨e₂.1, C.cycles_antitone s t (Nat.le_succ m) e₂.2⟩)) = _
           rw [Submodule.Quotient.mk_add, map_add]; rfl)
         map_smul' := fun r e => Subtype.ext (by
           change (H.eEquiv s t) (Submodule.Quotient.mk
             (r • ⟨e.1, C.cycles_antitone s t (Nat.le_succ m) e.2⟩)) = _
           rw [Submodule.Quotient.mk_smul, map_smul]; rfl) } :
        C.cycles (m + 1) s t →ₗ[R] Cm.derivedZ s t)
  let eEquiv' : ∀ s t, C.subquot (m + 1) s t ≃ₗ[R] Cm.derivedE s t := fun s t =>
    LinearEquiv.ofBijective
      (Submodule.liftQ _ (ePre s t) (fun e he => by
        rw [LinearMap.mem_ker]
        dsimp [ePre]
        rw [Submodule.Quotient.mk_eq_zero]
        exact (hmem_im_iff s t e).2 he))
      ⟨by
        rw [← LinearMap.ker_eq_bot]; ext q
        refine Submodule.Quotient.induction_on _ q fun e => ?_
        simp only [LinearMap.mem_ker, Submodule.liftQ_apply, Submodule.mem_bot,
          Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
        dsimp [ePre]
        rw [Submodule.Quotient.mk_eq_zero]
        exact hmem_im_iff s t e,
       fun q => Submodule.Quotient.induction_on _ q fun ⟨v, hv⟩ => by
        obtain ⟨u, rfl⟩ := (H.eEquiv s t).surjective v
        refine Submodule.Quotient.induction_on _ u (fun u hv => ?_) hv
        exact ⟨Submodule.Quotient.mk ⟨u.1, (hker_iff s t u).1 hv⟩, rfl⟩⟩
  exact
    { dEquiv := dEquiv', eEquiv := eEquiv'
      i_compat := fun s t x => H.i_compat s t x.1
      k_compat := fun s t e => H.k_compat s t ⟨e.1, C.cycles_antitone s t (Nat.le_succ m) e.2⟩
      j_compat := fun s t x y hy => by
        let z := (H.dEquiv (s + 1) (t + 1)).symm
          ⟨C.iIter m (s + 1) (t + 1) (C.dCast (by omega) (by omega) x), ⟨_, rfl⟩⟩
        have hy' : ((H.dEquiv s t y.1) : C.D s t) = C.iIter (m + 1) s t x := hy
        have hyz : y = ⟨Cm.i s t z, ⟨z, rfl⟩⟩ :=
          (dEquiv' s t).injective (Subtype.ext (by
            change ((H.dEquiv s t y.1) : C.D s t) = ((H.dEquiv s t (Cm.i s t z)) : C.D s t)
            rw [hy', H.i_compat, LinearEquiv.apply_symm_apply, iIter_succ_left]))
        rw [hyz]; change Cm.derivedJ s t ⟨Cm.i s t z, ⟨z, rfl⟩⟩ = _
        rw [Cm.derivedJ_apply_i, derivedJPre, LinearMap.comp_apply, Submodule.mkQ_apply]
        congr 1; apply Subtype.ext
        change Cm.eCast (by omega) (by omega) (Cm.j (s + 1) (t + 1) z) = _
        rw [H.j_compat (s + 1) (t + 1) (C.dCast (by omega) (by omega) x) z (by simp [z]),
          heCast_j₀ (by omega) (by omega)]
        simp }

/-- Canonical subquotient isomorphism data for every derivation step `m`. -/
def iterIsoData : (m : ℕ) → C.IterIsoData m
  | 0 => C.iterIsoDataZero
  | m + 1 => C.iterIsoDataSucc (iterIsoData m)

/-- `(C.derivedIter m).D s t ≃ₗ[R] im (i^m : D (s + m) (t + m) →ₗ D s t)`. -/
def derivedD_equiv_range_iIter (m : ℕ) (s t : ℤ) :
    (C.derivedIter m).D s t ≃ₗ[R] LinearMap.range (C.iIter m s t) :=
  (C.iterIsoData m).dEquiv s t

/-- Explicit cycle/boundary subquotient description `E_r s t ≃ₗ[R] Z_r s t / B_r s t`. -/
def pageE_equiv_subquot (r : ℕ) (s t : ℤ) : C.pageE r s t ≃ₗ[R] C.subquot (r - 1) s t :=
  ((C.iterIsoData (r - 1)).eEquiv s t).symm

end Subquotients

end BigradedExactCouple

/-! ### Non-Vacuous Sanity Check: 2-Step Exact Couple with Nontrivial `d₂` -/

section TwoStepSanityCheck

private abbrev TwoMod (P : Prop) : Type := PLift P → ZMod 2
private def twoEquiv {P : Prop} (h : P) : TwoMod P ≃ₗ[ZMod 2] ZMod 2 where
  toFun f := f ⟨h⟩; invFun x _ := x
  left_inv _ := funext fun ⟨_⟩ => rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
private lemma twoMod_subsingleton {P : Prop} (h : ¬ P) : Subsingleton (TwoMod P) :=
  ⟨fun _ _ => funext fun ⟨hp⟩ => absurd hp h⟩
private abbrev TwoD (s t : ℤ) : Type := TwoMod ((s = 1 ∧ t = 1) ∨ (s = 2 ∧ t = 2))
private abbrev TwoE (s t : ℤ) : Type := TwoMod ((s = 0 ∧ t = 1) ∨ (s = 2 ∧ t = 2))
private def twoI (s t : ℤ) : TwoD (s + 1) (t + 1) →ₗ[ZMod 2] TwoD s t :=
  if h : s = 1 ∧ t = 1 then
    ((twoEquiv (Or.inr ⟨by omega, by omega⟩)).trans (twoEquiv (Or.inl h)).symm).toLinearMap
  else 0
private def twoJ (s t : ℤ) : TwoD s t →ₗ[ZMod 2] TwoE (s + (0 : ℕ)) (t + (0 : ℕ)) :=
  if h : s = 2 ∧ t = 2 then
    ((twoEquiv (Or.inr h)).trans (twoEquiv (Or.inr ⟨by omega, by omega⟩)).symm).toLinearMap
  else 0
private def twoK (s t : ℤ) : TwoE s t →ₗ[ZMod 2] TwoD (s + 1) t :=
  if h : s = 0 ∧ t = 1 then
    ((twoEquiv (Or.inl h)).trans (twoEquiv (Or.inl ⟨by omega, by omega⟩)).symm).toLinearMap
  else 0

/-- Concrete exact couple over `ZMod 2` supported on `D 1 1 = D 2 2 = E 0 1 = E 2 2 = ZMod 2`
with `d₁ = 0`, `d₂ 0 1 ≠ 0`, and `E₃ = 0`. -/
def twoStepCouple : BigradedExactCouple.{0, 0} (ZMod 2) 0 where
  D := TwoD
  E := TwoE
  i := twoI
  j := twoJ
  k := twoK
  exact_ij s t := by
    by_cases h1 : s = 1 ∧ t = 1
    · rcases h1 with ⟨rfl, rfl⟩; ext x; simp [twoI, twoJ]
    · by_cases h2 : s = 2 ∧ t = 2
      · rcases h2 with ⟨rfl, rfl⟩; ext x; simp [twoI, twoJ]
      · have := twoMod_subsingleton (show ¬ ((s = 1 ∧ t = 1) ∨ (s = 2 ∧ t = 2)) by tauto)
        exact Subsingleton.elim _ _
  exact_jk s t := by
    by_cases h0 : s = 0 ∧ t = 1
    · rcases h0 with ⟨rfl, rfl⟩; ext x; simp [twoJ, twoK]
    · by_cases h2 : s = 2 ∧ t = 2
      · rcases h2 with ⟨rfl, rfl⟩; ext x; simp [twoJ, twoK]
      · have := twoMod_subsingleton
          (show ¬ ((s + (0 : ℕ) = 0 ∧ t + (0 : ℕ) = 1) ∨ (s + (0 : ℕ) = 2 ∧ t + (0 : ℕ) = 2)) by omega)
        exact Subsingleton.elim _ _
  exact_ki s t := by
    by_cases h0 : s = 0 ∧ t = 0
    · rcases h0 with ⟨rfl, rfl⟩; ext x; simp [twoK, twoI]
    · by_cases h1 : s = 1 ∧ t = 1
      · rcases h1 with ⟨rfl, rfl⟩; ext x; simp [twoK, twoI]
      · have := twoMod_subsingleton
          (show ¬ ((s + 1 = 1 ∧ t + 1 = 1) ∨ (s + 1 = 2 ∧ t + 1 = 2)) by omega)
        exact Subsingleton.elim _ _

lemma twoStepCouple_d1_eq_zero (s t : ℤ) : twoStepCouple.dOut s t = 0 := by
  ext e; change twoJ (s + 1) t (twoK s t e) = 0
  by_cases h : s = 0 ∧ t = 1
  · rcases h with ⟨rfl, rfl⟩; simp [twoJ]
  · simp [twoK, h]
    exact map_zero _

private lemma twoStep_dCast_apply {s₁ t₁ s₂ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (x : twoStepCouple.D s₁ t₁) (h) :
    (twoStepCouple.dCast hs ht x : TwoD s₂ t₂) h =
      (x : TwoD s₁ t₁) ⟨by subst hs; subst ht; exact h.down⟩ := by subst hs; subst ht; rfl
private lemma twoStep_eCast_apply {s₁ t₁ s₂ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (e : twoStepCouple.E s₁ t₁) (h) :
    (twoStepCouple.eCast hs ht e : TwoE s₂ t₂) h =
      (e : TwoE s₁ t₁) ⟨by subst hs; subst ht; exact h.down⟩ := by subst hs; subst ht; rfl
private lemma twoStep_iIter1 (s t : ℤ) (x : twoStepCouple.D (s + (1 : ℕ)) (t + (1 : ℕ))) :
    twoStepCouple.iIter 1 s t x = twoI s t (twoStepCouple.dCast (by omega) (by omega) x) := by
  change twoI s t (twoStepCouple.dCast (by omega) (by omega)
    (twoStepCouple.dCast (by omega) (by omega) x)) = _
  rw [BigradedExactCouple.dCast_dCast]

private def subquotTopBotEquiv (s t : ℤ)
    (hz : twoStepCouple.cycles 1 s t = ⊤) (hb : twoStepCouple.boundaries 1 s t = ⊥) :
    twoStepCouple.subquot 1 s t ≃ₗ[ZMod 2] TwoE s t :=
  LinearEquiv.ofBijective
    (Submodule.liftQ _ (twoStepCouple.cycles 1 s t).subtype (by
      rintro ⟨e, _⟩ he
      rw [Submodule.mem_comap, Submodule.coe_subtype, hb, Submodule.mem_bot] at he; exact he))
    ⟨by
      rw [← LinearMap.ker_eq_bot]; ext q
      refine Submodule.Quotient.induction_on _ q fun ⟨e, _⟩ => ?_; simp [hb],
     fun e => ⟨Submodule.Quotient.mk ⟨e, by rw [hz]; trivial⟩, rfl⟩⟩

/-- `E₂ 0 1 ≃ₗ ZMod 2` for `twoStepCouple`. -/
def twoStepCouple_E2_01 : twoStepCouple.pageE 2 0 1 ≃ₗ[ZMod 2] ZMod 2 :=
  (twoStepCouple.pageE_equiv_subquot 2 0 1).trans <|
    (subquotTopBotEquiv 0 1
      (by
        ext e; simp only [BigradedExactCouple.cycles, Submodule.mem_comap, LinearMap.mem_range,
          Submodule.mem_top, iff_true]
        let e' : TwoE 0 1 := e
        let x : twoStepCouple.D (0 + 1 + (1 : ℕ)) (1 + (1 : ℕ)) :=
          fun _ => twoEquiv (Or.inl ⟨rfl, rfl⟩) e'
        refine ⟨x, ?_⟩
        rw [twoStep_iIter1]; funext ⟨h⟩
        exact twoStep_dCast_apply (s₁ := 0 + 1 + (1 : ℕ)) (t₁ := 1 + (1 : ℕ))
          (s₂ := 0 + 1 + 1) (t₂ := 1 + 1) (by omega) (by omega) x ⟨Or.inr ⟨by omega, by omega⟩⟩)
      (by
        ext e; simp only [BigradedExactCouple.boundaries, Submodule.mem_map, Submodule.mem_bot]
        exact ⟨fun ⟨_, _, h⟩ => by simp [BigradedExactCouple.j₀, twoStepCouple, twoJ] at h; exact h.symm,
          fun h => ⟨0, Submodule.zero_mem _, by rw [map_zero, h]⟩⟩)).trans
      (twoEquiv (Or.inl ⟨rfl, rfl⟩))

private lemma twoStep_cycles_22 : twoStepCouple.cycles 1 2 2 = ⊤ := by
  ext e; simp only [BigradedExactCouple.cycles, Submodule.mem_comap, LinearMap.mem_range,
    Submodule.mem_top, iff_true]
  exact ⟨0, by rw [map_zero]; change (0 : TwoD 3 2) = twoK 2 2 e; simp [twoK]; rfl⟩

private lemma twoStep_boundaries_22 : twoStepCouple.boundaries 1 2 2 = ⊥ := by
  ext e; simp only [BigradedExactCouple.boundaries, Submodule.mem_map, Submodule.mem_bot,
    LinearMap.mem_ker]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x = 0 := by
      funext ⟨h⟩
      simp only [BigradedExactCouple.iIterFrom, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, twoStep_iIter1, BigradedExactCouple.dCast_dCast] at hx
      have h1 := congrFun hx ⟨Or.inl ⟨by omega, by omega⟩⟩
      change (twoStepCouple.dCast (by omega) (by omega) x : TwoD 2 2)
        ⟨Or.inr ⟨rfl, rfl⟩⟩ = 0 at h1
      rw [twoStep_dCast_apply] at h1; exact h1
    rw [hx0, map_zero]
  · rintro rfl; exact ⟨0, map_zero _, map_zero _⟩

/-- `E₂ 2 2 ≃ₗ ZMod 2` for `twoStepCouple`. -/
def twoStepCouple_E2_22 : twoStepCouple.pageE 2 2 2 ≃ₗ[ZMod 2] ZMod 2 :=
  (twoStepCouple.pageE_equiv_subquot 2 2 2).trans <|
    (subquotTopBotEquiv 2 2 twoStep_cycles_22 twoStep_boundaries_22).trans
      (twoEquiv (Or.inr ⟨rfl, rfl⟩))

/-- The `d₂` differential `E₂ 0 1 →ₗ[ZMod 2] E₂ 2 2` is nonzero. -/
lemma twoStepCouple_d2_ne_zero : twoStepCouple.pageDiff 2 (by omega) 0 1 ≠ 0 := by
  intro h0
  let x1 : twoStepCouple.E 0 1 := fun _ => 1
  let d22 : twoStepCouple.D (1 + (1 : ℕ)) (1 + (1 : ℕ)) := fun _ => 1
  have hx1Z : x1 ∈ twoStepCouple.cycles 1 0 1 := by
    refine ⟨d22, ?_⟩
    rw [twoStep_iIter1]; funext ⟨h⟩
    exact twoStep_dCast_apply (s₁ := 0 + 1 + (1 : ℕ)) (t₁ := 1 + (1 : ℕ))
      (s₂ := 0 + 1 + 1) (t₂ := 1 + 1) (by omega) (by omega) d22 ⟨Or.inr ⟨by omega, by omega⟩⟩
  let e1 : (twoStepCouple.derivedIter 1).E 0 1 :=
    (twoStepCouple.iterIsoData 1).eEquiv 0 1 (Submodule.Quotient.mk ⟨x1, hx1Z⟩)
  have hval : twoStepCouple.pageDiff 2 (by omega) 0 1 e1 = 0 := LinearMap.congr_fun h0 e1
  have hne : twoStepCouple_E2_22 (twoStepCouple.pageDiff 2 (by omega) 0 1 e1) = 1 := by
    have hd := (twoStepCouple.iterIsoData 1).j_compat 1 1 d22
      ((twoStepCouple.derivedIter 1).k 0 1 e1)
      (((twoStepCouple.iterIsoData 1).k_compat 0 1 ⟨x1, hx1Z⟩).trans <| by
        rw [twoStep_iIter1]; funext ⟨h⟩
        change (1 : ZMod 2) = (twoStepCouple.dCast (s₁ := 1 + (1 : ℕ)) (t₁ := 1 + (1 : ℕ))
          (s₂ := 1 + 1) (t₂ := 1 + 1) (by omega) (by omega) d22 : TwoD 2 2) ⟨Or.inr ⟨rfl, rfl⟩⟩
        exact (twoStep_dCast_apply (s₁ := 1 + (1 : ℕ)) (t₁ := 1 + (1 : ℕ))
          (s₂ := 1 + 1) (t₂ := 1 + 1) (by omega) (by omega) d22 ⟨Or.inr ⟨rfl, rfl⟩⟩).symm)
    change twoStepCouple_E2_22
      ((twoStepCouple.derivedIter 1).eCast (by omega) (by omega)
        ((twoStepCouple.derivedIter 1).j 1 1 ((twoStepCouple.derivedIter 1).k 0 1 e1))) = 1
    rw [hd]
    have hcast : (twoStepCouple.derivedIter 1).eCast (s₁ := 1 + (1 : ℕ)) (t₁ := 1 + (1 : ℕ))
        (s₂ := 0 + (2 : ℕ)) (t₂ := 1 + (2 : ℕ) - 1) (by omega) (by omega)
        ((twoStepCouple.iterIsoData 1).eEquiv (1 + (1 : ℕ)) (1 + (1 : ℕ))
          (Submodule.Quotient.mk ⟨twoStepCouple.j₀ _ _ d22, _⟩)) =
        (twoStepCouple.iterIsoData 1).eEquiv 2 2
          (Submodule.Quotient.mk ⟨twoStepCouple.j₀ 2 2 d22,
            twoStepCouple.j₀_mem_cycles 1 2 2 d22⟩) := rfl
    rw [hcast]
    change twoEquiv (Or.inr ⟨rfl, rfl⟩)
      (subquotTopBotEquiv 2 2 twoStep_cycles_22 twoStep_boundaries_22
        (((twoStepCouple.iterIsoData 1).eEquiv 2 2).symm
          ((twoStepCouple.iterIsoData 1).eEquiv 2 2
            (Submodule.Quotient.mk ⟨twoStepCouple.j₀ 2 2 d22,
              twoStepCouple.j₀_mem_cycles 1 2 2 d22⟩)))) = 1
    rw [LinearEquiv.symm_apply_apply]
    change (twoStepCouple.j₀ 2 2 d22 : TwoE 2 2) ⟨Or.inr ⟨rfl, rfl⟩⟩ = 1
    exact twoStep_eCast_apply (by omega) (by omega) (twoJ 2 2 d22) ⟨Or.inr ⟨rfl, rfl⟩⟩
  rw [hval, map_zero] at hne
  exact zero_ne_one hne

/-- The `E₃` page vanishes identically because `d₂` cancels the sole pair `(0, 1) → (2, 2)`. -/
lemma twoStepCouple_E3_subsingleton (s t : ℤ) : Subsingleton (twoStepCouple.pageE 3 s t) := by
  refine (twoStepCouple.pageE_equiv_subquot 3 s t).subsingleton_congr.mpr ⟨fun q₁ q₂ => ?_⟩
  refine Submodule.Quotient.induction_on _ q₁ fun ⟨e₁, he₁⟩ => ?_
  refine Submodule.Quotient.induction_on _ q₂ fun ⟨e₂, he₂⟩ => ?_
  rw [Submodule.Quotient.eq]; change e₁ - e₂ ∈ twoStepCouple.boundaries 2 s t
  by_cases h0 : s = 0 ∧ t = 1
  · rcases h0 with ⟨rfl, rfl⟩
    rcases he₁ with ⟨x₁, hx₁⟩; rcases he₂ with ⟨x₂, hx₂⟩
    have hx1 : x₁ = 0 := funext fun ⟨hp⟩ => by omega
    have hx2 : x₂ = 0 := funext fun ⟨hp⟩ => by omega
    rw [hx1, map_zero] at hx₁; rw [hx2, map_zero] at hx₂
    have he10 : e₁ = 0 := funext fun ⟨hp⟩ => congrFun hx₁.symm ⟨Or.inl ⟨rfl, rfl⟩⟩
    have he20 : e₂ = 0 := funext fun ⟨hp⟩ => congrFun hx₂.symm ⟨Or.inl ⟨rfl, rfl⟩⟩
    rw [he10, he20, sub_self]; exact Submodule.zero_mem _
  · by_cases h2 : s = 2 ∧ t = 2
    · rcases h2 with ⟨rfl, rfl⟩
      refine ⟨fun _ => (e₁ - e₂ : TwoE 2 2) ⟨Or.inr ⟨rfl, rfl⟩⟩,
        funext fun ⟨hp⟩ => by omega, ?_⟩
      funext ⟨h⟩
      exact twoStep_eCast_apply (by omega) (by omega) (twoJ 2 2 _) ⟨h⟩
    · have : e₁ - e₂ = 0 := funext fun ⟨hp⟩ => by tauto
      rw [this]; exact Submodule.zero_mem _

end TwoStepSanityCheck

end SymmetryPhysics.Topology.GeometricBordism.ExactCouple
