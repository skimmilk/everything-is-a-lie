/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.FilteredDGACore

/-!
# Convergence, Edge Maps, Naturality, and Sanity Check for Filtered Mod-2 DGA Spectral Sequences

Building on `FilteredDGACore`, this module proves:
1. **Finite convergence:** `pageStabilizeEquiv`, `eInfEquivAssocGraded`, and `convergenceEquiv`
   (`E_r^{p, q} ≃ₗ F^p H^{p+q}(C) / F^{p+1} H^{p+q}(C)` for `r > max(p, q + 1)`).
2. **Edge maps and five-term exactness:** `baseEdge`, `fiberEdge`, `baseEdge_one_injective`,
   `range_baseEdge_one_eq_ker_fiberEdge_one`, `range_fiberEdge_one_eq_ker_d2`,
   `ker_baseEdge_two_eq_range_d2`, and `d2_injective_of_subsingleton_H1`.
3. **Naturality:** `FilteredDGAMorph` induces `mapPage` commuting with `diff`, `pageMul`,
   and cohomology.
4. **Non-vacuous sanity check:** `sanityDGA` and `sanityDGA_d2_nonzero`.
-/

noncomputable section

universe u v

namespace SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS

namespace FilteredMod2DGA

variable (C : FilteredMod2DGA.{u})

/-! ### 1. Stabilization and Finite Convergence -/

/-- Permanent cycles `Z_∞^p(n) = F^p A^n ∩ ker d`. -/
def ZInf (p n : ℕ) : Submodule (ZMod 2) (C.A n) := C.F p n ⊓ LinearMap.ker (C.d n)
/-- Permanent boundaries `B_∞^p(n) = F^p A^n ∩ im d`. -/
def BInf (p n : ℕ) : Submodule (ZMod 2) (C.A n) :=
  match n with | 0 => ⊥ | m + 1 => C.F p (m + 1) ⊓ LinearMap.range (C.d m)
/-- Denominator `Z_∞^{p+1}(n) ⊔ B_∞^p(n)` of `E_∞`. -/
def denomInf (p n : ℕ) : Submodule (ZMod 2) (C.A n) := C.ZInf (p + 1) n ⊔ C.BInf p n
/-- Infinity page `E_∞^{p, q}`. -/
abbrev EInf (p q : ℕ) : Type u :=
  C.ZInf p (p + q) ⧸ Submodule.comap (C.ZInf p (p + q)).subtype (C.denomInf p (p + q))

lemma Z_eq_ZInf {r p n : ℕ} (h : n + 1 < p + r) : C.Z r p n = C.ZInf p n := by
  ext x; simp only [Z, ZInf, Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker,
    C.F_eq_bot_of_lt h, Submodule.mem_bot]

lemma B_eq_BInf {r p n : ℕ} (h : p ≤ r) : C.B r p n = C.BInf p n := by
  cases n with
  | zero => rfl
  | succ m => simp [B, BInf, Nat.sub_eq_zero_of_le h, C.F_zero, Submodule.map_top]

/-- Stabilization isomorphism `E_r^{p, q} ≃ₗ E_∞^{p, q}` for all `r > max(p, q + 1)`. -/
def pageStabilizeEquiv {r p q : ℕ} (hrp : p < r) (hrq : q + 1 < r) :
    C.E r p q ≃ₗ[ZMod 2] C.EInf p q := by
  have hZ : C.Z r p (p + q) = C.ZInf p (p + q) := C.Z_eq_ZInf (by omega)
  have hD : C.denom r p (p + q) = C.denomInf p (p + q) := by
    cases r with
    | zero => omega
    | succ k => simp only [denom, denomInf]; rw [C.Z_eq_ZInf (by omega), C.B_eq_BInf (by omega)]
  refine Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hZ) ?_
  ext ⟨x, hx⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, denomInZ, hD]
  exact ⟨fun ⟨⟨y, _⟩, hy, hxy⟩ => by have : y = x := Subtype.ext_iff.mp hxy; rwa [← this],
    fun hx' => ⟨⟨x, hZ.symm ▸ hx⟩, hx', rfl⟩⟩

private lemma mem_BInf_of_sub_mem_coboundaries (p n : ℕ) {z w : C.cocycles n}
    (hF : z.1 + w.1 ∈ C.F p n) (hdiff : z - w ∈ C.coboundaries n) : z.1 + w.1 ∈ C.BInf p n := by
  cases n with
  | zero =>
    rw [coboundaries, Submodule.mem_bot] at hdiff
    have h0 : z.1 + w.1 = 0 := by simpa [C.zmod2_sub_eq_add] using congrArg Subtype.val hdiff
    rw [h0]; exact (C.BInf p 0).zero_mem
  | succ m =>
    rcases hdiff with ⟨u, hu⟩
    have hu' : C.d m u = z.1 - w.1 := congrArg Subtype.val hu
    rw [C.zmod2_sub_eq_add] at hu'
    exact ⟨hF, u, hu'⟩

private lemma sub_mem_coboundaries_of_mem_BInf (p n : ℕ) {z w : C.cocycles n} {b : C.A n}
    (hb : b ∈ C.BInf p n) (hsub : z.1 - w.1 = b) : z - w ∈ C.coboundaries n := by
  cases n with
  | zero => rw [BInf, Submodule.mem_bot] at hb; rw [hb] at hsub; exact Subtype.ext hsub
  | succ m => rcases hb with ⟨_, t, ht⟩; exact ⟨t, Subtype.ext (ht.trans hsub.symm)⟩

/-- Canonical convergence isomorphism `E_∞^{p, q} ≃ₗ F^p H^{p+q}(C) / F^{p+1} H^{p+q}(C)`. -/
def eInfEquivAssocGraded (p q : ℕ) : C.EInf p q ≃ₗ[ZMod 2] C.AssocGraded p q := by
  let n := p + q
  let φ : C.ZInf p n →ₗ[ZMod 2] C.filtCohomology p n :=
    { toFun := fun z => ⟨C.cohomologyMk n ⟨z.1, z.2.2⟩, ⟨⟨z.1, z.2.2⟩, z.2.1, rfl⟩⟩
      map_add' z₁ z₂ := Subtype.ext (map_add (C.cohomologyMk n) ⟨z₁.1, z₁.2.2⟩ ⟨z₂.1, z₂.2.2⟩)
      map_smul' := fun c z => Subtype.ext (map_smul (C.cohomologyMk n) c ⟨z.1, z.2.2⟩) }
  let ψ := (Submodule.comap (C.filtCohomology p n).subtype (C.filtCohomology (p + 1) n)).mkQ.comp φ
  have hker : LinearMap.ker ψ = Submodule.comap (C.ZInf p n).subtype (C.denomInf p n) := by
    ext z
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype, ψ, φ]
    constructor
    · rintro ⟨w, hwF, hwq⟩
      have hdiff := (Submodule.Quotient.eq _).mp hwq.symm
      have hb : z.1 + w.1 ∈ C.BInf p n :=
        C.mem_BInf_of_sub_mem_coboundaries p n ((C.F p n).add_mem z.2.1 (C.F_antitone p n hwF)) hdiff
      rw [show z.1 = w.1 + (z.1 + w.1) by rw [add_comm w.1, add_assoc, C.zmod2_add_self, add_zero]]
      exact Submodule.add_mem_sup ⟨hwF, w.2⟩ hb
    · intro hden
      rcases Submodule.mem_sup.mp hden with ⟨u, hu, b, hb, hzu⟩
      refine ⟨⟨u, hu.2⟩, hu.1, ?_⟩
      change C.cohomologyMk n ⟨u, hu.2⟩ = C.cohomologyMk n ⟨z.1, z.2.2⟩
      rw [← sub_eq_zero, ← map_sub]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      have hsub : u - z.1 = b := by
        rw [C.zmod2_sub_eq_add, ← hzu, ← add_assoc, C.zmod2_add_self, zero_add]
      exact C.sub_mem_coboundaries_of_mem_BInf p n hb hsub
  have hsurj : Function.Surjective ψ := fun y => Quotient.inductionOn' y fun ⟨_, w, hwF, rfl⟩ =>
    ⟨⟨w.1, hwF, w.2⟩, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective _ hsurj)

/-- Finite convergence: `E_r^{p, q} ≃ₗ F^p H^{p+q}(C) / F^{p+1} H^{p+q}(C)` for `r > max(p, q + 1)`. -/
def convergenceEquiv {r p q : ℕ} (hrp : p < r) (hrq : q + 1 < r) :
    C.E r p q ≃ₗ[ZMod 2] C.AssocGraded p q :=
  (C.pageStabilizeEquiv hrp hrq).trans (C.eInfEquivAssocGraded p q)

/-! ### 2. Edge Homomorphisms and Five-Term Exact Sequence -/

/-- Base edge homomorphism `E_2^{p, 0} →ₗ H^p(C)`. -/
def baseEdge (p : ℕ) : C.Page 2 p p →ₗ[ZMod 2] C.Cohomology p :=
  Submodule.liftQ (C.denomInZ 2 p p)
    { toFun := fun z => C.cohomologyMk p ⟨z.1, C.eq_zero_of_mem_F_of_lt (by omega) z.2.2⟩
      map_add' := fun z₁ z₂ => map_add (C.cohomologyMk p)
        ⟨z₁.1, C.eq_zero_of_mem_F_of_lt (by omega) z₁.2.2⟩
        ⟨z₂.1, C.eq_zero_of_mem_F_of_lt (by omega) z₂.2.2⟩
      map_smul' := fun c z =>
        map_smul (C.cohomologyMk p) c ⟨z.1, C.eq_zero_of_mem_F_of_lt (by omega) z.2.2⟩ }
    (fun z hz => by
      rw [LinearMap.mem_ker]; change C.cohomologyMk p _ = 0
      rcases Submodule.mem_sup.mp hz with ⟨u, hu, b, hb, hzu⟩
      have hu0 : u = 0 := C.eq_zero_of_mem_F_of_lt (Nat.lt_succ_self p) hu.1
      rw [hu0, zero_add] at hzu
      cases p with
      | zero =>
        rw [B, Submodule.mem_bot] at hb
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext (hzu.symm.trans hb))
      | succ m =>
        rcases hb with ⟨_, w, _, hw⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, Subtype.ext (hw.trans hzu)⟩)

lemma baseEdge_mk (p : ℕ) (z : C.Z 2 p p) :
    C.baseEdge p (C.pageMk 2 p p z) = C.cohomologyMk p ⟨z.1, C.eq_zero_of_mem_F_of_lt (by omega) z.2.2⟩ := rfl

/-- Fiber edge homomorphism `H^q(C) →ₗ Page 2 0 q`. -/
def fiberEdge (q : ℕ) : C.Cohomology q →ₗ[ZMod 2] C.Page 2 0 q :=
  Submodule.liftQ (C.coboundaries q)
    { toFun := fun z => C.pageMk 2 0 q ⟨z.1, by simp [C.F_zero],
        show C.d q z.1 ∈ C.F 2 (q + 1) by rw [show C.d q z.1 = 0 from z.2]; exact (C.F _ _).zero_mem⟩
      map_add' := fun z₁ z₂ => map_add (C.pageMk 2 0 q)
        ⟨z₁.1, by simp [C.F_zero], show C.d q z₁.1 ∈ C.F 2 (q + 1) by rw [show C.d q z₁.1 = 0 from z₁.2]; exact (C.F _ _).zero_mem⟩
        ⟨z₂.1, by simp [C.F_zero], show C.d q z₂.1 ∈ C.F 2 (q + 1) by rw [show C.d q z₂.1 = 0 from z₂.2]; exact (C.F _ _).zero_mem⟩
      map_smul' := fun c z => map_smul (C.pageMk 2 0 q) c ⟨z.1, by simp [C.F_zero],
        show C.d q z.1 ∈ C.F 2 (q + 1) by rw [show C.d q z.1 = 0 from z.2]; exact (C.F _ _).zero_mem⟩ }
    (fun z hz => by
      rw [LinearMap.mem_ker]; change C.pageMk 2 0 q _ = 0; rw [pageMk_eq_zero_iff]
      cases q with
      | zero => rw [coboundaries, Submodule.mem_bot] at hz; simp [congrArg Subtype.val hz]
      | succ m =>
        rcases hz with ⟨w, hw⟩
        exact Submodule.mem_sup_right ⟨by simp [C.F_zero], w, by simp [C.F_zero], congrArg Subtype.val hw⟩)

lemma fiberEdge_mk (q : ℕ) (z : C.cocycles q) :
    C.fiberEdge q (C.cohomologyMk q z) = C.pageMk 2 0 q ⟨z.1, by simp [C.F_zero],
      show C.d q z.1 ∈ C.F 2 (q + 1) by rw [show C.d q z.1 = 0 from z.2]; exact (C.F _ _).zero_mem⟩ := rfl

/-- Degree-1 base edge `E_2^{1, 0} →ₗ H^1(C)` is injective. -/
theorem baseEdge_one_injective : Function.Injective (C.baseEdge 1) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
  refine Quotient.inductionOn' x (fun z hz => ?_) hx
  change C.baseEdge 1 (C.pageMk 2 1 1 z) = 0 at hz; rw [baseEdge_mk] at hz
  rcases (Submodule.Quotient.mk_eq_zero _).mp hz with ⟨w, hw⟩
  change C.pageMk 2 1 1 z ∈ ⊥; rw [Submodule.mem_bot, pageMk_eq_zero_iff]
  exact Submodule.mem_sup_right ⟨z.2.1, w, by simp [C.F_zero], congrArg Subtype.val hw⟩

/-- Exactness at `H^1(C)`: `range (baseEdge 1) = ker (fiberEdge 1)`. -/
theorem range_baseEdge_one_eq_ker_fiberEdge_one :
    LinearMap.range (C.baseEdge 1) = LinearMap.ker (C.fiberEdge 1) := by
  ext x; refine Quotient.inductionOn' x fun z => ?_
  change (∃ y, C.baseEdge 1 y = C.cohomologyMk 1 z) ↔ C.fiberEdge 1 (C.cohomologyMk 1 z) = 0
  rw [fiberEdge_mk, pageMk_eq_zero_iff]
  constructor
  · rintro ⟨y, hy⟩; refine Quotient.inductionOn' y (fun w hw => ?_) hy
    change C.baseEdge 1 (C.pageMk 2 1 1 w) = C.cohomologyMk 1 z at hw
    rw [baseEdge_mk] at hw
    rcases (Submodule.Quotient.eq _).mp hw with ⟨u, hu⟩
    have hdu : C.d 0 u = w.1 + z.1 := by
      have hu' : C.d 0 u = w.1 - z.1 := congrArg Subtype.val hu
      rwa [C.zmod2_sub_eq_add] at hu'
    have hzw : z.1 = w.1 + C.d 0 u := by
      rw [hdu, ← add_assoc w.1, C.zmod2_add_self, zero_add]
    rw [hzw]
    exact Submodule.add_mem_sup ⟨w.2.1, show C.d 1 w.1 ∈ C.F 2 2 by
        rw [C.eq_zero_of_mem_F_of_lt (by omega) w.2.2]; exact (C.F _ _).zero_mem⟩
      ⟨by simp [C.F_zero], u, by simp [C.F_zero], rfl⟩
  · intro hden; rcases Submodule.mem_sup.mp hden with ⟨u, hu, b, ⟨_, w, _, rfl⟩, hzu⟩
    have hdu : C.d 1 u = 0 := by
      have hdz : C.d 1 z.1 = 0 := z.2; rw [← hzu, map_add, C.d_d 0 w, add_zero] at hdz; exact hdz
    refine ⟨C.pageMk 2 1 1 ⟨u, hu.1, show C.d 1 u ∈ C.F 3 2 by rw [hdu]; exact (C.F _ _).zero_mem⟩, ?_⟩
    rw [baseEdge_mk]; apply (Submodule.Quotient.eq _).mpr
    refine ⟨w, Subtype.ext ?_⟩; change C.d 0 w = u - z.1
    rw [C.zmod2_sub_eq_add, ← hzu, ← add_assoc u, C.zmod2_add_self, zero_add (C.d 0 w)]

/-- Exactness at `E_2^{0, 1}`: `range (fiberEdge 1) = ker (d_2 : E_2^{0, 1} → E_2^{2, 0})`. -/
theorem range_fiberEdge_one_eq_ker_d2 :
    LinearMap.range (C.fiberEdge 1) = LinearMap.ker (C.diff 2 0 1) := by
  ext x; refine Quotient.inductionOn' x fun z => ?_
  change (∃ y, C.fiberEdge 1 y = C.pageMk 2 0 1 z) ↔ C.pageMk 2 0 1 z ∈ LinearMap.ker (C.diff 2 0 1)
  rw [mem_ker_diff_iff]
  constructor
  · rintro ⟨y, hy⟩; refine Quotient.inductionOn' y (fun w hw => ?_) hy
    change C.fiberEdge 1 (C.cohomologyMk 1 w) = _ at hw; rw [fiberEdge_mk] at hw
    have hwZ : w.1 ∈ C.Z 2 0 1 := ⟨by simp [C.F_zero],
      show C.d 1 w.1 ∈ C.F 2 2 by rw [show C.d 1 w.1 = 0 from w.2]; exact (C.F _ _).zero_mem⟩
    have hzw : z.1 - w.1 ∈ C.denom 2 0 1 :=
      (C.pageMk_eq_zero_iff (z - ⟨w.1, hwZ⟩)).mp (by rw [map_sub, sub_eq_zero]; exact hw.symm)
    exact ⟨w.1, ⟨by simp [C.F_zero], show C.d 1 w.1 ∈ C.F 3 2 by
      rw [show C.d 1 w.1 = 0 from w.2]; exact (C.F _ _).zero_mem⟩, z.1 - w.1, hzw,
      by rw [C.zmod2_sub_eq_add, add_comm z.1, ← add_assoc, C.zmod2_add_self, zero_add]⟩
  · rintro ⟨u, hu, w, hw, hzu⟩
    refine ⟨C.cohomologyMk 1 ⟨u, C.eq_zero_of_mem_F_of_lt (by omega) hu.2⟩, ?_⟩
    rw [fiberEdge_mk, ← sub_eq_zero, ← map_sub, pageMk_eq_zero_iff]
    change u - z.1 ∈ C.denom 2 0 1
    rw [C.zmod2_sub_eq_add, hzu, ← add_assoc, C.zmod2_add_self, zero_add]; exact hw

/-- Kernel of `baseEdge 2 : E_2^{2, 0} → H^2(C)` equals `im(d_2 : E_2^{0, 1} → E_2^{2, 0})`. -/
theorem ker_baseEdge_two_eq_range_d2 :
    LinearMap.ker (C.baseEdge 2) = LinearMap.range (C.diff 2 0 1) := by
  ext x; refine Quotient.inductionOn' x fun z => ?_
  change C.baseEdge 2 (C.pageMk 2 2 2 z) = 0 ↔ ∃ y, C.diff 2 0 1 y = C.pageMk 2 2 2 z
  rw [baseEdge_mk]
  constructor
  · intro hz; rcases (Submodule.Quotient.mk_eq_zero _).mp hz with ⟨w, hw⟩
    have hdw : C.d 1 w = z.1 := congrArg Subtype.val hw
    have hwZ : w ∈ C.Z 2 0 1 := ⟨by simp [C.F_zero], show C.d 1 w ∈ C.F 2 2 by rw [hdw]; exact z.2.1⟩
    exact ⟨C.pageMk 2 0 1 ⟨w, hwZ⟩, by rw [diff_mk]; congr 1; exact Subtype.ext hdw⟩
  · rintro ⟨y, hy⟩; refine Quotient.inductionOn' y (fun w hw => ?_) hy
    have hzw : z.1 - C.d 1 w.1 ∈ C.denom 2 2 2 :=
      (C.pageMk_eq_zero_iff (z - ⟨C.d 1 w.1, C.d_mem_Z w.2⟩)).mp (by rw [map_sub, sub_eq_zero]; exact hw.symm)
    rcases Submodule.mem_sup.mp hzw with ⟨u, hu, b, ⟨_, v, _, rfl⟩, hsum⟩
    have hu0 : u = 0 := C.eq_zero_of_mem_F_of_lt (by omega) hu.1
    rw [hu0, zero_add] at hsum
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨v + w.1, Subtype.ext ?_⟩
    change C.d 1 (v + w.1) = z.1
    rw [map_add, hsum, C.zmod2_sub_eq_add, add_assoc, C.zmod2_add_self, add_zero]

/-- If `H^1(C) = 0`, then `d_2 : E_2^{0, 1} →ₗ E_2^{2, 0}` is injective. -/
theorem d2_injective_of_subsingleton_H1 [Subsingleton (C.Cohomology 1)] :
    Function.Injective (C.diff 2 0 1) := by
  rw [← LinearMap.ker_eq_bot, ← C.range_fiberEdge_one_eq_ker_d2, eq_bot_iff]
  rintro _ ⟨y, rfl⟩; rw [Subsingleton.elim y 0, map_zero]; exact Submodule.zero_mem _

end FilteredMod2DGA

/-! ### 3. Naturality under Filtration-Preserving DGA Morphisms -/

/-- A filtration-preserving morphism of filtered mod-2 DGAs. -/
structure FilteredDGAMorph (A : FilteredMod2DGA.{u}) (B : FilteredMod2DGA.{v}) where
  toFun : ∀ n, A.A n →ₗ[ZMod 2] B.A n
  map_d : ∀ n (x : A.A n), toFun (n + 1) (A.d n x) = B.d n (toFun n x)
  map_mul : ∀ {m n} (x : A.A m) (y : A.A n),
    toFun (m + n) (A.mul x y) = B.mul (toFun m x) (toFun n y)
  map_F : ∀ p n (x : A.A n), x ∈ A.F p n → toFun n x ∈ B.F p n

namespace FilteredDGAMorph

variable {A : FilteredMod2DGA.{u}} {B : FilteredMod2DGA.{v}} (f : FilteredDGAMorph A B)

lemma map_Z {r p n : ℕ} {x : A.A n} (hx : x ∈ A.Z r p n) : f.toFun n x ∈ B.Z r p n :=
  ⟨f.map_F p n x hx.1, show B.d n (f.toFun n x) ∈ B.F (p + r) (n + 1) by
    rw [← f.map_d n x]; exact f.map_F (p + r) (n + 1) _ hx.2⟩

lemma map_B {r p n : ℕ} {x : A.A n} (hx : x ∈ A.B r p n) : f.toFun n x ∈ B.B r p n := by
  cases n with
  | zero => rw [FilteredMod2DGA.B, Submodule.mem_bot] at hx; simp [hx]
  | succ m =>
    rcases hx with ⟨hxF, u, huF, rfl⟩
    exact ⟨f.map_F p (m + 1) _ hxF, f.toFun m u, f.map_F (p - r) m u huF, (f.map_d m u).symm⟩

lemma map_denom {r p n : ℕ} {x : A.A n} (hx : x ∈ A.denom r p n) : f.toFun n x ∈ B.denom r p n := by
  cases r with
  | zero => exact f.map_F (p + 1) n x hx
  | succ k =>
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, b, hb, rfl⟩
    rw [map_add]; exact Submodule.add_mem_sup (f.map_Z hu) (f.map_B hb)

/-- Induced morphism on every spectral sequence page `E_r`. -/
def mapPage (r p n : ℕ) : A.Page r p n →ₗ[ZMod 2] B.Page r p n :=
  Submodule.mapQ (A.denomInZ r p n) (B.denomInZ r p n)
    ((f.toFun n).restrict fun _ hx => f.map_Z hx) (fun _ hx => f.map_denom hx)

@[simp] lemma mapPage_mk (r p n : ℕ) (z : A.Z r p n) :
    f.mapPage r p n (A.pageMk r p n z) = B.pageMk r p n ⟨f.toFun n z.1, f.map_Z z.2⟩ := rfl

lemma mapPage_diff (r p n : ℕ) (x : A.Page r p n) :
    f.mapPage r (p + r) (n + 1) (A.diff r p n x) = B.diff r p n (f.mapPage r p n x) := by
  refine Quotient.inductionOn' x fun z => ?_
  change f.mapPage r _ _ (A.diff r p n (A.pageMk r p n z)) =
    B.diff r p n (f.mapPage r p n (A.pageMk r p n z))
  rw [FilteredMod2DGA.diff_mk, mapPage_mk, mapPage_mk, FilteredMod2DGA.diff_mk]
  congr 1; exact Subtype.ext (f.map_d n z.1)

lemma mapPage_mul (r : ℕ) {p₁ n₁ p₂ n₂ : ℕ} (x : A.Page r p₁ n₁) (y : A.Page r p₂ n₂) :
    f.mapPage r (p₁ + p₂) (n₁ + n₂) (A.pageMul r x y) =
      B.pageMul r (f.mapPage r p₁ n₁ x) (f.mapPage r p₂ n₂ y) := by
  refine Quotient.inductionOn' x fun x => Quotient.inductionOn' y fun y => ?_
  change f.mapPage r _ _ (A.pageMul r (A.pageMk r _ _ x) (A.pageMk r _ _ y)) =
    B.pageMul r (f.mapPage r _ _ (A.pageMk r _ _ x)) (f.mapPage r _ _ (A.pageMk r _ _ y))
  rw [FilteredMod2DGA.pageMul_mk, mapPage_mk, mapPage_mk, mapPage_mk, FilteredMod2DGA.pageMul_mk]
  congr 1; exact Subtype.ext (f.map_mul x.1 y.1)

/-- Induced map on total cohomology `H^n(A) →ₗ H^n(B)`. -/
def mapCohomology (n : ℕ) : A.Cohomology n →ₗ[ZMod 2] B.Cohomology n :=
  Submodule.mapQ (A.coboundaries n) (B.coboundaries n)
    ((f.toFun n).restrict fun z hz => by
      change B.d n (f.toFun n z) = 0; rw [← f.map_d n z, show A.d n z = 0 from hz, map_zero])
    (by
      cases n with
      | zero => simp [FilteredMod2DGA.coboundaries]
      | succ m => rintro _ ⟨w, rfl⟩; exact ⟨f.toFun m w, Subtype.ext (f.map_d m w).symm⟩)

lemma mapCohomology_baseEdge (p : ℕ) (x : A.Page 2 p p) :
    f.mapCohomology p (A.baseEdge p x) = B.baseEdge p (f.mapPage 2 p p x) := by
  refine Quotient.inductionOn' x fun z => ?_
  change f.mapCohomology p (A.baseEdge p (A.pageMk 2 p p z)) =
    B.baseEdge p (f.mapPage 2 p p (A.pageMk 2 p p z))
  rw [FilteredMod2DGA.baseEdge_mk, mapPage_mk, FilteredMod2DGA.baseEdge_mk]; rfl

lemma mapPage_fiberEdge (q : ℕ) (x : A.Cohomology q) :
    f.mapPage 2 0 q (A.fiberEdge q x) = B.fiberEdge q (f.mapCohomology q x) := by
  refine Quotient.inductionOn' x fun z => ?_
  change f.mapPage 2 0 q (A.fiberEdge q (A.cohomologyMk q z)) =
    B.fiberEdge q (f.mapCohomology q (A.cohomologyMk q z))
  rw [FilteredMod2DGA.fiberEdge_mk, mapPage_mk]; rfl

end FilteredDGAMorph

/-! ### 4. Concrete Non-Vacuous Sanity Check -/

private def zmod2Mul : ZMod 2 →ₗ[ZMod 2] ZMod 2 →ₗ[ZMod 2] ZMod 2 where
  toFun a :=
    { toFun := fun b => a * b
      map_add' := mul_add a
      map_smul' := fun c b => by simp only [smul_eq_mul, RingHom.id_apply]; ring }
  map_add' _ _ := LinearMap.ext fun _ => add_mul _ _ _
  map_smul' _ _ := LinearMap.ext fun _ => mul_assoc _ _ _

/-- Explicit filtered mod-2 DGA with `A^n = 𝔽₂`, `d_1 = id`, `d_n = 0` (`n ≠ 1`), filtration
`F^p A^n = ⊤` iff `p = 0 ∨ (n = 2 ∧ p ≤ 2)`, and unit multiplication from degree `0`. -/
def sanityDGA : FilteredMod2DGA.{0} where
  A := fun _ => ZMod 2
  d := fun n => if n = 1 then LinearMap.id else 0
  d_d := fun n x => by by_cases h : n = 1 <;> simp [h]
  mul := fun {m n} => if m = 0 ∨ n = 0 then zmod2Mul else 0
  F := fun p n => if p = 0 ∨ (n = 2 ∧ p ≤ 2) then ⊤ else ⊥
  F_zero := fun n => by simp
  F_antitone := fun p n => by
    by_cases h : p + 1 = 0 ∨ (n = 2 ∧ p + 1 ≤ 2)
    · have h' : p = 0 ∨ (n = 2 ∧ p ≤ 2) := by omega
      rw [if_pos h, if_pos h']
    · rw [if_neg h]; exact bot_le
  F_d := fun p n x hx => by
    by_cases hn : n = 1
    · subst hn; by_cases hp : p = 0 <;> simp_all
    · simp [hn]
  F_mul := fun p₁ p₂ {m n} x y hx hy => by
    by_cases h0 : m = 0 ∨ n = 0
    · rcases h0 with rfl | rfl
      · by_cases hp1 : p₁ = 0
        · subst hp1; split_ifs at hy ⊢ <;> simp_all [zmod2Mul]
        · have hx0 : x = 0 := by simp [hp1] at hx; exact hx
          simp [hx0]
      · by_cases hp2 : p₂ = 0
        · subst hp2; split_ifs at hx ⊢ <;> simp_all [zmod2Mul]
        · have hy0 : y = 0 := by simp [hp2] at hy; exact hy
          simp [hy0]
    · simp [h0]
  F_finite := fun n => by
    have h : ¬ (n + 1 = 0 ∨ (n = 2 ∧ n + 1 ≤ 2)) := by omega
    rw [if_neg h]
  leibniz := fun {m n} x y => by
    have hcast : ∀ {a b : ℕ} (h : a = b) (z : ZMod 2), degCast (A := fun _ => ZMod 2) h z = z := by
      intro _ _ h _; subst h; rfl
    rw [hcast]
    by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> by_cases hm1 : m = 1 <;> by_cases hn1 : n = 1 <;>
      simp_all [zmod2Mul]

/-- Non-vacuous sanity check: in `sanityDGA`, `d_2 : E_2^{0, 1} → E_2^{2, 0}` is nonzero. -/
theorem sanityDGA_d2_nonzero :
    ∃ x : sanityDGA.Page 2 0 1, sanityDGA.diff 2 0 1 x ≠ 0 := by
  let z : sanityDGA.Z 2 0 1 := ⟨(1 : ZMod 2),
    ⟨show (1 : ZMod 2) ∈ sanityDGA.F 0 1 by simp only [sanityDGA, ↓reduceIte, true_or]; exact Submodule.mem_top,
     show sanityDGA.d 1 (1 : ZMod 2) ∈ sanityDGA.F 2 2 by simp only [sanityDGA, ↓reduceIte, le_refl, and_self, or_true]; exact Submodule.mem_top⟩⟩
  refine ⟨sanityDGA.pageMk 2 0 1 z, ?_⟩
  rw [FilteredMod2DGA.diff_mk, ne_eq, FilteredMod2DGA.pageMk_eq_zero_iff]
  intro hden
  rcases Submodule.mem_sup.mp hden with ⟨u, hu, b, ⟨_, w, hw, rfl⟩, h1⟩
  have hu0 : u = 0 := by have := hu.1; simp [sanityDGA] at this; exact this
  have hw0 : w = 0 := by simp [sanityDGA] at hw; exact hw
  rw [hu0, hw0, map_zero, add_zero] at h1
  change (0 : ZMod 2) = 1 at h1
  exact one_ne_zero h1.symm

end SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
