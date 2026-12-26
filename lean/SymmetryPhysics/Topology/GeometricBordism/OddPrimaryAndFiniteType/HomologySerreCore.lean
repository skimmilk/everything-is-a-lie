/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.IntChainTensor

/-!
# Homological Spectral Sequence of a Filtered Integral Chain Complex

Constructs the first-quadrant homological spectral sequence associated to an increasingly filtered
chain complex of abelian groups `(C, d, F)` with `F_p C_n = 0` for `p < 0` and `F_n C_n = C_n`:

1. `FilteredIntChainComplex`, cycles `Z r p n`, boundaries `B r p n`, pages `Page r p n` and
   `E r p q := Page r p (p + q)`.
2. Differentials `diff r p n`, `diff_comp_diff`, page-to-page isomorphism `pageSuccEquiv`, and
   convergence `pageInfEquiv : Page (r + 1) p n ≃ₗ[ℤ] F_p H_n / F_{p-1} H_n` for `r ≥ n + 1`.
3. Noetherian finite-generation transfer theorems: `page_fg_succ`, `page_fg_of_le`,
   `fg_total_of_fg_E2`, and `fg_base_of_fg_total_and_E2`.
4. Concrete non-vacuous sanity check `homologySerreCore_sanity` on `ptFilteredComplex`.
-/

noncomputable section

universe u

namespace SymmetryPhysics.Topology.GeometricBordism.HomologySerre

/-! ### 1. Filtered Integral Chain Complexes and Homological Spectral Sequence -/

/-- An increasingly filtered chain complex of abelian groups with `F p n = ⊥` for `p < 0` and
`F n n = ⊤`. -/
structure FilteredIntChainComplex where
  C : ℕ → Type u
  [instAdd : ∀ n, AddCommGroup (C n)]
  d : ∀ n, C (n + 1) →ₗ[ℤ] C n
  d_d : ∀ n (x : C (n + 2)), d n (d (n + 1) x) = 0
  F : ℤ → ∀ n, Submodule ℤ (C n)
  F_neg : ∀ p : ℤ, p < 0 → ∀ n, F p n = ⊥
  F_mono : ∀ p n, F p n ≤ F (p + 1) n
  F_top : ∀ (n : ℕ), F (n : ℤ) n = ⊤
  F_d : ∀ p n (x : C (n + 1)), x ∈ F p (n + 1) → d n x ∈ F p n

attribute [instance] FilteredIntChainComplex.instAdd

namespace FilteredIntChainComplex

variable (C : FilteredIntChainComplex.{u})

lemma F_le {p₁ p₂ : ℤ} (h : p₁ ≤ p₂) (n : ℕ) : C.F p₁ n ≤ C.F p₂ n := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
  have hp : p₂ = p₁ + k := by omega
  rw [hp]; clear h hk hp
  induction k with
  | zero => simp
  | succ k ih => exact ih.trans (by simpa [add_assoc] using C.F_mono (p₁ + k) n)

lemma F_eq_top_of_ge {p : ℤ} {n : ℕ} (h : (n : ℤ) ≤ p) : C.F p n = ⊤ :=
  top_le_iff.mp ((le_of_eq (C.F_top n).symm).trans (C.F_le h n))

abbrev toComplex : IntChainComplex.{u} := ⟨C.C, C.d, C.d_d⟩
abbrev cycles (n : ℕ) : Submodule ℤ (C.C n) := C.toComplex.cycles n
abbrev boundaries (n : ℕ) : Submodule ℤ (C.cycles n) := C.toComplex.boundaries n
abbrev Homology (n : ℕ) : Type u := C.toComplex.Homology n
abbrev homologyMk (n : ℕ) : C.cycles n →ₗ[ℤ] C.Homology n := C.toComplex.homologyMk n

def filtHomology (p : ℤ) (n : ℕ) : Submodule ℤ (C.Homology n) :=
  Submodule.map (C.homologyMk n) (Submodule.comap (C.cycles n).subtype (C.F p n))

lemma filtHomology_neg {p : ℤ} (hp : p < 0) (n : ℕ) : C.filtHomology p n = ⊥ := by
  rw [eq_bot_iff]; rintro _ ⟨z, hz, rfl⟩
  have hz0 : z = 0 := Subtype.ext (by
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.coe_subtype, C.F_neg p hp n, Submodule.mem_bot] at hz; exact hz)
  simp [hz0]

lemma filtHomology_mono (p : ℤ) (n : ℕ) : C.filtHomology p n ≤ C.filtHomology (p + 1) n :=
  Submodule.map_mono (Submodule.comap_mono (C.F_mono p n))

lemma filtHomology_top (n : ℕ) : C.filtHomology (n : ℤ) n = ⊤ := by
  rw [eq_top_iff]; intro x _; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨z, by simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.coe_subtype, C.F_top]; trivial, rfl⟩

abbrev AssocGraded (p : ℤ) (n : ℕ) : Type u :=
  C.filtHomology p n ⧸ Submodule.comap (C.filtHomology p n).subtype (C.filtHomology (p - 1) n)

def Z (r : ℕ) (p : ℤ) (n : ℕ) : Submodule ℤ (C.C n) :=
  match n with | 0 => C.F p 0 | m + 1 => C.F p (m + 1) ⊓ Submodule.comap (C.d m) (C.F (p - r) m)

def B (r : ℕ) (p : ℤ) (n : ℕ) : Submodule ℤ (C.C n) :=
  C.F p n ⊓ Submodule.map (C.d n) (C.F (p + r) (n + 1))

def denom (r : ℕ) (p : ℤ) (n : ℕ) : Submodule ℤ (C.C n) :=
  match r with | 0 => C.F (p - 1) n | k + 1 => C.Z k (p - 1) n ⊔ C.B k p n

lemma Z_zero (p : ℤ) (n : ℕ) : C.Z 0 p n = C.F p n := by
  cases n with
  | zero => rfl
  | succ m => ext x; exact ⟨fun h => h.1, fun h => ⟨h, by simpa using C.F_d p m x h⟩⟩

lemma Z_antitone_r {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (p : ℤ) (n : ℕ) : C.Z r₂ p n ≤ C.Z r₁ p n := by
  cases n with
  | zero => exact le_rfl
  | succ m => exact inf_le_inf_left _ (Submodule.comap_mono (C.F_le (by omega) m))

lemma Z_shift_le (r : ℕ) (p : ℤ) (n : ℕ) : C.Z r (p - 1) n ≤ C.Z (r + 1) p n := by
  cases n with
  | zero => exact C.F_le (by omega) 0
  | succ m =>
    rintro x ⟨hx1, hx2⟩
    exact ⟨C.F_le (by omega) (m + 1) hx1,
      by simpa [show p - 1 - (r : ℤ) = p - ((r + 1 : ℕ) : ℤ) by push_cast; ring] using hx2⟩

lemma B_le_Z (r₁ r₂ : ℕ) (p : ℤ) (n : ℕ) : C.B r₁ p n ≤ C.Z r₂ p n := by
  cases n with
  | zero => exact inf_le_left
  | succ m =>
    rintro x ⟨hxF, u, _, rfl⟩
    exact ⟨hxF, show C.d m (C.d (m + 1) u) ∈ C.F (p - r₂) m by rw [C.d_d m u]; exact (C.F _ _).zero_mem⟩

def denomInZ (r : ℕ) (p : ℤ) (n : ℕ) : Submodule ℤ (C.Z r p n) :=
  Submodule.comap (C.Z r p n).subtype (C.denom r p n)

abbrev Page (r : ℕ) (p : ℤ) (n : ℕ) : Type u := C.Z r p n ⧸ C.denomInZ r p n
abbrev E (r : ℕ) (p q : ℕ) : Type u := C.Page r (p : ℤ) (p + q)
def pageMk (r : ℕ) (p : ℤ) (n : ℕ) : C.Z r p n →ₗ[ℤ] C.Page r p n := (C.denomInZ r p n).mkQ

lemma pageMk_eq_zero_iff {r : ℕ} {p : ℤ} {n : ℕ} (x : C.Z r p n) :
    C.pageMk r p n x = 0 ↔ x.1 ∈ C.denom r p n := Submodule.Quotient.mk_eq_zero _

def pageCast (r : ℕ) {p₁ p₂ : ℤ} {n₁ n₂ : ℕ} (hp : p₁ = p₂) (hn : n₁ = n₂) :
    C.Page r p₁ n₁ ≃ₗ[ℤ] C.Page r p₂ n₂ := by subst hp; subst hn; exact LinearEquiv.refl ℤ _

lemma pageCast_mk (r : ℕ) {p₁ p₂ : ℤ} (hp : p₁ = p₂) (n : ℕ) (u : C.Z r p₁ n) :
    C.pageCast r hp rfl (C.pageMk r p₁ n u) = C.pageMk r p₂ n ⟨u.1, hp ▸ u.2⟩ := by subst hp; rfl

lemma page_subsingleton_of_neg (r : ℕ) {p : ℤ} (hp : p < 0) (n : ℕ) : Subsingleton (C.Page r p n) := by
  have hZ : C.Z r p n = ⊥ := by
    cases n with
    | zero => exact C.F_neg p hp 0
    | succ m => exact le_bot_iff.mp (inf_le_left.trans (le_of_eq (C.F_neg p hp (m + 1))))
  exact ⟨fun x y => Quotient.inductionOn₂' x y fun a b => congrArg (C.pageMk r p n)
    (Subtype.ext (by
      have ha : a.1 = 0 := (Submodule.mem_bot ℤ).mp (hZ ▸ a.2)
      have hb : b.1 = 0 := (Submodule.mem_bot ℤ).mp (hZ ▸ b.2)
      rw [ha, hb]))⟩

lemma page_subsingleton_of_gt (r : ℕ) {p : ℤ} {n : ℕ} (h : (n : ℤ) < p) : Subsingleton (C.Page r p n) := by
  have hle : C.Z r p n ≤ C.denom r p n := by
    cases r with
    | zero => rw [denom, Z_zero, C.F_eq_top_of_ge (by omega : (n : ℤ) ≤ p - 1)]; exact le_top
    | succ k =>
      refine le_trans ?_ le_sup_left
      cases n with
      | zero => rw [Z, Z, C.F_eq_top_of_ge (by omega : (0 : ℤ) ≤ p - 1)]; exact le_top
      | succ m =>
        rintro x ⟨_, hx2⟩
        refine ⟨by rw [C.F_eq_top_of_ge (by omega : ((m + 1 : ℕ) : ℤ) ≤ p - 1)]; trivial, ?_⟩
        change C.d m x ∈ C.F (p - 1 - (k : ℤ)) m
        rw [show p - 1 - (k : ℤ) = p - ((k + 1 : ℕ) : ℤ) by omega]; exact hx2
  exact ⟨fun x y => Quotient.inductionOn₂' x y fun a b => by
    have h0 : ∀ u : C.Z r p n, C.pageMk r p n u = 0 := fun u => (C.pageMk_eq_zero_iff u).mpr (hle u.2)
    exact (h0 a).trans (h0 b).symm⟩

private lemma d_mem_Z {r : ℕ} {p : ℤ} {n : ℕ} {x : C.C (n + 1)} (hx : x ∈ C.Z r p (n + 1)) :
    C.d n x ∈ C.Z r (p - r) n := by
  cases n with
  | zero => exact hx.2
  | succ m => exact ⟨hx.2, show C.d m (C.d (m + 1) x) ∈ C.F (p - r - r) m by rw [C.d_d m x]; exact (C.F _ _).zero_mem⟩

private lemma d_mem_denom {r : ℕ} {p : ℤ} {n : ℕ} {x : C.C (n + 1)} (hx : x ∈ C.denom r p (n + 1)) :
    C.d n x ∈ C.denom r (p - r) n := by
  cases r with
  | zero =>
    show C.d n x ∈ C.F (p - (0 : ℕ) - 1) n
    rw [Nat.cast_zero, sub_zero]; exact C.F_d (p - 1) n x hx
  | succ k =>
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩; rw [map_add]
    have h1 : p - ((k + 1 : ℕ) : ℤ) = p - 1 - (k : ℤ) := by omega
    have h2 : p - ((k + 1 : ℕ) : ℤ) + (k : ℤ) = p - 1 := by omega
    refine Submodule.add_mem _ (Submodule.mem_sup_right ⟨?_, u, ?_, rfl⟩) ?_
    · rw [h1]; exact hu.2
    · rw [h2]; exact hu.1
    · rcases hv with ⟨_, w, _, rfl⟩; rw [C.d_d n w]; exact Submodule.zero_mem _

/-- Differential `d_r : Page r p n →ₗ[ℤ] Page r (p - r) (n - 1)` (zero when `n = 0`). -/
def diff (r : ℕ) (p : ℤ) (n : ℕ) : C.Page r p n →ₗ[ℤ] C.Page r (p - r) (n - 1) :=
  match n with
  | 0 => 0
  | m + 1 => Submodule.mapQ (C.denomInZ r p (m + 1)) (C.denomInZ r (p - r) m)
      ((C.d m).restrict fun _ hx => C.d_mem_Z hx) (fun _ hx => C.d_mem_denom hx)

lemma diff_mk (r : ℕ) (p : ℤ) (m : ℕ) (x : C.Z r p (m + 1)) :
    C.diff r p (m + 1) (C.pageMk r p (m + 1) x) = C.pageMk r (p - r) m ⟨C.d m x.1, C.d_mem_Z x.2⟩ := rfl

theorem diff_comp_diff (r : ℕ) (p : ℤ) (n : ℕ) (x : C.Page r p n) :
    C.diff r (p - r) (n - 1) (C.diff r p n x) = 0 := by
  cases n with
  | zero => simp [diff]
  | succ m => cases m with
    | zero => simp [diff]
    | succ k =>
      refine Quotient.inductionOn' x fun a => ?_
      change C.pageMk r (p - r - r) k ⟨C.d k (C.d (k + 1) a.1), _⟩ = 0
      rw [C.pageMk_eq_zero_iff]; dsimp only; rw [C.d_d k a.1]; exact Submodule.zero_mem _

def incomingRange (r : ℕ) (p : ℤ) (n : ℕ) : Submodule ℤ (C.Page r p n) :=
  LinearMap.range ((C.pageCast r (add_sub_cancel_right p (r : ℤ)) rfl).toLinearMap.comp (C.diff r (p + r) (n + 1)))

lemma pageMk_mem_incomingRange_iff {r : ℕ} {p : ℤ} {n : ℕ} (x : C.Z r p n) :
    C.pageMk r p n x ∈ C.incomingRange r p n ↔ x.1 ∈ C.denom r p n ⊔ C.B r p n := by
  constructor
  · rintro ⟨y, hy⟩; refine Quotient.inductionOn' y (fun w hw => ?_) hy
    change C.pageCast r (add_sub_cancel_right p (r : ℤ)) rfl (C.pageMk r (p + r - r) n ⟨C.d n w.1, _⟩) =
      C.pageMk r p n x at hw
    rw [C.pageCast_mk] at hw
    have hsub : C.d n w.1 - x.1 ∈ C.denom r p n := (Submodule.Quotient.eq (C.denomInZ r p n)).mp hw
    have hxB : C.d n w.1 ∈ C.B r p n := ⟨by simpa [add_sub_cancel_right] using w.2.2, w.1, w.2.1, rfl⟩
    rw [show x.1 = -(C.d n w.1 - x.1) + C.d n w.1 by abel]
    exact Submodule.add_mem_sup (Submodule.neg_mem _ hsub) hxB
  · intro hx; rcases Submodule.mem_sup.mp hx with ⟨u, hu, _, ⟨hvF, w, hwF, rfl⟩, huv⟩
    have hwZ : w ∈ C.Z r (p + r) (n + 1) := ⟨hwF, by change C.d n w ∈ C.F (p + r - r) n; rwa [add_sub_cancel_right]⟩
    refine ⟨C.pageMk r (p + r) (n + 1) ⟨w, hwZ⟩, ?_⟩
    change C.pageCast r (add_sub_cancel_right p (r : ℤ)) rfl (C.pageMk r (p + r - r) n ⟨C.d n w, _⟩) =
      C.pageMk r p n x
    rw [C.pageCast_mk]
    change (C.denomInZ r p n).mkQ _ = (C.denomInZ r p n).mkQ x
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change C.d n w - x.1 ∈ C.denom r p n
    rw [show C.d n w - x.1 = -u by rw [← huv]; abel]; exact Submodule.neg_mem _ hu

/-- **Page-to-page homology isomorphism:** `Page (r + 1) p n ≃ₗ[ℤ] ker d_r / im d_r`. -/
def pageSuccEquiv (r : ℕ) (p : ℤ) (n : ℕ) :
    C.Page (r + 1) p n ≃ₗ[ℤ]
      LinearMap.ker (C.diff r p n) ⧸ Submodule.comap (LinearMap.ker (C.diff r p n)).subtype (C.incomingRange r p n) := by
  let S := Submodule.comap (LinearMap.ker (C.diff r p n)).subtype (C.incomingRange r p n)
  have hincl : ∀ x : C.Z (r + 1) p n,
      C.pageMk r p n ⟨x.1, C.Z_antitone_r (Nat.le_succ r) p n x.2⟩ ∈ LinearMap.ker (C.diff r p n) := fun x => by
    cases n with
    | zero => rfl
    | succ m =>
      rw [LinearMap.mem_ker, C.diff_mk, C.pageMk_eq_zero_iff]
      cases r with
      | zero => show C.d m x.1 ∈ C.F (p - (0 : ℕ) - 1) m; rw [Nat.cast_zero, sub_zero]; exact x.2.2
      | succ k =>
        refine Submodule.mem_sup_left ?_
        have h1 : p - ((k + 1 : ℕ) : ℤ) - 1 = p - ((k + 2 : ℕ) : ℤ) := by omega
        cases m with
        | zero => change C.d 0 x.1 ∈ C.F (p - ((k + 1 : ℕ) : ℤ) - 1) 0; rw [h1]; exact x.2.2
        | succ j => exact ⟨by change C.d (j + 1) x.1 ∈ C.F _ _; rw [h1]; exact x.2.2,
            show C.d j (C.d (j + 1) x.1) ∈ C.F _ j by rw [C.d_d j x.1]; exact (C.F _ _).zero_mem⟩
  let toKer : C.Z (r + 1) p n →ₗ[ℤ] LinearMap.ker (C.diff r p n) :=
    { toFun := fun x => ⟨C.pageMk r p n ⟨x.1, C.Z_antitone_r (Nat.le_succ r) p n x.2⟩, hincl x⟩
      map_add' := fun x y => Subtype.ext (map_add (C.pageMk r p n) ⟨x.1, C.Z_antitone_r (Nat.le_succ r) p n x.2⟩
        ⟨y.1, C.Z_antitone_r (Nat.le_succ r) p n y.2⟩)
      map_smul' := fun c x => Subtype.ext (map_smul (C.pageMk r p n) c ⟨x.1, C.Z_antitone_r (Nat.le_succ r) p n x.2⟩) }
  have hker_eq : LinearMap.ker (S.mkQ.comp toKer) = C.denomInZ (r + 1) p n := by
    ext x; simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, S, Submodule.mem_comap, Submodule.coe_subtype, toKer,
      LinearMap.coe_mk, AddHom.coe_mk, C.pageMk_mem_incomingRange_iff, denomInZ, denom]
    constructor
    · intro hx; rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
      rw [← huv]
      refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right hv)
      cases r with
      | zero =>
        rw [C.Z_zero]; exact Submodule.mem_sup_left hu
      | succ k =>
        rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
        have hu₂B : u₂ ∈ C.B (k + 1) p n :=
          (inf_le_inf_left _ (Submodule.map_mono (C.F_le (by omega) (n + 1)))) hu₂
        have hu₁Z : u₁ ∈ C.Z (k + 1) (p - 1) n := by
          cases n with
          | zero => exact hu₁
          | succ m =>
            refine ⟨hu₁.1, ?_⟩
            have hdu : C.d m u₁ = C.d m x.1 - C.d m u₂ - C.d m v := by
              rw [← huv, map_add, map_add]; abel
            have hd2 : C.d m u₂ = 0 := by rcases hu₂ with ⟨_, w, _, rfl⟩; exact C.d_d m w
            have hdv : C.d m v = 0 := by rcases hv with ⟨_, w, _, rfl⟩; exact C.d_d m w
            change C.d m u₁ ∈ C.F (p - 1 - ((k + 1 : ℕ) : ℤ)) m
            rw [hdu, hd2, hdv, sub_zero, sub_zero, show p - 1 - ((k + 1 : ℕ) : ℤ) = p - ((k + 2 : ℕ) : ℤ) by omega]
            exact x.2.2
        exact Submodule.add_mem _ (Submodule.mem_sup_left hu₁Z) (Submodule.mem_sup_right hu₂B)
    · intro hx; rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
      rw [← huv]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (by
        cases r with
        | zero => rw [C.Z_zero] at hu; exact hu
        | succ k => exact Submodule.mem_sup_left (C.Z_antitone_r (Nat.le_succ k) (p - 1) n hu)))
        (Submodule.mem_sup_right hv)
  have hsurj : Function.Surjective (S.mkQ.comp toKer) := fun q => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective S q
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    cases n with
    | zero => exact ⟨⟨a.1, a.2⟩, rfl⟩
    | succ m =>
      change C.diff r p (m + 1) (C.pageMk r p (m + 1) a) = 0 at hy
      rw [C.diff_mk, C.pageMk_eq_zero_iff] at hy
      cases r with
      | zero => exact ⟨⟨a.1, a.2.1, by simpa [denom] using hy⟩, rfl⟩
      | succ k =>
        rcases Submodule.mem_sup.mp hy with ⟨z, hz, v, ⟨hvF, w, hwF, rfl⟩, hzw⟩
        have h1 : p - ((k + 1 : ℕ) : ℤ) + (k : ℤ) = p - 1 := by omega
        have h2 : p - 1 - (k : ℤ) = p - ((k + 1 : ℕ) : ℤ) := by omega
        have h3 : p - ((k + 1 : ℕ) : ℤ) - 1 = p - ((k + 2 : ℕ) : ℤ) := by omega
        rw [h1] at hwF
        have hwZ : w ∈ C.Z k (p - 1) (m + 1) := ⟨hwF, by change C.d m w ∈ C.F (p - 1 - (k : ℤ)) m; rw [h2]; exact hvF⟩
        have hzF : z ∈ C.F (p - ((k + 2 : ℕ) : ℤ)) m := by rw [← h3]; cases m with | zero => exact hz | succ _ => exact hz.1
        have hzw' : z + C.d m w = C.d m a.1 := hzw
        have haw : a.1 - w ∈ C.Z (k + 2) p (m + 1) :=
          ⟨Submodule.sub_mem _ a.2.1 (C.F_le (by omega) (m + 1) hwF), by
            rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, show C.d m a.1 - C.d m w = z by rw [← hzw']; abel]; exact hzF⟩
        refine ⟨⟨a.1 - w, haw⟩, congrArg S.mkQ (Subtype.ext ?_)⟩
        change (C.denomInZ (k + 1) p (m + 1)).mkQ ⟨a.1 - w, _⟩ = (C.denomInZ (k + 1) p (m + 1)).mkQ a
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        change (a.1 - w) - a.1 ∈ C.denom (k + 1) p (m + 1)
        rw [show (a.1 - w) - a.1 = -w by abel]; exact Submodule.neg_mem _ (Submodule.mem_sup_left hwZ)
  exact LinearEquiv.ofBijective (Submodule.liftQ _ (S.mkQ.comp toKer) (le_of_eq hker_eq.symm))
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ hker_eq.symm),
     fun q => let ⟨x, hx⟩ := hsurj q; ⟨C.pageMk (r + 1) p n x, hx⟩⟩

/-- **Convergence:** for `r ≥ n + 1` and `0 ≤ p ≤ n`, `Page (r + 1) p n ≃ₗ[ℤ] F_p H_n / F_{p-1} H_n`. -/
def pageInfEquiv (r : ℕ) (p : ℤ) (n : ℕ) (hp0 : 0 ≤ p) (hpn : p ≤ (n : ℤ)) (hr : n + 1 ≤ r) :
    C.Page (r + 1) p n ≃ₗ[ℤ] C.AssocGraded p n := by
  let S := Submodule.comap (C.filtHomology p n).subtype (C.filtHomology (p - 1) n)
  have hZ_cyc : ∀ x ∈ C.Z (r + 1) p n, x ∈ C.cycles n := fun x hx => by
    cases n with
    | zero => trivial
    | succ m =>
      have hx2 : C.d m x ∈ C.F (p - ((r + 1 : ℕ) : ℤ)) m := hx.2
      rw [C.F_neg _ (by omega) m, Submodule.mem_bot] at hx2; exact hx2
  have hZ_memF : ∀ x ∈ C.Z (r + 1) p n, x ∈ C.F p n := fun x hx => by
    cases n with | zero => exact hx | succ _ => exact hx.1
  let toFilt : C.Z (r + 1) p n →ₗ[ℤ] C.filtHomology p n :=
    { toFun := fun x => ⟨C.homologyMk n ⟨x.1, hZ_cyc x.1 x.2⟩, ⟨⟨x.1, hZ_cyc x.1 x.2⟩, hZ_memF x.1 x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add (C.homologyMk n) ⟨x.1, hZ_cyc x.1 x.2⟩ ⟨y.1, hZ_cyc y.1 y.2⟩)
      map_smul' := fun c x => Subtype.ext (map_smul (C.homologyMk n) c ⟨x.1, hZ_cyc x.1 x.2⟩) }
  have hker : LinearMap.ker (S.mkQ.comp toFilt) = C.denomInZ (r + 1) p n := by
    ext x; simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, S, Submodule.mem_comap, Submodule.coe_subtype, toFilt,
      LinearMap.coe_mk, AddHom.coe_mk, denomInZ, denom]
    constructor
    · rintro ⟨u, huF, huEq⟩; obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).mp huEq
      have hw1 : C.d n w = u.1 - x.1 := congrArg Subtype.val hw
      have hx : x.1 = u.1 - C.d n w := eq_sub_of_add_eq' (by rw [hw1]; abel)
      have huZ : u.1 ∈ C.Z r (p - 1) n := by
        cases n with
        | zero => exact huF
        | succ m => exact ⟨huF, show C.d m u.1 ∈ C.F (p - 1 - r) m by rw [show C.d m u.1 = 0 from u.2]; exact (C.F _ _).zero_mem⟩
      have hwB : -C.d n w ∈ C.B r p n :=
        ⟨by rw [show -C.d n w = x.1 - u.1 by rw [hx]; abel]; exact Submodule.sub_mem _ (hZ_memF x.1 x.2) (C.F_le (by omega) n huF),
         -w, by rw [C.F_eq_top_of_ge (by omega : ((n + 1 : ℕ) : ℤ) ≤ p + r)]; trivial, map_neg _ _⟩
      have hxeq : u.1 + -C.d n w = x.1 := by rw [hx]; abel
      rw [← hxeq]; exact Submodule.add_mem_sup huZ hwB
    · intro hx; rcases Submodule.mem_sup.mp hx with ⟨u, hu, _, ⟨_, w, _, rfl⟩, huv⟩
      have huCyc : u ∈ C.cycles n := by
        cases n with
        | zero => trivial
        | succ m =>
          have hu2 : C.d m u ∈ C.F (p - 1 - (r : ℤ)) m := hu.2
          rw [C.F_neg _ (by omega) m, Submodule.mem_bot] at hu2; exact hu2
      have huF : u ∈ C.F (p - 1) n := by cases n with | zero => exact hu | succ _ => exact hu.1
      refine ⟨⟨u, huCyc⟩, huF, (Submodule.Quotient.eq _).mpr ⟨-w, Subtype.ext ?_⟩⟩
      change C.d n (-w) = u - x.1; rw [← huv, map_neg]; abel
  have hsurj : Function.Surjective (S.mkQ.comp toFilt) := fun q => by
    obtain ⟨⟨_, ⟨z, hzF, rfl⟩⟩, rfl⟩ := Submodule.Quotient.mk_surjective S q
    exact ⟨⟨z.1, by cases n with
      | zero => exact hzF
      | succ m => exact ⟨hzF, show C.d m z.1 ∈ C.F (p - ((r + 1 : ℕ) : ℤ)) m by rw [show C.d m z.1 = 0 from z.2]; exact (C.F _ _).zero_mem⟩⟩, rfl⟩
  exact LinearEquiv.ofBijective (Submodule.liftQ _ (S.mkQ.comp toFilt) (le_of_eq hker.symm))
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ hker.symm),
     fun q => let ⟨x, hx⟩ := hsurj q; ⟨C.pageMk (r + 1) p n x, hx⟩⟩

/-! ### 2. Noetherian Finite-Generation Transfer Lemmas -/

theorem page_fg_succ (r : ℕ) (p : ℤ) (n : ℕ) [Module.Finite ℤ (C.Page r p n)] :
    Module.Finite ℤ (C.Page (r + 1) p n) := by
  have : IsNoetherian ℤ (C.Page r p n) := isNoetherian_of_isNoetherianRing_of_finite ℤ _
  have : Module.Finite ℤ (LinearMap.ker (C.diff r p n)) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  exact Module.Finite.equiv (C.pageSuccEquiv r p n).symm

theorem page_fg_of_le {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (p : ℤ) (n : ℕ) [Module.Finite ℤ (C.Page r₁ p n)] :
    Module.Finite ℤ (C.Page r₂ p n) := by
  induction h with | refl => infer_instance | step _ ih => exact C.page_fg_succ _ p n

/-- **Total FG from `E^2`:** if `E^2_{p, n - p}` is FG for all `p ≤ n`, then `H_n(C)` is FG. -/
theorem fg_total_of_fg_E2 (n : ℕ) (hE2 : ∀ p : ℕ, p ≤ n → Module.Finite ℤ (C.E 2 p (n - p))) :
    Module.Finite ℤ (C.Homology n) := by
  have hfilt : ∀ k : ℕ, k ≤ n → Module.Finite ℤ (C.filtHomology (k : ℤ) n) := fun k => by
    induction k with
    | zero =>
      intro _
      have : Module.Finite ℤ (C.Page 2 0 n) := by
        have h0 : Module.Finite ℤ (C.Page 2 0 (0 + n)) := hE2 0 (Nat.zero_le n)
        rwa [Nat.zero_add] at h0
      have : Module.Finite ℤ (C.Page (n + 2) 0 n) := C.page_fg_of_le (r₁ := 2) (r₂ := n + 2) (by omega) 0 n
      have : Module.Finite ℤ (C.AssocGraded 0 n) :=
        Module.Finite.equiv (C.pageInfEquiv (n + 1) 0 n le_rfl (Int.natCast_nonneg n) le_rfl)
      have hbot : Submodule.comap (C.filtHomology 0 n).subtype (C.filtHomology (0 - 1) n) = ⊥ := by
        rw [C.filtHomology_neg (p := (0 : ℤ) - 1) (by omega), Submodule.comap_bot, Submodule.ker_subtype]
      have : Module.Finite ℤ (Submodule.comap (C.filtHomology 0 n).subtype (C.filtHomology (0 - 1) n)) :=
        Module.Finite.of_fg_top ⟨∅, eq_top_iff.mpr fun z _ => by
          have hz : z = 0 := Subtype.ext ((Submodule.mem_bot ℤ).mp (hbot ▸ z.2))
          rw [hz]; exact Submodule.zero_mem _⟩
      exact Module.Finite.of_submodule_quotient (Submodule.comap (C.filtHomology 0 n).subtype (C.filtHomology (0 - 1) n))
    | succ k ih =>
      intro hkn
      have : Module.Finite ℤ (C.filtHomology (k : ℤ) n) := ih (by omega)
      have : Module.Finite ℤ (C.Page 2 ((k + 1 : ℕ) : ℤ) n) := by
        have h : Module.Finite ℤ (C.Page 2 ((k + 1 : ℕ) : ℤ) ((k + 1) + (n - (k + 1)))) := hE2 (k + 1) hkn
        rwa [Nat.add_sub_cancel' hkn] at h
      have : Module.Finite ℤ (C.Page (n + 2) ((k + 1 : ℕ) : ℤ) n) :=
        C.page_fg_of_le (r₁ := 2) (r₂ := n + 2) (by omega) _ n
      have : Module.Finite ℤ (C.AssocGraded ((k + 1 : ℕ) : ℤ) n) :=
        Module.Finite.equiv (C.pageInfEquiv (n + 1) ((k + 1 : ℕ) : ℤ) n (by omega) (by omega) le_rfl)
      let S := Submodule.comap (C.filtHomology ((k + 1 : ℕ) : ℤ) n).subtype (C.filtHomology (((k + 1 : ℕ) : ℤ) - 1) n)
      have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      have hSub : C.filtHomology (k : ℤ) n ≤ C.filtHomology ((k + 1 : ℕ) : ℤ) n := by
        simpa [Nat.cast_succ] using C.filtHomology_mono (k : ℤ) n
      let eS : C.filtHomology (k : ℤ) n ≃ₗ[ℤ] S :=
        { toFun := fun x => ⟨⟨x.1, hSub x.2⟩, by change x.1 ∈ C.filtHomology (((k + 1 : ℕ) : ℤ) - 1) n; rw [hk]; exact x.2⟩
          invFun := fun y => ⟨y.1.1, by have hy : y.1.1 ∈ C.filtHomology (((k + 1 : ℕ) : ℤ) - 1) n := y.2; rwa [hk] at hy⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have : Module.Finite ℤ S := Module.Finite.equiv eS
      exact Module.Finite.of_submodule_quotient S
  have : Module.Finite ℤ (C.filtHomology (n : ℤ) n) := hfilt n le_rfl
  exact Module.Finite.equiv ((LinearEquiv.ofEq _ _ (C.filtHomology_top n)).trans Submodule.topEquiv)

/-- **Base FG from total homology and `E^2`:** if `H_n(C)` is FG and `E^2_{p, n - 1 - p}` is FG for
all `p` with `p + 2 ≤ n`, then `E^2_{n, 0}` is FG. -/
theorem fg_base_of_fg_total_and_E2 (n : ℕ) [Module.Finite ℤ (C.Homology n)]
    (hE2 : ∀ p : ℕ, p + 2 ≤ n → Module.Finite ℤ (C.E 2 p (n - 1 - p))) :
    Module.Finite ℤ (C.E 2 n 0) := by
  have hStep : ∀ r : ℕ, 2 ≤ r → Module.Finite ℤ (C.Page (r + 1) (n : ℤ) n) →
      Module.Finite ℤ (C.Page r (n : ℤ) n) := fun r hr _ => by
    have : Subsingleton (C.Page r ((n : ℤ) + r) (n + 1)) := C.page_subsingleton_of_gt r (by omega)
    have hinc_bot : C.incomingRange r (n : ℤ) n = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨y, rfl⟩; rw [Subsingleton.elim y 0, map_zero]; exact Submodule.zero_mem _
    have hcomap_bot : Submodule.comap (LinearMap.ker (C.diff r (n : ℤ) n)).subtype (C.incomingRange r (n : ℤ) n) = ⊥ := by
      rw [hinc_bot, Submodule.comap_bot, Submodule.ker_subtype]
    have : Module.Finite ℤ (LinearMap.ker (C.diff r (n : ℤ) n)) :=
      Module.Finite.equiv ((C.pageSuccEquiv r (n : ℤ) n).trans (Submodule.quotEquivOfEqBot _ hcomap_bot))
    have : Module.Finite ℤ (C.Page r ((n : ℤ) - r) (n - 1)) := by
      by_cases hrn : r ≤ n
      · have : Module.Finite ℤ (C.Page 2 ((n - r : ℕ) : ℤ) (n - 1)) := by
          have h : Module.Finite ℤ (C.Page 2 ((n - r : ℕ) : ℤ) ((n - r) + (n - 1 - (n - r)))) := hE2 (n - r) (by omega)
          rwa [show (n - r) + (n - 1 - (n - r)) = n - 1 by omega] at h
        have : Module.Finite ℤ (C.Page r ((n - r : ℕ) : ℤ) (n - 1)) := C.page_fg_of_le (r₁ := 2) (r₂ := r) hr _ _
        exact Module.Finite.equiv (C.pageCast r (by omega : ((n - r : ℕ) : ℤ) = (n : ℤ) - r) rfl)
      · have : Subsingleton (C.Page r ((n : ℤ) - r) (n - 1)) := C.page_subsingleton_of_neg r (by omega) (n - 1)
        exact Module.Finite.of_fg_top ⟨∅, eq_top_iff.mpr fun z _ => by rw [Subsingleton.elim z 0]; exact Submodule.zero_mem _⟩
    exact module_finite_of_exact_int (LinearMap.ker (C.diff r (n : ℤ) n)).subtype (C.diff r (n : ℤ) n)
      (Submodule.range_subtype _).symm
  have hInf : Module.Finite ℤ (C.Page (n + 2) (n : ℤ) n) := by
    have : IsNoetherian ℤ (C.Homology n) := isNoetherian_of_isNoetherianRing_of_finite ℤ _
    have : Module.Finite ℤ (C.filtHomology (n : ℤ) n) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    exact Module.Finite.equiv (C.pageInfEquiv (n + 1) (n : ℤ) n (Int.natCast_nonneg n) le_rfl le_rfl).symm
  have hDown : ∀ k : ℕ, k ≤ n → Module.Finite ℤ (C.Page (n + 2 - k) (n : ℤ) n) := fun k => by
    induction k with
    | zero => intro _; simpa using hInf
    | succ k ih =>
      intro hkn; have hprev := ih (by omega)
      rw [show n + 2 - k = (n + 2 - (k + 1)) + 1 by omega] at hprev
      exact hStep (n + 2 - (k + 1)) (by omega) hprev
  have h2 := hDown n le_rfl
  rwa [show n + 2 - n = 2 by omega] at h2

end FilteredIntChainComplex

/-! ### 3. Concrete Non-Vacuous Sanity Check -/

private def ptC : ℕ → Type | 0 => ℤ | _ + 1 => PUnit.{1}
private instance (n : ℕ) : AddCommGroup (ptC n) :=
  match n with | 0 => inferInstanceAs (AddCommGroup ℤ) | _ + 1 => inferInstanceAs (AddCommGroup PUnit.{1})

/-- Concrete filtered complex concentrated in degree `0` (`C_0 = ℤ`, `C_{n+1} = 0`). -/
def ptFilteredComplex : FilteredIntChainComplex.{0} where
  C := ptC
  d _ := 0
  d_d _ _ := rfl
  F p _ := if 0 ≤ p then ⊤ else ⊥
  F_neg _ hp _ := if_neg (not_le.mpr hp)
  F_mono p _ := by split_ifs <;> first | exact le_rfl | exact bot_le | omega
  F_top n := if_pos (Int.natCast_nonneg n)
  F_d _ _ _ _ := by simp only [LinearMap.zero_apply]; exact Submodule.zero_mem _

theorem homologySerreCore_sanity :
    Module.Finite ℤ (ptFilteredComplex.Homology 0) ∧
    Module.Finite ℤ ((ptFilteredComplex.toComplex.tensor (ZMod 6)).Homology 0) ∧
    Nontrivial (ptFilteredComplex.Homology 0) := by
  have hE0 : ptFilteredComplex.E 2 0 0 ≃ₗ[ℤ] ℤ := by
    have hZ : ptFilteredComplex.Z 2 0 0 = ⊤ :=
      show (if (0 : ℤ) ≤ 0 then ⊤ else ⊥ : Submodule ℤ (ptFilteredComplex.C 0)) = ⊤ from if_pos le_rfl
    have hD : ptFilteredComplex.denom 2 0 0 = ⊥ := by
      have h1 : ptFilteredComplex.Z 1 (-1) 0 = ⊥ :=
        show (if (0 : ℤ) ≤ -1 then ⊤ else ⊥ : Submodule ℤ (ptFilteredComplex.C 0)) = ⊥ from if_neg (by omega)
      have h2 : ptFilteredComplex.B 1 0 0 = ⊥ := by
        rw [FilteredIntChainComplex.B, eq_bot_iff]; rintro _ ⟨_, _, _, rfl⟩; rfl
      change ptFilteredComplex.Z 1 (-1) 0 ⊔ ptFilteredComplex.B 1 0 0 = ⊥; rw [h1, h2, bot_sup_eq]
    have hDZ : ptFilteredComplex.denomInZ 2 0 0 = ⊥ := by
      rw [FilteredIntChainComplex.denomInZ, hD, Submodule.comap_bot, Submodule.ker_subtype]
    exact (Submodule.quotEquivOfEqBot _ hDZ).trans ((LinearEquiv.ofEq _ _ hZ).trans Submodule.topEquiv)
  have hFinE0 : Module.Finite ℤ (ptFilteredComplex.E 2 0 0) := Module.Finite.equiv hE0.symm
  have hH0 : Module.Finite ℤ (ptFilteredComplex.Homology 0) :=
    ptFilteredComplex.fg_total_of_fg_E2 0 (fun p hp => by obtain rfl : p = 0 := Nat.eq_zero_of_le_zero hp; exact hFinE0)
  have htf : ∀ n, NoZeroSMulDivisors ℤ (ptFilteredComplex.toComplex.C n) := fun n => by
    cases n with
    | zero => exact inferInstanceAs (NoZeroSMulDivisors ℤ ℤ)
    | succ _ => exact ⟨fun {_ _} _ => Or.inr rfl⟩
  have hT := IntChainComplex.fg_homology_tensor_of_fg ptFilteredComplex.toComplex htf (ZMod 6) 0 hH0
    (fun _ h => absurd h (Nat.succ_ne_zero _).symm)
  have hH0Equiv : ptFilteredComplex.Homology 0 ≃ₗ[ℤ] ℤ := by
    have hB : ptFilteredComplex.boundaries 0 = ⊥ := by rw [eq_bot_iff]; rintro _ ⟨_, rfl⟩; rfl
    exact (Submodule.quotEquivOfEqBot _ hB).trans Submodule.topEquiv
  exact ⟨hH0, hT, ⟨⟨hH0Equiv.symm 0, hH0Equiv.symm 1, fun h => zero_ne_one (hH0Equiv.symm.injective h)⟩⟩⟩

end SymmetryPhysics.Topology.GeometricBordism.HomologySerre
