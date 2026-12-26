/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPFilteredDGA

/-!
# Convergence, Edge Maps, and Algebraic Serre Exact Sequence on Filtered Mod-`p` DGAs

Establishes finite convergence, edge homomorphisms, page-survival isomorphisms, and the
algebraic Serre exact sequence for any `FilteredModPDGA p`:

1. **Finite convergence (`pageStabilizeEquiv`, `eInfEquivAssocGraded`, `convergenceEquiv`):**
   `E_r^{s, q} ≃ₗ F^s H^{s+q}(C) / F^{s+1} H^{s+q}(C)` for `r > max(s, q + 1)`.
2. **Edge maps (`baseEdge`, `fiberEdge`) and page-survival (`pageSuccIsoOfZero`,
   `pageIsoOfZeroRange`, `subsingleton_E_of_page`).**
3. **Algebraic Serre exact sequence (`fiberPageEquiv`, `basePageEquiv`, `dgaTransgression`,
   `dga_exact_at_total`, `dga_exact_at_fiber`, `dga_exact_at_base`)** and acyclic-total base
   vanishing/surjectivity helpers for Eilenberg–MacLane path-loop fibrations.
-/

noncomputable section

universe u

namespace SymmetryPhysics.Topology.GeometricBordism.ModPFilteredDGASS

namespace FilteredModPDGA

variable {p : ℕ} (C : FilteredModPDGA.{u} p)

/-! ### 1. Stabilization and Finite Convergence -/

def ZInf (s n : ℕ) : Submodule (ZMod p) (C.A n) := C.F s n ⊓ LinearMap.ker (C.d n)

def BInf (s n : ℕ) : Submodule (ZMod p) (C.A n) :=
  match n with | 0 => ⊥ | m + 1 => C.F s (m + 1) ⊓ LinearMap.range (C.d m)

def denomInf (s n : ℕ) : Submodule (ZMod p) (C.A n) := C.ZInf (s + 1) n ⊔ C.BInf s n

abbrev EInf (s q : ℕ) : Type u :=
  C.ZInf s (s + q) ⧸ Submodule.comap (C.ZInf s (s + q)).subtype (C.denomInf s (s + q))

lemma Z_eq_ZInf {r s n : ℕ} (h : n + 1 < s + r) : C.Z r s n = C.ZInf s n := by
  ext x; simp only [Z, ZInf, Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker,
    C.F_eq_bot_of_lt h, Submodule.mem_bot]

lemma B_eq_BInf {r s n : ℕ} (h : s ≤ r) : C.B r s n = C.BInf s n := by
  cases n with
  | zero => rfl
  | succ m => simp [B, BInf, Nat.sub_eq_zero_of_le h, C.F_zero, Submodule.map_top]

/-- Stabilization isomorphism `E_r^{s, q} ≃ₗ E_∞^{s, q}` for `r > max(s, q + 1)`. -/
def pageStabilizeEquiv {r s q : ℕ} (hrs : s < r) (hrq : q + 1 < r) :
    C.E r s q ≃ₗ[ZMod p] C.EInf s q := by
  have hZ : C.Z r s (s + q) = C.ZInf s (s + q) := C.Z_eq_ZInf (by omega)
  have hD : C.denom r s (s + q) = C.denomInf s (s + q) := by
    cases r with
    | zero => omega
    | succ k => simp only [denom, denomInf]; rw [C.Z_eq_ZInf (by omega), C.B_eq_BInf (by omega)]
  refine Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hZ) ?_
  ext ⟨x, hx⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, denomInZ, hD]
  exact ⟨fun ⟨⟨y, _⟩, hy, hxy⟩ => by have : y = x := Subtype.ext_iff.mp hxy; rwa [← this],
    fun hx' => ⟨⟨x, hZ.symm ▸ hx⟩, hx', rfl⟩⟩

private lemma mem_BInf_of_sub_mem_coboundaries (s n : ℕ) {z w : C.cocycles n}
    (hF : z.1 - w.1 ∈ C.F s n) (hdiff : z - w ∈ C.coboundaries n) : z.1 - w.1 ∈ C.BInf s n := by
  cases n with
  | zero =>
    rw [coboundaries, Submodule.mem_bot] at hdiff
    have h0 : z.1 - w.1 = 0 := congrArg Subtype.val hdiff
    rw [h0]; exact (C.BInf s 0).zero_mem
  | succ m =>
    rcases hdiff with ⟨u, hu⟩
    exact ⟨hF, u, congrArg Subtype.val hu⟩

private lemma sub_mem_coboundaries_of_mem_BInf (s n : ℕ) {z w : C.cocycles n} {b : C.A n}
    (hb : b ∈ C.BInf s n) (hsub : z.1 - w.1 = b) : z - w ∈ C.coboundaries n := by
  cases n with
  | zero => rw [BInf, Submodule.mem_bot] at hb; rw [hb] at hsub; exact Subtype.ext hsub
  | succ m => rcases hb with ⟨_, t, ht⟩; exact ⟨t, Subtype.ext (ht.trans hsub.symm)⟩

/-- Canonical convergence isomorphism `E_∞^{s, q} ≃ₗ F^s H^{s+q}(C) / F^{s+1} H^{s+q}(C)`. -/
def eInfEquivAssocGraded (s q : ℕ) : C.EInf s q ≃ₗ[ZMod p] C.AssocGraded s q := by
  let n := s + q
  let φ : C.ZInf s n →ₗ[ZMod p] C.filtCohomology s n :=
    { toFun := fun z => ⟨C.cohomologyMk n ⟨z.1, z.2.2⟩, ⟨⟨z.1, z.2.2⟩, z.2.1, rfl⟩⟩
      map_add' z₁ z₂ := Subtype.ext (map_add (C.cohomologyMk n) ⟨z₁.1, z₁.2.2⟩ ⟨z₂.1, z₂.2.2⟩)
      map_smul' := fun c z => Subtype.ext (map_smul (C.cohomologyMk n) c ⟨z.1, z.2.2⟩) }
  let ψ := (Submodule.comap (C.filtCohomology s n).subtype (C.filtCohomology (s + 1) n)).mkQ.comp φ
  have hker : LinearMap.ker ψ = Submodule.comap (C.ZInf s n).subtype (C.denomInf s n) := by
    ext z
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype, ψ, φ]
    constructor
    · rintro ⟨w, hwF, hwq⟩
      have hdiff := (Submodule.Quotient.eq _).mp hwq.symm
      have hb : z.1 - w.1 ∈ C.BInf s n :=
        C.mem_BInf_of_sub_mem_coboundaries s n ((C.F s n).sub_mem z.2.1 (C.F_antitone s n hwF)) hdiff
      rw [show z.1 = w.1 + (z.1 - w.1) from (add_sub_cancel w.1 z.1).symm]
      exact Submodule.add_mem_sup ⟨hwF, w.2⟩ hb
    · intro hden
      rcases Submodule.mem_sup.mp hden with ⟨u, hu, b, hb, hzu⟩
      refine ⟨⟨u, hu.2⟩, hu.1, ?_⟩
      change C.cohomologyMk n ⟨u, hu.2⟩ = C.cohomologyMk n ⟨z.1, z.2.2⟩
      rw [← sub_eq_zero, ← map_sub]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      have hsub : u - z.1 = -b := by rw [← hzu, sub_add_cancel_left]
      exact C.sub_mem_coboundaries_of_mem_BInf s n ((C.BInf s n).neg_mem hb) hsub
  have hsurj : Function.Surjective ψ := fun y => Quotient.inductionOn' y fun ⟨_, w, hwF, rfl⟩ =>
    ⟨⟨w.1, hwF, w.2⟩, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective _ hsurj)

/-- Finite convergence: `E_r^{s, q} ≃ₗ F^s H^{s+q}(C) / F^{s+1} H^{s+q}(C)` for `r > max(s, q + 1)`. -/
def convergenceEquiv {r s q : ℕ} (hrs : s < r) (hrq : q + 1 < r) :
    C.E r s q ≃ₗ[ZMod p] C.AssocGraded s q :=
  (C.pageStabilizeEquiv hrs hrq).trans (C.eInfEquivAssocGraded s q)

/-! ### 2. Edge Homomorphisms and Page-Survival Isomorphisms -/

/-- Base edge homomorphism `E_2^{s, 0} →ₗ H^s(C)`. -/
def baseEdge (s : ℕ) : C.Page 2 s s →ₗ[ZMod p] C.Cohomology s :=
  Submodule.liftQ (C.denomInZ 2 s s)
    { toFun := fun z => C.cohomologyMk s ⟨z.1, C.eq_zero_of_mem_F_of_lt (by omega) z.2.2⟩
      map_add' := fun z₁ z₂ => map_add (C.cohomologyMk s)
        ⟨z₁.1, C.eq_zero_of_mem_F_of_lt (by omega) z₁.2.2⟩ ⟨z₂.1, C.eq_zero_of_mem_F_of_lt (by omega) z₂.2.2⟩
      map_smul' := fun c z =>
        map_smul (C.cohomologyMk s) c ⟨z.1, C.eq_zero_of_mem_F_of_lt (by omega) z.2.2⟩ }
    (fun z hz => by
      rw [LinearMap.mem_ker]; change C.cohomologyMk s _ = 0
      rcases Submodule.mem_sup.mp hz with ⟨u, hu, b, hb, hzu⟩
      have hu0 : u = 0 := C.eq_zero_of_mem_F_of_lt (Nat.lt_succ_self s) hu.1
      rw [hu0, zero_add] at hzu
      cases s with
      | zero => rw [B, Submodule.mem_bot] at hb; exact (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext (hzu.symm.trans hb))
      | succ m => rcases hb with ⟨_, w, _, hw⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, Subtype.ext (hw.trans hzu)⟩)

lemma baseEdge_mk (s : ℕ) (z : C.Z 2 s s) :
    C.baseEdge s (C.pageMk 2 s s z) = C.cohomologyMk s ⟨z.1, C.eq_zero_of_mem_F_of_lt (by omega) z.2.2⟩ := rfl

/-- Fiber edge homomorphism `H^q(C) →ₗ Page 2 0 q`. -/
def fiberEdge (q : ℕ) : C.Cohomology q →ₗ[ZMod p] C.Page 2 0 q :=
  Submodule.liftQ (C.coboundaries q)
    { toFun := fun z => C.pageMk 2 0 q ⟨z.1, by simp [C.F_zero],
        show C.d q z.1 ∈ C.F 2 (q + 1) by rw [show C.d q z.1 = 0 from z.2]; exact (C.F _ _).zero_mem⟩
      map_add' := fun z₁ z₂ => map_add (C.pageMk 2 0 q)
        ⟨z₁.1, by simp [C.F_zero], show C.d q z₁.1 ∈ C.F 2 (q + 1) by rw [show C.d q z₁.1 = 0 from z₁.2]; exact (C.F _ _).zero_mem⟩
        ⟨z₂.1, by simp [C.F_zero], show C.d q z₂.1 ∈ C.F 2 (q + 1) by rw [show C.d q z₂.1 = 0 from z₂.2]; exact (C.F _ _).zero_mem⟩
      map_smul' := fun c z => map_smul (C.pageMk 2 0 q) c
        ⟨z.1, by simp [C.F_zero], show C.d q z.1 ∈ C.F 2 (q + 1) by rw [show C.d q z.1 = 0 from z.2]; exact (C.F _ _).zero_mem⟩ }
    (fun z hz => by
      rw [LinearMap.mem_ker]; change C.pageMk 2 0 q _ = 0; rw [pageMk_eq_zero_iff]
      cases q with
      | zero => have h0 : z = 0 := hz; rw [h0]; exact (C.denom 2 0 0).zero_mem
      | succ m => rcases hz with ⟨w, hw⟩; exact Submodule.mem_sup_right ⟨by simp [C.F_zero], w, by simp [C.F_zero], congrArg Subtype.val hw⟩)

lemma fiberEdge_mk (q : ℕ) (z : C.cocycles q) :
    C.fiberEdge q (C.cohomologyMk q z) = C.pageMk 2 0 q ⟨z.1, by simp [C.F_zero],
      show C.d q z.1 ∈ C.F 2 (q + 1) by rw [show C.d q z.1 = 0 from z.2]; exact (C.F _ _).zero_mem⟩ := rfl

lemma subsingleton_E_of_page {r₀ s q : ℕ} (h0 : Subsingleton (C.E r₀ s q)) :
    ∀ r ≥ r₀, Subsingleton (C.E r s q) := by
  intro r hr; induction r, hr using Nat.le_induction with
  | base => exact h0
  | succ k _ ih =>
    have hsub : Subsingleton (LinearMap.ker (C.diff k s (s + q))) := ⟨fun a b => Subtype.ext (ih.elim a.1 b.1)⟩
    let S := Submodule.comap (LinearMap.ker (C.diff k s (s + q))).subtype (C.incomingRange k s (s + q))
    have : Subsingleton (LinearMap.ker (C.diff k s (s + q)) ⧸ S) :=
      ⟨fun a b => Submodule.Quotient.induction_on S a fun x => Submodule.Quotient.induction_on S b fun y =>
        (Submodule.Quotient.eq S).mpr (by rw [hsub.elim x y, sub_self]; exact S.zero_mem)⟩
    exact (C.pageSuccEquiv k s (s + q)).toEquiv.subsingleton

/-- Page-to-page isomorphism when both incoming and outgoing `d_t` vanish at `(s, n)`. -/
def pageSuccIsoOfZero (t s n : ℕ)
    (hinc : ∀ x ∈ C.incomingRange t s n, x = 0) (hd : ∀ y : C.Page t s n, C.diff t s n y = 0) :
    C.Page (t + 1) s n ≃ₗ[ZMod p] C.Page t s n :=
  (C.pageSuccEquiv t s n).trans <| LinearEquiv.ofBijective
    ((LinearMap.ker (C.diff t s n)).subtype.comp <| Submodule.liftQ _ LinearMap.id (fun ⟨x, _⟩ hx => Subtype.ext (hinc x hx)))
    ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => Submodule.Quotient.induction_on _ x (fun ⟨y, _⟩ hy => by
        have hy0 : y = 0 := hy; subst hy0; exact Submodule.zero_mem _) hx),
     fun y => ⟨Submodule.Quotient.mk ⟨y, hd y⟩, rfl⟩⟩

lemma pageSuccIsoOfZero_mk (t s n : ℕ)
    (hinc : ∀ x ∈ C.incomingRange t s n, x = 0) (hd : ∀ y : C.Page t s n, C.diff t s n y = 0)
    (z : C.Z (t + 1) s n) :
    C.pageSuccIsoOfZero t s n hinc hd (C.pageMk (t + 1) s n z) =
      C.pageMk t s n ⟨z.1, C.Z_antitone_r (Nat.le_succ t) s n z.2⟩ := rfl

private def pageRCast {r₁ r₂ : ℕ} (hr : r₁ = r₂) (s n : ℕ) :
    C.Page r₁ s n ≃ₗ[ZMod p] C.Page r₂ s n := hr ▸ LinearEquiv.refl (ZMod p) _

private lemma pageRCast_mk {r₁ r₂ : ℕ} (hr : r₁ = r₂) (s n : ℕ) (z : C.Z r₁ s n) :
    C.pageRCast hr s n (C.pageMk r₁ s n z) = C.pageMk r₂ s n ⟨z.1, hr ▸ z.2⟩ := by subst hr; rfl

private def pageIsoOfRangeAux (C : FilteredModPDGA p) {r₀ r₁ : ℕ} (s n : ℕ)
    (hinc : ∀ t, r₀ ≤ t → t < r₁ → ∀ x ∈ C.incomingRange t s n, x = 0)
    (hd : ∀ t, r₀ ≤ t → t < r₁ → ∀ y : C.Page t s n, C.diff t s n y = 0) :
    ∀ d : ℕ, r₀ + d ≤ r₁ → C.Page (r₀ + d) s n ≃ₗ[ZMod p] C.Page r₀ s n
  | 0, _ => LinearEquiv.refl (ZMod p) _
  | d + 1, hd' =>
    (C.pageSuccIsoOfZero (r₀ + d) s n (hinc (r₀ + d) (by omega) (by omega))
      (hd (r₀ + d) (by omega) (by omega))).trans (pageIsoOfRangeAux C s n hinc hd d (by omega))

private lemma pageIsoOfRangeAux_mk (C : FilteredModPDGA p) {r₀ r₁ : ℕ} (s n : ℕ)
    (hinc : ∀ t, r₀ ≤ t → t < r₁ → ∀ x ∈ C.incomingRange t s n, x = 0)
    (hd : ∀ t, r₀ ≤ t → t < r₁ → ∀ y : C.Page t s n, C.diff t s n y = 0)
    (d : ℕ) (hd' : r₀ + d ≤ r₁) (w : C.Z (r₀ + d) s n) :
    pageIsoOfRangeAux C s n hinc hd d hd' (C.pageMk (r₀ + d) s n w) =
      C.pageMk r₀ s n ⟨w.1, C.Z_antitone_r (by omega) s n w.2⟩ := by
  induction d with
  | zero => simp [pageIsoOfRangeAux]
  | succ d ih =>
    simp only [pageIsoOfRangeAux, LinearEquiv.trans_apply]
    exact ih (by omega) ⟨w.1, C.Z_antitone_r (Nat.le_succ (r₀ + d)) s n w.2⟩

/-- Multi-step page-survival isomorphism `Page r₁ s n ≃ₗ Page r₀ s n` when all intervening
differentials into and out of `(s, n)` vanish. -/
def pageIsoOfRange {r₀ r₁ : ℕ} (hle : r₀ ≤ r₁) (s n : ℕ)
    (hinc : ∀ t, r₀ ≤ t → t < r₁ → ∀ x ∈ C.incomingRange t s n, x = 0)
    (hd : ∀ t, r₀ ≤ t → t < r₁ → ∀ y : C.Page t s n, C.diff t s n y = 0) :
    C.Page r₁ s n ≃ₗ[ZMod p] C.Page r₀ s n :=
  (C.pageRCast (by omega : r₁ = r₀ + (r₁ - r₀)) s n).trans
    (pageIsoOfRangeAux C s n hinc hd (r₁ - r₀) (by omega))

lemma pageIsoOfRange_mk {r₀ r₁ : ℕ} (hle : r₀ ≤ r₁) (s n : ℕ)
    (hinc : ∀ t, r₀ ≤ t → t < r₁ → ∀ x ∈ C.incomingRange t s n, x = 0)
    (hd : ∀ t, r₀ ≤ t → t < r₁ → ∀ y : C.Page t s n, C.diff t s n y = 0) (z : C.Z r₁ s n) :
    C.pageIsoOfRange hle s n hinc hd (C.pageMk r₁ s n z) =
      C.pageMk r₀ s n ⟨z.1, C.Z_antitone_r hle s n z.2⟩ := by
  change pageIsoOfRangeAux C s n hinc hd (r₁ - r₀) (by omega)
    (C.pageRCast (by omega) s n (C.pageMk r₁ s n z)) = _
  rw [C.pageRCast_mk, pageIsoOfRangeAux_mk]

/-! ### 3. Algebraic Serre Exact Sequence -/

lemma filtCohomology_eq_of_E2_vanish {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ s, 0 < s → s < k → Subsingleton (C.E 2 s (k - s))) :
    C.filtCohomology 1 k = C.filtCohomology k k := by
  have hstep : ∀ s, 1 ≤ s → s < k → C.filtCohomology s k = C.filtCohomology (s + 1) k := fun s hs hsk => by
    have hE := C.subsingleton_E_of_page (hvan s hs hsk) (k + 2) (by omega)
    have hAG : Subsingleton (C.AssocGraded s (k - s)) := (C.convergenceEquiv (r := k + 2) (by omega) (by omega)).symm.toEquiv.subsingleton
    refine le_antisymm (fun x hx => ?_) (C.filtCohomology_antitone s k)
    have hAG' : Subsingleton (C.filtCohomology s k ⧸ Submodule.comap (C.filtCohomology s k).subtype (C.filtCohomology (s + 1) k)) :=
      (show s + (k - s) = k by omega) ▸ hAG
    exact Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp (hAG'.elim (Submodule.Quotient.mk ⟨x, hx⟩) 0))
  suffices ∀ d, 1 + d ≤ k → C.filtCohomology 1 k = C.filtCohomology (1 + d) k by
    simpa [Nat.add_sub_cancel' hk] using this (k - 1) (by omega)
  intro d; induction d with
  | zero => intro _; rfl
  | succ d ih => intro hd; exact (ih (by omega)).trans (hstep (1 + d) (by omega) (by omega))

/-- Canonical identification `E_{k+1}^{0, k} ≃ₗ E_2^{0, k}` under interior `E_2` vanishing in degree `k + 1`. -/
def fiberPageEquiv {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ s q, 0 < s → 0 < q → s + q = k + 1 → Subsingleton (C.E 2 s q)) :
    C.Page (k + 1) 0 k ≃ₗ[ZMod p] C.Page 2 0 k :=
  C.pageIsoOfRange (by omega : 2 ≤ k + 1) 0 k
    (fun t ht _ x hx => by unfold incomingRange at hx; rw [dif_neg (by omega), Submodule.mem_bot] at hx; exact hx)
    (fun t ht htk y => by
      have hE := C.subsingleton_E_of_page (hvan t (k + 1 - t) (by omega) (by omega) (by omega)) t ht
      exact (C.pageCast t (Nat.zero_add t) (by omega : k + 1 = t + (k + 1 - t))).injective
        (hE.elim _ (C.pageCast t (Nat.zero_add t) (by omega : k + 1 = t + (k + 1 - t)) 0)))

lemma fiberPageEquiv_mk {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ s q, 0 < s → 0 < q → s + q = k + 1 → Subsingleton (C.E 2 s q)) (z : C.Z (k + 1) 0 k) :
    C.fiberPageEquiv hk hvan (C.pageMk (k + 1) 0 k z) = C.pageMk 2 0 k ⟨z.1, C.Z_antitone_r (by omega) 0 k z.2⟩ :=
  C.pageIsoOfRange_mk _ _ _ _ _ z

/-- Canonical identification `E_{k+1}^{k+1, 0} ≃ₗ E_2^{k+1, 0}` under interior `E_2` vanishing in degree `k`. -/
def basePageEquiv {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ s q, 0 < s → 0 < q → s + q = k → Subsingleton (C.E 2 s q)) :
    C.Page (k + 1) (k + 1) (k + 1) ≃ₗ[ZMod p] C.Page 2 (k + 1) (k + 1) :=
  C.pageIsoOfRange (by omega : 2 ≤ k + 1) (k + 1) (k + 1)
    (fun t ht htk x hx => by
      have hE := C.subsingleton_E_of_page (hvan (k + 1 - t) (t - 1) (by omega) (by omega) (by omega)) t ht
      unfold incomingRange at hx; rw [dif_pos (by omega)] at hx; rcases hx with ⟨w, rfl⟩
      have hw0 : w = 0 := (C.pageCast t rfl (by omega : k = (k + 1 - t) + (t - 1))).injective
        (hE.elim _ (C.pageCast t rfl (by omega : k = (k + 1 - t) + (t - 1)) 0))
      rw [hw0, map_zero])
    (fun t _ _ y => Submodule.Quotient.induction_on _ y fun z => by
      change C.diff t (k + 1) (k + 1) (C.pageMk t (k + 1) (k + 1) z) = 0
      rw [diff_mk, pageMk_eq_zero_iff]
      change C.d (k + 1) z.1 ∈ C.denom t (k + 1 + t) (k + 1 + 1)
      rw [C.eq_zero_of_mem_F_of_lt (by omega) z.2.2]; exact (C.denom _ _ _).zero_mem)

lemma basePageEquiv_mk {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ s q, 0 < s → 0 < q → s + q = k → Subsingleton (C.E 2 s q)) (z : C.Z (k + 1) (k + 1) (k + 1)) :
    C.basePageEquiv hk hvan (C.pageMk (k + 1) (k + 1) (k + 1) z) =
      C.pageMk 2 (k + 1) (k + 1) ⟨z.1, C.Z_antitone_r (by omega) (k + 1) (k + 1) z.2⟩ :=
  C.pageIsoOfRange_mk _ _ _ _ _ z

/-- Algebraic transgression differential `d_{k+1} : E_2^{0, k} →ₗ E_2^{k+1, 0}`. -/
def dgaTransgression {k : ℕ} (hk : 1 ≤ k)
    (hvanK : ∀ s q, 0 < s → 0 < q → s + q = k → Subsingleton (C.E 2 s q))
    (hvanK1 : ∀ s q, 0 < s → 0 < q → s + q = k + 1 → Subsingleton (C.E 2 s q)) :
    C.Page 2 0 k →ₗ[ZMod p] C.Page 2 (k + 1) (k + 1) :=
  (C.basePageEquiv hk hvanK).toLinearMap.comp <|
    ((C.pageCast (k + 1) (Nat.zero_add (k + 1)) rfl).toLinearMap.comp (C.diff (k + 1) 0 k)).comp
      (C.fiberPageEquiv hk hvanK1).symm.toLinearMap

/-- Algebraic Serre exactness at `H^k(C)`: `im(baseEdge k) = ker(fiberEdge k)`. -/
theorem dga_exact_at_total {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ s, 0 < s → s < k → Subsingleton (C.E 2 s (k - s))) :
    LinearMap.range (C.baseEdge k) = LinearMap.ker (C.fiberEdge k) := by
  have h1 : LinearMap.range (C.baseEdge k) = C.filtCohomology k k := by
    ext x; refine Submodule.Quotient.induction_on _ x fun z => ?_; constructor
    · rintro ⟨y, hy⟩; refine Submodule.Quotient.induction_on _ y (fun w hw => ?_) hy
      change C.baseEdge k (C.pageMk 2 k k w) = _ at hw
      rw [← hw, baseEdge_mk]; exact ⟨⟨w.1, C.eq_zero_of_mem_F_of_lt (by omega) w.2.2⟩, w.2.1, rfl⟩
    · rintro ⟨w, hwF, hwq⟩
      exact ⟨C.pageMk 2 k k ⟨w.1, hwF, by change C.d k w.1 ∈ C.F (k + 2) (k + 1); rw [show C.d k w.1 = 0 from w.2]; exact (C.F _ _).zero_mem⟩,
        by rw [baseEdge_mk]; exact hwq⟩
  have h2 : LinearMap.ker (C.fiberEdge k) = C.filtCohomology 1 k := by
    ext x; refine Submodule.Quotient.induction_on _ x fun z => ?_
    change C.fiberEdge k (C.cohomologyMk k z) = 0 ↔ C.cohomologyMk k z ∈ C.filtCohomology 1 k
    rw [fiberEdge_mk, pageMk_eq_zero_iff]; constructor
    · intro hden; rcases Submodule.mem_sup.mp hden with ⟨u, hu, b, hb, hzu⟩
      cases k with
      | zero => omega
      | succ k' =>
        rcases hb with ⟨_, w, _, rfl⟩
        have hdu : C.d (k' + 1) u = 0 := by
          have hz : C.d (k' + 1) z.1 = 0 := z.2; have hzu' : u + C.d k' w = z.1 := hzu
          rw [← hzu', map_add, C.d_d, add_zero] at hz; exact hz
        refine ⟨⟨u, hdu⟩, hu.1, (Submodule.Quotient.eq _).mpr ⟨-w, Subtype.ext ?_⟩⟩
        change C.d k' (-w) = u - z.1; rw [map_neg, ← hzu, sub_add_cancel_left]
    · rintro ⟨w, hwF, hwq⟩
      cases k with
      | zero => omega
      | succ k' =>
        rcases (Submodule.Quotient.eq _).mp hwq with ⟨u, hu⟩
        have hdu : C.d k' u = w.1 - z.1 := congrArg Subtype.val hu
        rw [show z.1 = w.1 + C.d k' (-u) by rw [map_neg, hdu, neg_sub, add_sub_cancel]]
        exact Submodule.add_mem_sup ⟨hwF, show C.d (k' + 1) w.1 ∈ C.F (0 + 1 + 1) (k' + 1 + 1) by
          rw [show C.d (k' + 1) w.1 = 0 from w.2]; exact (C.F _ _).zero_mem⟩ ⟨by simp [C.F_zero], -u, by simp [C.F_zero], rfl⟩
  rw [h1, h2, C.filtCohomology_eq_of_E2_vanish hk hvan]

/-- Algebraic Serre exactness at `E_2^{0, k}`: `im(fiberEdge k) = ker(dgaTransgression)`. -/
theorem dga_exact_at_fiber {k : ℕ} (hk : 1 ≤ k)
    (hvanK : ∀ s q, 0 < s → 0 < q → s + q = k → Subsingleton (C.E 2 s q))
    (hvanK1 : ∀ s q, 0 < s → 0 < q → s + q = k + 1 → Subsingleton (C.E 2 s q)) :
    LinearMap.range (C.fiberEdge k) = LinearMap.ker (C.dgaTransgression hk hvanK hvanK1) := by
  let eF := C.fiberPageEquiv hk hvanK1
  ext x; obtain ⟨y, rfl⟩ := eF.surjective x; refine Submodule.Quotient.induction_on _ y fun z => ?_
  have heq : C.dgaTransgression hk hvanK hvanK1 (eF (C.pageMk (k + 1) 0 k z)) = 0 ↔
      C.diff (k + 1) 0 k (C.pageMk (k + 1) 0 k z) = 0 := by simp [dgaTransgression, eF]
  change (∃ u, C.fiberEdge k u = eF (C.pageMk (k + 1) 0 k z)) ↔ C.dgaTransgression hk hvanK hvanK1 (eF (C.pageMk (k + 1) 0 k z)) = 0
  rw [heq]; constructor
  · rintro ⟨u, hu⟩; refine Submodule.Quotient.induction_on _ u (fun w hw => ?_) hu
    change C.fiberEdge k (C.cohomologyMk k w) = _ at hw; rw [fiberEdge_mk] at hw
    have hwz : C.pageMk (k + 1) 0 k ⟨w.1, by simp [C.F_zero], show C.d k w.1 ∈ C.F (0 + (k + 1)) (k + 1) by
        rw [show C.d k w.1 = 0 from w.2]; exact (C.F _ _).zero_mem⟩ =
      C.pageMk (k + 1) 0 k z := eF.injective ((C.fiberPageEquiv_mk hk hvanK1 _).trans hw)
    rw [← hwz, diff_mk, pageMk_eq_zero_iff]
    change C.d k w.1 ∈ C.denom (k + 1) (0 + (k + 1)) (k + 1); rw [show C.d k w.1 = 0 from w.2]; exact (C.denom _ _ _).zero_mem
  · intro hdz
    obtain ⟨w, hw⟩ := (C.pageSuccEquiv (k + 1) 0 k).surjective (Submodule.Quotient.mk ⟨C.pageMk (k + 1) 0 k z, hdz⟩)
    refine Submodule.Quotient.induction_on _ w (fun u hu => ?_) hw
    refine ⟨C.cohomologyMk k ⟨u.1, C.eq_zero_of_mem_F_of_lt (by omega) u.2.2⟩, ?_⟩
    rw [fiberEdge_mk, ← C.fiberPageEquiv_mk hk hvanK1 ⟨u.1, C.Z_antitone_r (Nat.le_succ _) 0 k u.2⟩]
    congr 1
    have hdiff := (Submodule.Quotient.eq _).mp ((C.pageSuccEquiv_mk (k + 1) 0 k u).symm.trans hu)
    change C.pageMk (k + 1) 0 k ⟨u.1, _⟩ - C.pageMk (k + 1) 0 k z ∈ C.incomingRange (k + 1) 0 k at hdiff
    unfold incomingRange at hdiff; rw [dif_neg (by omega), Submodule.mem_bot] at hdiff
    exact sub_eq_zero.mp hdiff

/-- Algebraic Serre exactness at `E_2^{k+1, 0}`: `ker(baseEdge (k + 1)) = im(dgaTransgression)`. -/
theorem dga_exact_at_base {k : ℕ} (hk : 1 ≤ k)
    (hvanK : ∀ s q, 0 < s → 0 < q → s + q = k → Subsingleton (C.E 2 s q))
    (hvanK1 : ∀ s q, 0 < s → 0 < q → s + q = k + 1 → Subsingleton (C.E 2 s q)) :
    LinearMap.ker (C.baseEdge (k + 1)) = LinearMap.range (C.dgaTransgression hk hvanK hvanK1) := by
  let eF := C.fiberPageEquiv hk hvanK1; let eB := C.basePageEquiv hk hvanK
  ext x; obtain ⟨y, rfl⟩ := eB.surjective x; refine Submodule.Quotient.induction_on _ y fun z => ?_
  change C.baseEdge (k + 1) (eB (C.pageMk (k + 1) (k + 1) (k + 1) z)) = 0 ↔ _
  rw [C.basePageEquiv_mk hk hvanK z, baseEdge_mk]; constructor
  · intro hz; rcases (Submodule.Quotient.mk_eq_zero _).mp hz with ⟨w, hw⟩
    have hdw : C.d k w = z.1 := congrArg Subtype.val hw
    let wZ : C.Z (k + 1) 0 k := ⟨w, by simp [C.F_zero], show C.d k w ∈ C.F (0 + (k + 1)) (k + 1) by rw [hdw, Nat.zero_add]; exact z.2.1⟩
    refine ⟨eF (C.pageMk (k + 1) 0 k wZ), ?_⟩
    change eB (C.pageCast (k + 1) (Nat.zero_add (k + 1)) rfl (C.diff (k + 1) 0 k (eF.symm (eF (C.pageMk (k + 1) 0 k wZ))))) =
      eB (C.pageMk (k + 1) (k + 1) (k + 1) z)
    rw [LinearEquiv.symm_apply_apply, diff_mk, pageCast_mk]; congr 2; exact Subtype.ext hdw
  · rintro ⟨u, hu⟩; obtain ⟨v, rfl⟩ := eF.surjective u; refine Submodule.Quotient.induction_on _ v (fun w hw => ?_) hu
    change eB (C.pageCast (k + 1) (Nat.zero_add (k + 1)) rfl (C.diff (k + 1) 0 k (eF.symm (eF (C.pageMk (k + 1) 0 k w))))) =
      eB (C.pageMk (k + 1) (k + 1) (k + 1) z) at hw
    rw [LinearEquiv.symm_apply_apply, diff_mk, pageCast_mk] at hw
    have hden := (C.pageMk_eq_zero_iff (⟨C.d k w.1, by simpa [Nat.zero_add] using C.d_mem_Z w.2⟩ - z)).mp
      (by rw [map_sub, sub_eq_zero]; exact eB.injective hw)
    rcases Submodule.mem_sup.mp hden with ⟨a, ha, b, hb, hsum⟩
    rw [C.eq_zero_of_mem_F_of_lt (by omega) ha.1, zero_add] at hsum; rcases hb with ⟨_, v, _, rfl⟩
    change C.d k v = C.d k w.1 - z.1 at hsum
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨w.1 - v, Subtype.ext ?_⟩
    change C.d k (w.1 - v) = z.1; rw [map_sub, hsum, sub_sub_cancel]

/-! ### 4. Acyclic-Total Base Vanishing and Single-Differential Surjectivity -/

/-- If `H^n(C) = 0` (`n ≥ 2`) and every incoming page `E_t^{n - t, t - 1}` (`2 ≤ t ≤ n`)
vanishes, then `E_2^{n, 0} = 0`. -/
theorem base_subsingleton_of_acyclic {n : ℕ} (hn : 2 ≤ n) (hH : Subsingleton (C.Cohomology n))
    (hinc : ∀ t, 2 ≤ t → t ≤ n → Subsingleton (C.E t (n - t) (t - 1))) :
    Subsingleton (C.E 2 n 0) := by
  have hAG : Subsingleton (C.AssocGraded n 0) := ⟨fun a b => by
    refine Submodule.Quotient.induction_on _ a fun x => Submodule.Quotient.induction_on _ b fun y => ?_
    congr 1; exact Subtype.ext (hH.elim x.1 y.1)⟩
  have hEn1 : Subsingleton (C.E (n + 1) n 0) :=
    (C.convergenceEquiv (r := n + 1) (s := n) (q := 0) (by omega) (by omega)).toEquiv.subsingleton_congr.mpr hAG
  have heq : C.Page (n + 1) n n ≃ₗ[ZMod p] C.Page 2 n n :=
    C.pageIsoOfRange (by omega : 2 ≤ n + 1) n n
      (fun t ht htn x hx => by
        unfold incomingRange at hx; rw [dif_pos (by omega)] at hx; rcases hx with ⟨w, rfl⟩
        have hw0 : w = 0 := (C.pageCast t rfl (by omega : n - 1 = (n - t) + (t - 1))).injective
          ((hinc t ht (by omega)).elim _ (C.pageCast t rfl (by omega) 0))
        rw [hw0, map_zero])
      (fun t _ _ y => Submodule.Quotient.induction_on _ y fun z => by
        change C.diff t n n (C.pageMk t n n z) = 0; rw [diff_mk, pageMk_eq_zero_iff]
        change C.d n z.1 ∈ C.denom t (n + t) (n + 1)
        rw [C.eq_zero_of_mem_F_of_lt (by omega) z.2.2]; exact (C.denom _ _ _).zero_mem)
  exact heq.toEquiv.subsingleton_congr.mp hEn1

/-- If `H^n(C) = 0` (`n ≥ 2`), `2 ≤ r₀ ≤ n`, and every incoming page `E_t^{n-t, t-1}` with
`2 ≤ t ≤ n, t ≠ r₀` vanishes, then `d_{r₀} : E_{r₀}^{n - r₀, r₀ - 1} →ₗ E_{r₀}^{n, 0}` is
surjective (and `E_{r₀}^{n, 0} ≃ₗ E_2^{n, 0}`). -/
theorem diff_to_base_surjective_of_acyclic {n r₀ : ℕ} (hr₀ : 2 ≤ r₀) (hrn : r₀ ≤ n)
    (hH : Subsingleton (C.Cohomology n))
    (hinc : ∀ t, 2 ≤ t → t ≤ n → t ≠ r₀ → Subsingleton (C.E t (n - t) (t - 1))) :
    Function.Surjective ((C.pageCast r₀ (Nat.sub_add_cancel hrn) (Nat.sub_add_cancel (by omega : 1 ≤ n))).toLinearMap.comp
      (C.diff r₀ (n - r₀) (n - 1))) := by
  have hAG : Subsingleton (C.AssocGraded n 0) := ⟨fun a b => by
    refine Submodule.Quotient.induction_on _ a fun x => Submodule.Quotient.induction_on _ b fun y => ?_
    congr 1; exact Subtype.ext (hH.elim x.1 y.1)⟩
  have hEn1 : Subsingleton (C.E (n + 1) n 0) :=
    (C.convergenceEquiv (r := n + 1) (s := n) (q := 0) (by omega) (by omega)).toEquiv.subsingleton_congr.mpr hAG
  have heq : C.Page (n + 1) n n ≃ₗ[ZMod p] C.Page (r₀ + 1) n n :=
    C.pageIsoOfRange (by omega : r₀ + 1 ≤ n + 1) n n
      (fun t ht htn x hx => by
        unfold incomingRange at hx; rw [dif_pos (by omega)] at hx; rcases hx with ⟨w, rfl⟩
        have hw0 : w = 0 := (C.pageCast t rfl (by omega : n - 1 = (n - t) + (t - 1))).injective
          ((hinc t (by omega) (by omega) (by omega)).elim _ (C.pageCast t rfl (by omega) 0))
        rw [hw0, map_zero])
      (fun t _ _ y => Submodule.Quotient.induction_on _ y fun z => by
        change C.diff t n n (C.pageMk t n n z) = 0; rw [diff_mk, pageMk_eq_zero_iff]
        change C.d n z.1 ∈ C.denom t (n + t) (n + 1)
        rw [C.eq_zero_of_mem_F_of_lt (by omega) z.2.2]; exact (C.denom _ _ _).zero_mem)
  have hEr1 : Subsingleton (C.Page (r₀ + 1) n n) := heq.toEquiv.subsingleton_congr.mp hEn1
  intro y
  have hyker : y ∈ LinearMap.ker (C.diff r₀ n n) := by
    refine Submodule.Quotient.induction_on _ y fun z => ?_
    rw [LinearMap.mem_ker]
    change C.diff r₀ n n (C.pageMk r₀ n n z) = 0
    rw [diff_mk, pageMk_eq_zero_iff]
    change C.d n z.1 ∈ C.denom r₀ (n + r₀) (n + 1)
    rw [C.eq_zero_of_mem_F_of_lt (by omega) z.2.2]; exact (C.denom _ _ _).zero_mem
  have hq : (Submodule.comap (LinearMap.ker (C.diff r₀ n n)).subtype (C.incomingRange r₀ n n)).mkQ ⟨y, hyker⟩ = 0 :=
    ((C.pageSuccEquiv r₀ n n).toEquiv.subsingleton_congr.mp hEr1).elim _ 0
  have hin : y ∈ C.incomingRange r₀ n n := Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp hq)
  unfold incomingRange at hin; rw [dif_pos (by omega)] at hin; exact hin

/-- Non-vacuous sanity check: `dga_exact_at_total` at `k = 1` holds unconditionally for any
`FilteredModPDGA p`. -/
theorem modPFilteredDGASerre_sanity :
    LinearMap.range (C.baseEdge 1) = LinearMap.ker (C.fiberEdge 1) :=
  C.dga_exact_at_total le_rfl (fun _ hs hsk => by omega)

end FilteredModPDGA
end SymmetryPhysics.Topology.GeometricBordism.ModPFilteredDGASS
