/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SerreExactSequence

/-!
# Algebraic Mod-2 Detection and Unconditional 2-Torsion Mod-2 Whitehead Theorem

Establishes the algebraic and space-level foundations for mod-2 homotopy detection:

1. **Algebraic mod-2 detection (`subsingleton_of_two_pow_torsion_and_hom_zmod2_zero`,
   `subsingleton_of_four_torsion_and_hom_zmod2_zero`, `odd_torsion_of_fg_and_hom_zmod2_zero`,
   `addGroup_fg_of_exact`):** vanishing of `Hom(A, ℤ/2)` forces `A = 0` for any abelian group
   of bounded 2-power exponent (unconditionally, with no finite-generation assumption) and forces
   `A` to be finite of odd order when `A` is finitely generated.
2. **Connectivity and mod-2 vanishing for `kanHofibR` (`kanLoopSpaceR_connected`,
   `kanHofibR_connected`, `kanHofibR_cohomology_vanish_of_cohomologyMap_bijective`):**
   using naturality of transgression in the Serre exact sequence.
3. **Unconditional 2-torsion Mod-2 Whitehead Theorem (`mod2_whitehead_two_torsion`):**
   if `f : X ⟶ Y` between `(k - 1)`-connected (`k ≥ 2`) Kan complexes with 2-torsion homotopy
   groups induces a mod-2 cohomology isomorphism in degrees `1 ≤ d ≤ N + 1` (`N + 1 < 2k - 1`),
   then `f_* : π_m(X) → π_m(Y)` is bijective for every `m ≤ N` (with no finite-generation
   assumption).
-/

noncomputable section

open CategoryTheory Opposite Simplicial HomotopicalAlgebra
open SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism
open KanHomotopy SimplicialHurewicz SimplicialEM SimplicialEMLoop KanLoop KanLoopPi
open Mod2CapProduct KanSpectrumHofib TransgressionSS SerreE2Edge SerreExact

namespace SymmetryPhysics.Topology.GeometricBordism.Mod2Whitehead

/-! ### 1. Pure Algebraic Mod-2 Detection Lemmas -/

section Algebra

/-- Unconditional 2-power-torsion vanishing: any abelian group `A` of bounded exponent `2 ^ e`
with `Hom(A, ℤ/2) = 0` is trivial (no finite-generation assumption required). -/
theorem subsingleton_of_two_pow_torsion_and_hom_zmod2_zero {A : Type*} [AddCommGroup A]
    (htors : ∃ e : ℕ, ∀ x : A, (2 ^ e) • x = 0) (hhom : Subsingleton (A →+ ZMod 2)) :
    Subsingleton A := by
  let dbl : A →+ A := AddMonoidHom.mk' (fun x => 2 • x) (fun _ _ => nsmul_add _ _ _)
  let Q := A ⧸ dbl.range
  have h2Q : ∀ q : Q, 2 • q = 0 := fun q => QuotientAddGroup.induction_on q fun x =>
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩
  have h2z : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hv0 : ZMod.val (0 : ZMod 2) = 0 := rfl
  have hv1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  have hv2 : ZMod.val (2 : ZMod 2) = 0 := rfl
  let _ : Module (ZMod 2) Q :=
    { smul := fun c q => c.val • q
      one_smul := fun q => one_nsmul q
      mul_smul := fun c d q => by
        change (c * d).val • q = c.val • (d.val • q)
        rcases h2z c with rfl | rfl <;> rcases h2z d with rfl | rfl <;> simp [hv0, hv1]
      smul_zero := fun c => nsmul_zero c.val
      smul_add := fun c q₁ q₂ => nsmul_add q₁ q₂ c.val
      add_smul := fun c d q => by
        change (c + d).val • q = c.val • q + d.val • q
        rcases h2z c with rfl | rfl <;> rcases h2z d with rfl | rfl <;> simp [hv0, hv1, hv2, ← two_nsmul, h2Q]
      zero_smul := fun q => zero_nsmul q }
  have hQ0 : ∀ q : Q, q = 0 := fun q => by
    by_contra hq
    let b := Module.Basis.ofVectorSpace (ZMod 2) Q
    have hrepr : b.repr q ≠ 0 := fun h => hq (b.repr.injective (h.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ : ∃ i, b.repr q i ≠ 0 := by
      by_contra h; push Not at h; exact hrepr (Finsupp.ext h)
    let φ : A →+ ZMod 2 := (b.coord i).toAddMonoidHom.comp (QuotientAddGroup.mk' dbl.range)
    have hφ0 : φ = 0 := hhom.elim φ 0
    refine QuotientAddGroup.induction_on q (fun x hx => ?_) hi
    have h0 : φ x = 0 := congrArg (fun f : A →+ ZMod 2 => f x) hφ0
    exact hx h0
  have hdiv : ∀ x : A, ∃ y : A, 2 • y = x := fun x =>
    (QuotientAddGroup.eq_zero_iff x).mp (hQ0 (QuotientAddGroup.mk' dbl.range x))
  have hdiv_pow : ∀ (k : ℕ) (x : A), ∃ y : A, (2 ^ k) • y = x := by
    intro k; induction k with
    | zero => intro x; exact ⟨x, by simp⟩
    | succ k ih =>
      intro x; obtain ⟨y, rfl⟩ := ih x; obtain ⟨z, rfl⟩ := hdiv y
      exact ⟨z, by rw [pow_succ, mul_comm, mul_nsmul]⟩
  obtain ⟨e, he⟩ := htors
  refine ⟨fun x y => ?_⟩
  obtain ⟨u, hu⟩ := hdiv_pow e (x - y)
  have hxy : x - y = 0 := hu.symm.trans (he u)
  exact sub_eq_zero.mp hxy

/-- Corollary for 4-torsion abelian groups: `4 • x = 0` and `Hom(A, ℤ/2) = 0` imply `A = 0`. -/
theorem subsingleton_of_four_torsion_and_hom_zmod2_zero {A : Type*} [AddCommGroup A]
    (h4 : ∀ x : A, 4 • x = 0) (hhom : Subsingleton (A →+ ZMod 2)) : Subsingleton A :=
  subsingleton_of_two_pow_torsion_and_hom_zmod2_zero ⟨2, h4⟩ hhom

/-- Any finitely generated abelian group `A` with `Hom(A, ℤ/2) = 0` is finite of odd order. -/
theorem odd_torsion_of_fg_and_hom_zmod2_zero {A : Type*} [AddCommGroup A] [AddGroup.FG A]
    (hhom : Subsingleton (A →+ ZMod 2)) :
    Finite A ∧ Odd (Nat.card A) ∧ ∃ r : ℕ, Odd r ∧ ∀ x : A, r • x = 0 := by
  obtain ⟨n, ι, _, p, hp, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  have hn0 : n = 0 := by
    by_contra hn
    let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let φ : A →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp
      ((Finsupp.applyAddHom i0).comp
        ((AddMonoidHom.fst (Fin n →₀ ℤ) (DirectSum ι fun i => ZMod (p i ^ e i))).comp eqv.toAddMonoidHom))
    have h0 : φ (eqv.symm (Finsupp.single i0 1, 0)) = 0 :=
      congrArg (fun f : A →+ ZMod 2 => f _) (hhom.elim φ 0)
    simp [φ] at h0
  have hodd_i : ∀ i : ι, Odd (p i ^ e i) := fun i => by
    by_cases he0 : e i = 0
    · rw [he0, pow_zero]; exact odd_one
    · have hpne2 : p i ≠ 2 := fun hp2 => by
        have hdvd : 2 ∣ p i ^ e i := by rw [hp2]; exact dvd_pow_self 2 he0
        let cast2 : ZMod (p i ^ e i) →+ ZMod 2 := (ZMod.castHom hdvd (ZMod 2)).toAddMonoidHom
        let proj : (DirectSum ι fun j => ZMod (p j ^ e j)) →+ ZMod (p i ^ e i) :=
          DirectSum.component ℕ ι (fun j => ZMod (p j ^ e j)) i
        let φ : A →+ ZMod 2 := cast2.comp
          (proj.comp ((AddMonoidHom.snd (Fin n →₀ ℤ) (DirectSum ι fun j => ZMod (p j ^ e j))).comp eqv.toAddMonoidHom))
        have h0 : φ (eqv.symm (0, DirectSum.of (fun j => ZMod (p j ^ e j)) i 1)) = 0 :=
          congrArg (fun f : A →+ ZMod 2 => f _) (hhom.elim φ 0)
        simp only [φ, proj, cast2, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          AddEquiv.apply_symm_apply] at h0
        change ZMod.castHom hdvd (ZMod 2) ((DirectSum.of (fun j => ZMod (p j ^ e j)) i 1) i) = 0 at h0
        rw [DirectSum.of_eq_same (β := fun j => ZMod (p j ^ e j)) i (1 : ZMod (p i ^ e i)), map_one] at h0
        exact one_ne_zero h0
      exact ((hp i).odd_of_ne_two hpne2).pow
  have : ∀ i : ι, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let dEquiv : (DirectSum ι fun i => ZMod (p i ^ e i)) ≃ (∀ i : ι, ZMod (p i ^ e i)) :=
    { toFun := fun x i => x i
      invFun := fun f => ∑ i : ι, DirectSum.of (fun j => ZMod (p j ^ e j)) i (f i)
      left_inv := fun x => by
        ext j; dsimp only; rw [DirectSum.sum_apply, Finset.sum_eq_single j]
        · exact DirectSum.of_eq_same (β := fun k => ZMod (p k ^ e k)) j (x j)
        · intro i _ hij; exact DirectSum.of_eq_of_ne (β := fun k => ZMod (p k ^ e k)) i j (x i) hij.symm
        · intro hj; exact absurd (Finset.mem_univ j) hj
      right_inv := fun f => funext fun j => by
        dsimp only; rw [DirectSum.sum_apply, Finset.sum_eq_single j]
        · exact DirectSum.of_eq_same (β := fun k => ZMod (p k ^ e k)) j (f j)
        · intro i _ hij; exact DirectSum.of_eq_of_ne (β := fun k => ZMod (p k ^ e k)) i j (f i) hij.symm
        · intro hj; exact absurd (Finset.mem_univ j) hj }
  have hfin_free : Finite (Fin n →₀ ℤ) := by
    subst hn0
    have : Subsingleton (Fin 0 →₀ ℤ) := ⟨fun a b => Finsupp.ext fun i => Fin.elim0 i⟩
    infer_instance
  have hfin_tor : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) := Finite.of_equiv _ dEquiv.symm
  have hfinA : Finite A := Finite.of_equiv _ eqv.symm.toEquiv
  have hcard_free : Nat.card (Fin n →₀ ℤ) = 1 := by
    subst hn0
    have : Unique (Fin 0 →₀ ℤ) := ⟨⟨0⟩, fun a => Finsupp.ext fun i => Fin.elim0 i⟩
    exact Nat.card_unique
  have hcard_tor : Nat.card (DirectSum ι fun i => ZMod (p i ^ e i)) = ∏ i : ι, p i ^ e i := by
    rw [Nat.card_congr dEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ => Nat.card_eq_fintype_card.trans (ZMod.card _)
  have hcardA : Nat.card A = ∏ i : ι, p i ^ e i := by
    rw [Nat.card_congr eqv.toEquiv, Nat.card_prod, hcard_free, one_mul, hcard_tor]
  have hodd_prod : Odd (∏ i : ι, p i ^ e i) := by
    rw [Nat.odd_iff, Finset.prod_nat_mod]
    have h1 : ∏ i : ι, p i ^ e i % 2 = 1 := Finset.prod_eq_one fun i _ => Nat.odd_iff.mp (hodd_i i)
    simp [h1]
  refine ⟨hfinA, hcardA ▸ hodd_prod, ∏ i : ι, p i ^ e i, hodd_prod, fun x => eqv.injective ?_⟩
  rw [map_nsmul, map_zero]; apply Prod.ext
  · subst hn0; exact Finsupp.ext fun i => Fin.elim0 i
  · ext i; change ((∏ j : ι, p j ^ e j) • (eqv x).2) i = 0
    have hsm : ((∏ j : ι, p j ^ e j) • (eqv x).2) i = (∏ j : ι, p j ^ e j) • ((eqv x).2 i) :=
      map_nsmul (DirectSum.component ℕ ι (fun j => ZMod (p j ^ e j)) i) _ _
    rw [hsm]
    have hdvd : p i ^ e i ∣ ∏ j : ι, p j ^ e j := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rcases hdvd with ⟨k, hk⟩
    rw [hk, mul_comm, mul_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Exactness preserves finite generation of abelian groups (`A → B → C` exact at `B`). -/
theorem addGroup_fg_of_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddGroup.FG A] [AddGroup.FG C] (f : A →+ B) (g : B →+ C)
    (hex : ∀ b : B, g b = 0 ↔ ∃ a : A, f a = b) : AddGroup.FG B := by
  have hfinA : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have hfinC : Module.Finite ℤ C := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have hnoethC : IsNoetherian ℤ C := isNoetherian_of_isNoetherianRing_of_finite ℤ C
  have hfgR : (LinearMap.range g.toIntLinearMap).FG := hnoethC.noetherian _
  obtain ⟨S, hS⟩ := hfgR
  have hS_lift : ∀ c : S, ∃ b : B, g b = c.1 := fun c =>
    (hS ▸ Submodule.subset_span c.2 : c.1 ∈ LinearMap.range g.toIntLinearMap)
  let liftB : S → B := fun c => (hS_lift c).choose
  obtain ⟨T, hT⟩ := hfinA.fg_top
  refine Module.Finite.iff_addGroup_fg.mp ⟨⟨T.image f ∪ Finset.univ.image liftB, eq_top_iff.mpr fun b _ => ?_⟩⟩
  have hsub : ∀ c ∈ Submodule.span ℤ (S : Set C),
      ∃ b₁ ∈ Submodule.span ℤ ((Finset.univ.image liftB : Finset B) : Set B), g b₁ = c := fun c hc => by
    induction hc using Submodule.span_induction with
    | mem x hx =>
      exact ⟨liftB ⟨x, hx⟩, Submodule.subset_span (by simp), (hS_lift ⟨x, hx⟩).choose_spec⟩
    | zero => exact ⟨0, Submodule.zero_mem _, map_zero g⟩
    | add x y _ _ hx hy =>
      obtain ⟨b₁, hb₁, h1⟩ := hx; obtain ⟨b₂, hb₂, h2⟩ := hy
      exact ⟨b₁ + b₂, Submodule.add_mem _ hb₁ hb₂, by rw [map_add, h1, h2]⟩
    | smul r x _ hx =>
      obtain ⟨b₁, hb₁, h1⟩ := hx
      exact ⟨r • b₁, Submodule.smul_mem _ r hb₁, by rw [map_zsmul, h1]⟩
  obtain ⟨b₁, hb₁, hgb₁⟩ := hsub (g b) (hS ▸ LinearMap.mem_range_self g.toIntLinearMap b)
  obtain ⟨a, ha⟩ := (hex (b - b₁)).mp (by rw [map_sub, hgb₁, sub_self])
  have ha_mem : a ∈ Submodule.span ℤ (T : Set A) := hT ▸ Submodule.mem_top
  have hfa_mem : f a ∈ Submodule.span ℤ ((T.image f : Finset B) : Set B) := by
    have := Submodule.apply_mem_span_image_of_mem_span f.toIntLinearMap ha_mem
    simpa [Finset.coe_image] using this
  have h1 : f a ∈ Submodule.span ℤ ((T.image f ∪ Finset.univ.image liftB : Finset B) : Set B) :=
    Submodule.span_mono (by simp) hfa_mem
  have h2 : b₁ ∈ Submodule.span ℤ ((T.image f ∪ Finset.univ.image liftB : Finset B) : Set B) :=
    Submodule.span_mono (by simp) hb₁
  have hsum : f a + b₁ = b := by rw [ha, sub_add_cancel]
  exact hsum ▸ Submodule.add_mem _ h1 h2

end Algebra

/-! ### 2. `kanHofibR` Connectivity, Serre Vanishing, and 2-Torsion Mod-2 Whitehead -/

section TwoTorsionWhitehead

/-- Linear equivalence on mod-2 cohomology induced by an isomorphism of simplicial sets. -/
def cohomologyEquivOfIso {X Y : SSet.{0}} (e : X ≅ Y) (k : ℕ) :
    Mod2CapProduct.Cohomology Y k ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology X k :=
  LinearEquiv.ofLinearMap (Mod2CapProduct.cohomologyMap e.hom k) (Mod2CapProduct.cohomologyMap e.inv k)
    (LinearMap.ext fun u => Submodule.Quotient.induction_on _ u fun c => by
      change cohomologyMk _ k _ = cohomologyMk _ k c; congr 1; apply Subtype.ext; funext σ
      exact congrArg c.1 (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋k⦌)) σ))
    (LinearMap.ext fun u => Submodule.Quotient.induction_on _ u fun c => by
      change cohomologyMk _ k _ = cohomologyMk _ k c; congr 1; apply Subtype.ext; funext σ
      exact congrArg c.1 (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋k⦌)) σ))

/-- Transport `Subsingleton (kanPi _ _ n)` along a pointed isomorphism of Kan complexes. -/
lemma kanPi_subsingleton_of_iso {X Y : SSet.{0}} [KanComplex X] [KanComplex Y]
    (e : X ≅ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hxy : e.hom.app (op ⦋0⦌) x₀ = y₀)
    {n : ℕ} (hY : Subsingleton (kanPi Y y₀ n)) : Subsingleton (kanPi X x₀ n) := ⟨fun a b => by
  have hyx : e.inv.app (op ⦋0⦌) y₀ = x₀ := by
    rw [← hxy]; exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x₀
  have h1 := congrArg (kanPiMap e.inv hyx n) (hY.elim (kanPiMap e.hom hxy n a) (kanPiMap e.hom hxy n b))
  rw [← kanPiMap_comp e.hom hxy e.inv hyx n, ← kanPiMap_comp e.hom hxy e.inv hyx n] at h1
  have h2 : kanPiMap (𝟙 X) rfl n a = kanPiMap (𝟙 X) rfl n b := by simpa [e.hom_inv_id] using h1
  rwa [kanPiMap_id, kanPiMap_id] at h2⟩

/-- If `π_1(Y, y₀) = 0`, then the right loop space `Ω_R(Y, y₀)` is connected (`π_0 = 0`). -/
theorem kanLoopSpaceR_connected {Y : SSet.{0}} [KanComplex Y] (y₀ : Y _⦋0⦌)
    (hY1 : Subsingleton (kanPi Y y₀ 1)) :
    Subsingleton (kanPi (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) 0) := by
  have hconst : ∀ a : kanPi (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) 0,
      a = kanPiMk RelativeMorphism.const := fun a => Quot.inductionOn a fun s => by
    let t : Y.PtSimplex 1 y₀ := kanLoopRPtSimplexEquiv Y y₀ 0 s
    obtain ⟨R⟩ := kanPiMk_eq_iff.mp (hY1.elim (kanPiMk t) (kanPiMk RelativeMorphism.const))
    have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ R.map = SSet.const y₀ := R.δ_map_of_lt 0 (by decide)
    have hδ2 : stdSimplex.δ (Fin.last 2) ≫ R.map = SSet.const y₀ := R.δ_succ_map
    have hvlast : vertexLast (SSet.yonedaEquiv R.map) = y₀ := by
      let z0 : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom ⟨fun _ => Fin.last 1, fun _ _ _ => le_rfl⟩
      have hfac : fromLast ⦋1⦌ = z0 ≫ SimplexCategory.δ (0 : Fin 3) := by ext i; fin_cases i; rfl
      have h0 := congrArg SSet.yonedaEquiv hδ0
      rw [stdSimplex.yonedaEquiv_δ_comp, KanLoop.yonedaEquiv_const] at h0
      rw [vertexLast, hfac, op_comp, Y.map_comp]
      change Y.map z0.op (Y.δ 0 (SSet.yonedaEquiv R.map)) = y₀; rw [h0, constSimplex_map, constSimplex_zero]
    have hflast : faceLast (SSet.yonedaEquiv R.map) = KanLoop.constSimplex Y y₀ ⦋1⦌ := by
      have h2 := congrArg SSet.yonedaEquiv hδ2
      rwa [stdSimplex.yonedaEquiv_δ_comp, KanLoop.yonedaEquiv_const] at h2
    let R' : Δ[1] ⟶ kanLoopSpaceR Y y₀ :=
      SSet.yonedaEquiv.symm ⟨⟨SSet.yonedaEquiv R.map, hvlast⟩, (kanFiber_mem_iff (kanPathProjR Y y₀) y₀ _).mpr hflast⟩
    have hR' : (SSet.yonedaEquiv R').1.1 = SSet.yonedaEquiv R.map :=
      congrArg (fun z : (kanLoopSpaceR Y y₀) _⦋1⦌ => z.1.1) (Equiv.apply_symm_apply _ _)
    have hR'0 : stdSimplex.δ (0 : Fin 2) ≫ R' = SSet.const (kanLoopRBase Y y₀) := by
      apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply Subtype.ext
      rw [stdSimplex.yonedaEquiv_δ_comp, KanLoop.yonedaEquiv_const]
      change Y.map (shiftMapR (SimplexCategory.δ (0 : Fin 2))).op (SSet.yonedaEquiv R').1.1 =
        Y.map (shiftMapR (toZero ⦋0⦌)).op (KanLoop.constSimplex Y y₀ ⦋1⦌)
      rw [hR', shiftMapR_δ, constSimplex_map]
      have h0 := congrArg SSet.yonedaEquiv hδ0
      rwa [stdSimplex.yonedaEquiv_δ_comp, KanLoop.yonedaEquiv_const] at h0
    have hR'1 : stdSimplex.δ (1 : Fin 2) ≫ R' = s.map := by
      apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply Subtype.ext
      rw [stdSimplex.yonedaEquiv_δ_comp]
      change Y.map (shiftMapR (SimplexCategory.δ (1 : Fin 2))).op (SSet.yonedaEquiv R').1.1 = _
      rw [hR', shiftMapR_δ]
      have h1 := congrArg SSet.yonedaEquiv R.δ_castSucc_map
      rw [stdSimplex.yonedaEquiv_δ_comp] at h1
      exact h1.trans (Equiv.apply_symm_apply SSet.yonedaEquiv (SSet.yonedaEquiv s.map).1.1)
    exact (kanPiMk_eq_of_relStruct_last
      ({ map := R', δ_castSucc_map := hR'0, δ_succ_map := hR'1,
         δ_map_of_lt := fun j hj => absurd hj (Nat.not_lt_zero _),
         δ_map_of_gt := fun j hj => by exfalso; have := j.2; have : 1 < j.1 := hj; omega } :
        PtSimplex.RelStruct RelativeMorphism.const s (Fin.last 0))).symm
  exact ⟨fun a b => (hconst a).trans (hconst b).symm⟩

/-- If `X` and `Ω_R(Y, y₀)` are connected, then `kanHofibR f y₀` is connected (`π_0 = 0`). -/
theorem kanHofibR_connected {X Y : SSet.{0}} [KanComplex X] [KanComplex Y]
    (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hfx : f.app (op ⦋0⦌) x₀ = y₀)
    (hX0 : Subsingleton (kanPi X x₀ 0))
    (hL0 : Subsingleton (kanPi (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) 0)) :
    Subsingleton (kanPi (kanHofibR f y₀) (kanHofibRBase f hfx) 0) := by
  let iso := kanLoopRIsoHofibRFiber f hfx
  have hF0 : Subsingleton (kanPi (kanFiber (kanHofibRProj f y₀) x₀)
      (kanFiberBase (kanHofibRProj f y₀) (kanHofibRBase f hfx)) 0) :=
    kanPi_subsingleton_of_iso iso.symm rfl hL0
  have hconst : ∀ a : kanPi (kanHofibR f y₀) (kanHofibRBase f hfx) 0,
      a = kanPiMk RelativeMorphism.const := fun a => by
    obtain ⟨u, hu⟩ := (kanPi_exact_at_total (kanHofibRProj f y₀) (kanHofibRBase f hfx) 0 a).mp (hX0.elim _ _)
    rw [← hu, hF0.elim u (kanPiMk RelativeMorphism.const)]; rfl
  exact ⟨fun a b => (hconst a).trans (hconst b).symm⟩

/-- **Mod-2 cohomology vanishing of `kanHofibR f y₀` in the Serre range:** if `X, Y` are
`(k - 1)`-connected (`k ≥ 2`) and `f^* : H^d(Y; 𝔽₂) →ₗ H^d(X; 𝔽₂)` is surjective for `2 ≤ d ≤ N`
and injective for `2 ≤ d ≤ N + 1` (with `N + 1 < 2 * k - 1`), then `H^d(kanHofibR f y₀; 𝔽₂) = 0`
for all `1 ≤ d ≤ N`. -/
theorem kanHofibR_cohomology_vanish_of_cohomologyMap_bijective {X Y : SSet.{0}} [KanComplex X] [KanComplex Y]
    (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hfx : f.app (op ⦋0⦌) x₀ = y₀)
    {k N : ℕ} (hk : 2 ≤ k) (hX : ∀ j < k, Subsingleton (kanPi X x₀ j))
    (hY : ∀ j < k, Subsingleton (kanPi Y y₀ j)) (hN : N + 1 < 2 * k - 1)
    (hsurj : ∀ d, 2 ≤ d → d ≤ N → Function.Surjective (Mod2CapProduct.cohomologyMap f d))
    (hinj : ∀ d, 2 ≤ d → d ≤ N + 1 → Function.Injective (Mod2CapProduct.cohomologyMap f d)) :
    ∀ d, 1 ≤ d → d ≤ N → Subsingleton (Mod2CapProduct.Cohomology (kanHofibR f y₀) d) := by
  have hLpi : ∀ j < k - 1, Subsingleton (kanPi (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) j) := fun j hj => by
    cases j with
    | zero => exact kanLoopSpaceR_connected y₀ (hY 1 (by omega))
    | succ j' => exact (kanLoopRPiMulEquiv Y y₀ j').toEquiv.subsingleton_congr.mpr (hY (j' + 2) (by omega))
  have hL0 : Subsingleton (kanPi (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) 0) := hLpi 0 (by omega)
  have hLcoh : ∀ q, 0 < q → q < k - 1 → Subsingleton (Mod2CapProduct.Cohomology (kanLoopSpaceR Y y₀) q) :=
    fun q hq0 hqk => (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
      (hurewicz_cohomology_vanish (ZMod 2) (kanLoopRBase Y y₀) hq0 hqk hLpi)
  let pP := kanPathProjR Y y₀; let pH := kanHofibRProj f y₀
  let iso := kanLoopRIsoHofibRFiber f hfx
  let f₀H : (kanFiber pH x₀ : SSet.{0}) _⦋0⦌ := iso.hom.app (op ⦋0⦌) (kanLoopRBase Y y₀)
  have hFH0 : Subsingleton (kanPi (kanFiber pH x₀) f₀H 0) :=
    kanPi_subsingleton_of_iso iso.symm
      (ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op ⦋0⦌)) _) hL0
  have hFH : ∀ q, 0 < q → q < k - 1 → Subsingleton (Mod2CapProduct.Cohomology (kanFiber pH x₀ : SSet.{0}) q) :=
    fun q hq0 hqk => (cohomologyEquivOfIso iso q).toEquiv.subsingleton_congr.mpr (hLcoh q hq0 hqk)
  have hPcoh : ∀ q, 0 < q → Subsingleton (Mod2CapProduct.Cohomology (kanPathSpaceR Y y₀) q) := fun q hq =>
    (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
      (hurewicz_cohomology_vanish (ZMod 2) (kanPathRBase Y y₀) hq (Nat.lt_succ_self q)
        (fun j _ => kanPathSpaceR_pi_subsingleton Y y₀ j))
  have hτ_nat : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N),
      let τP := serreTransgression pP y₀ hk hY (kanLoopRBase Y y₀) hL0 hLcoh hd1 (by omega)
      let τH := serreTransgression pH x₀ hk hX f₀H hFH0 hFH hd1 (by omega)
      Function.Bijective τP ∧
      ∀ u, τH (Mod2CapProduct.cohomologyMap iso.inv d u) = Mod2CapProduct.cohomologyMap f (d + 1) (τP u) := by
    intro d hd1 hdN
    let τP := serreTransgression pP y₀ hk hY (kanLoopRBase Y y₀) hL0 hLcoh hd1 (by omega)
    let τH := serreTransgression pH x₀ hk hX f₀H hFH0 hFH hd1 (by omega)
    have hτP_bij : Function.Bijective τP := by
      refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun u hu => ?_), fun y => ?_⟩
      · rw [← serre_exact_at_fiber pP y₀ hk hY (kanLoopRBase Y y₀) hL0 hLcoh hd1 (by omega)] at hu
        rcases hu with ⟨w, rfl⟩; rw [(hPcoh d hd1).elim w 0, map_zero]; exact Submodule.zero_mem _
      · have hy : y ∈ LinearMap.ker (Mod2CapProduct.cohomologyMap pP (d + 1)) := by
          rw [LinearMap.mem_ker]; exact (hPcoh (d + 1) (by omega)).elim _ 0
        rw [serre_exact_at_base pP y₀ hk hY (kanLoopRBase Y y₀) hL0 hLcoh hd1 (by omega)] at hy; exact hy
    refine ⟨hτP_bij, fun u => ?_⟩
    have htrP := serreTransgression_isTransgression pP y₀ hk hY (kanLoopRBase Y y₀) hL0 hLcoh hd1 (by omega) u
    have htrH := isTransgression_natural (p₁ := pH) (p₂ := pP) (b₁ := x₀) (b₂ := y₀)
      (ssetPullbackSnd f pP) f (by ext q z; exact z.2.symm) hfx iso.inv rfl htrP
    exact (serreTransgression_unique pH x₀ hk hX f₀H hFH0 hFH hd1 (by omega) htrH).symm
  intro d hd1 hdN
  let τH := serreTransgression pH x₀ hk hX f₀H hFH0 hFH hd1 (by omega)
  have hτH_inj : Function.Injective τH := by
    obtain ⟨hτP_bij, hnat⟩ := hτ_nat d hd1 hdN
    intro a b hab
    let eI := cohomologyEquivOfIso iso d
    have ha : Mod2CapProduct.cohomologyMap iso.inv d (eI a) = a := eI.symm_apply_apply a
    have hb : Mod2CapProduct.cohomologyMap iso.inv d (eI b) = b := eI.symm_apply_apply b
    have h1 := hnat (eI a); have h2 := hnat (eI b)
    rw [ha] at h1; rw [hb] at h2
    exact eI.injective (hτP_bij.1 (hinj (d + 1) (by omega) (by omega) (h1.symm.trans (hab.trans h2))))
  have hpH_surj : Function.Surjective (Mod2CapProduct.cohomologyMap pH d) := fun w => by
    have hw : w ∈ LinearMap.ker (Mod2CapProduct.cohomologyMap (fiberSubcomplex pH x₀).ι d) := by
      rw [LinearMap.mem_ker]; apply hτH_inj; rw [map_zero]
      have hmem : Mod2CapProduct.cohomologyMap (fiberSubcomplex pH x₀).ι d w ∈
          LinearMap.range (Mod2CapProduct.cohomologyMap (fiberSubcomplex pH x₀).ι d) := ⟨w, rfl⟩
      rw [serre_exact_at_fiber pH x₀ hk hX f₀H hFH0 hFH hd1 (by omega)] at hmem; exact hmem
    rw [← serre_exact_at_total pH x₀ hk hX f₀H hFH0 hFH hd1 (by omega)] at hw; exact hw
  have hpH_zero : ∀ y, Mod2CapProduct.cohomologyMap pH d y = 0 := fun y => by
    cases d with
    | zero => omega
    | succ d' =>
      cases d' with
      | zero =>
        have hX1 : Subsingleton (Mod2CapProduct.Cohomology X 1) :=
          (simpCohomologyZMod2Equiv X 1).toEquiv.subsingleton_congr.mp
            (hurewicz_cohomology_vanish (ZMod 2) x₀ (by omega) (by omega) hX)
        rw [hX1.elim y 0, map_zero]
      | succ d'' =>
        obtain ⟨hτP_bij, hnat⟩ := hτ_nat (d'' + 1) (by omega) (by omega)
        obtain ⟨z, hz⟩ := hsurj (d'' + 2) (by omega) hdN y
        obtain ⟨u, hu⟩ := hτP_bij.2 z
        have hy : y ∈ LinearMap.range (serreTransgression pH x₀ hk hX f₀H hFH0 hFH (k := d'' + 1) (by omega) (by omega)) :=
          ⟨Mod2CapProduct.cohomologyMap iso.inv (d'' + 1) u, by rw [hnat u, hu, hz]⟩
        rw [← serre_exact_at_base pH x₀ hk hX f₀H hFH0 hFH (k := d'' + 1) (by omega) (by omega)] at hy
        exact hy
  refine ⟨fun a b => ?_⟩
  obtain ⟨y₁, rfl⟩ := hpH_surj a; obtain ⟨y₂, rfl⟩ := hpH_surj b
  rw [hpH_zero y₁, hpH_zero y₂]

/-- **Unconditional 2-torsion Mod-2 Whitehead Theorem (no finite-generation hypothesis):**
if `f : X ⟶ Y` between `(k - 1)`-connected (`k ≥ 2`) Kan complexes has 2-torsion homotopy groups
`x * x = 1` on `π_{m+2}(X)` (`m + 2 ≤ N`) and `π_{m+2}(Y)` (`m + 2 ≤ N + 1`) and induces an
isomorphism on mod-2 cohomology in degrees `1 ≤ d ≤ N + 1` (with `N + 1 < 2 * k - 1`), then
`f_* : π_m(X, x₀) → π_m(Y, y₀)` is **bijective** for every `m ≤ N`. -/
theorem mod2_whitehead_two_torsion {X Y : SSet.{0}} [KanComplex X] [KanComplex Y]
    (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hfx : f.app (op ⦋0⦌) x₀ = y₀)
    {k N : ℕ} (hk : 2 ≤ k) (hX : ∀ j < k, Subsingleton (kanPi X x₀ j))
    (hY : ∀ j < k, Subsingleton (kanPi Y y₀ j)) (hN : N + 1 < 2 * k - 1)
    (h2X : ∀ m, m + 2 ≤ N → ∀ x : kanPi X x₀ (m + 2), x * x = 1)
    (h2Y : ∀ m, m + 2 ≤ N + 1 → ∀ y : kanPi Y y₀ (m + 2), y * y = 1)
    (hcoh : ∀ d, 1 ≤ d → d ≤ N + 1 → Function.Bijective (Mod2CapProduct.cohomologyMap f d)) :
    ∀ m ≤ N, Function.Bijective (kanPiMap f hfx m) := by
  let F := kanHofibR f y₀; let f₀ := kanHofibRBase f hfx
  have hFcoh : ∀ d, 1 ≤ d → d ≤ N → Subsingleton (Mod2CapProduct.Cohomology F d) :=
    kanHofibR_cohomology_vanish_of_cohomologyMap_bijective f hfx hk hX hY hN
      (fun d _ hdN => (hcoh d (by omega) (by omega)).2)
      (fun d _ hdN => (hcoh d (by omega) hdN).1)
  have hF0 : Subsingleton (kanPi F f₀ 0) :=
    kanHofibR_connected f hfx (hX 0 (by omega)) (kanLoopSpaceR_connected y₀ (hY 1 (by omega)))
  have hFpi : ∀ m ≤ N, Subsingleton (kanPi F f₀ m) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hmN
      cases m with
      | zero => exact hF0
      | succ m' =>
        have hconn : ∀ j < m' + 1, Subsingleton (kanPi F f₀ j) := fun j hj => ih j hj (by omega)
        have hhom0 : Subsingleton (Additive (kanPi F f₀ (m' + 1)) →+ ZMod 2) :=
          (hurewicz_mod2_equiv f₀ m' hconn).toEquiv.subsingleton_congr.mp (hFcoh (m' + 1) (by omega) hmN)
        cases m' with
        | zero =>
          have hδ_surj : Function.Surjective (kanHofibRDelta f hfx 0) := fun a =>
            (kanHofibR_exact_at_hofib f hfx 0 a).mp ((hX 1 (by omega)).elim _ 1)
          have hcomm : ∀ a b : kanPi F f₀ 1, a * b = b * a := fun a b => by
            obtain ⟨u, rfl⟩ := hδ_surj a; obtain ⟨v, rfl⟩ := hδ_surj b
            rw [← map_mul, mul_comm u v, map_mul]
          let _ : CommGroup (kanPi F f₀ 1) := commGroupOfMulComm hcomm
          have h4 : ∀ x : Additive (kanPi F f₀ 1), 4 • x = 0 := fun x => by
            obtain ⟨u, hu⟩ := hδ_surj (Additive.toMul x)
            have h2 : Additive.toMul x * Additive.toMul x = 1 := by
              rw [← hu, ← map_mul, h2Y 0 (by omega) u, map_one]
            have h4m : Additive.toMul x ^ 4 = 1 := by
              rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two, h2, mul_one]
            exact congrArg Additive.ofMul h4m
          have hsub := subsingleton_of_four_torsion_and_hom_zmod2_zero h4 hhom0
          exact ⟨fun a b => congrArg Additive.toMul (hsub.elim (Additive.ofMul a) (Additive.ofMul b))⟩
        | succ m'' =>
          have h4 : ∀ x : Additive (kanPi F f₀ (m'' + 2)), 4 • x = 0 := fun x => by
            let a : kanPi F f₀ (m'' + 2) := Additive.toMul x
            have hp2 : kanPiMonoidHom (kanHofibRProj f y₀) (x₀ := f₀) (y₀ := x₀) rfl (m'' + 1) (a * a) = 1 := by
              rw [map_mul]; exact h2X m'' hmN _
            obtain ⟨y, hy⟩ := (kanHofibR_exact_at_hofib f hfx (m'' + 1) (a * a)).mp hp2
            have ha4 : a ^ 4 = 1 := by
              rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two, ← hy, ← map_mul,
                h2Y (m'' + 1) (by omega) y, map_one]
            exact congrArg Additive.ofMul ha4
          have hsub := subsingleton_of_four_torsion_and_hom_zmod2_zero h4 hhom0
          exact ⟨fun a b => congrArg Additive.toMul (hsub.elim (Additive.ofMul a) (Additive.ofMul b))⟩
  intro m hmN
  cases m with
  | zero => exact ⟨fun a b _ => (hX 0 (by omega)).elim a b, fun y => ⟨kanPiMk RelativeMorphism.const, (hY 0 (by omega)).elim _ y⟩⟩
  | succ m' =>
    cases m' with
    | zero => exact ⟨fun a b _ => (hX 1 (by omega)).elim a b, fun y => ⟨kanPiMk RelativeMorphism.const, (hY 1 (by omega)).elim _ y⟩⟩
    | succ m'' =>
      refine ⟨(injective_iff_map_eq_one (kanPiMonoidHom f hfx (m'' + 1))).mpr fun x hx => ?_, fun y => ?_⟩
      · obtain ⟨w, rfl⟩ := (kanHofibR_exact_at_source f hfx (m'' + 1) x).mp hx
        rw [(hFpi (m'' + 2) hmN).elim w 1, map_one]
      · exact (kanHofibR_exact_at_target f hfx m'' y).mp ((hFpi (m'' + 1) (by omega)).elim _ 1)

/-- Concrete non-vacuous sanity check: `mod2_whitehead_two_torsion` applied to
`𝟙 K(𝔽₂, 3)` proves bijectivity on the nontrivial 2-torsion group `π_3(K(𝔽₂, 3)) ≃ 𝔽₂`. -/
theorem mod2WhiteheadTwoTorsion_sanity :
    let idK : simplicialEM (ZMod 2) 3 ⟶ simplicialEM (ZMod 2) 3 := 𝟙 _
    Function.Bijective (kanPiMap idK (x₀ := simplicialEMBase (ZMod 2) 3) (y₀ := simplicialEMBase (ZMod 2) 3) rfl 3) ∧
      Nontrivial (kanPi (simplicialEM (ZMod 2) 3) (simplicialEMBase (ZMod 2) 3) 3) := by
  let idK : simplicialEM (ZMod 2) 3 ⟶ simplicialEM (ZMod 2) 3 := 𝟙 _
  refine ⟨mod2_whitehead_two_torsion idK (x₀ := simplicialEMBase (ZMod 2) 3) (y₀ := simplicialEMBase (ZMod 2) 3)
      rfl (k := 3) (N := 3) (by omega)
      (fun _ hj => kanPi_simplicialEM_ne (ZMod 2) (by omega))
      (fun _ hj => kanPi_simplicialEM_ne (ZMod 2) (by omega)) (by omega)
      (fun m hm x => ?_) (fun m hm y => ?_)
      (fun d _ _ => by
        have hid : (⇑(Mod2CapProduct.cohomologyMap idK d)) = id :=
          funext fun u => Submodule.Quotient.induction_on _ u fun _ => rfl
        rw [hid]; exact Function.bijective_id) 3 le_rfl, ?_⟩
  · by_cases hm3 : m + 2 = 3
    · obtain rfl : m = 1 := by omega
      let e := kanPi_simplicialEM_self_succ (ZMod 2) 2
      have h2 : e (Additive.ofMul (x * x)) = 0 := by rw [ofMul_mul, map_add]; exact CharTwo.add_self_eq_zero _
      exact congrArg Additive.toMul (e.injective (h2.trans (map_zero e).symm))
    · exact (kanPi_simplicialEM_ne (ZMod 2) hm3).elim _ 1
  · by_cases hm3 : m + 2 = 3
    · obtain rfl : m = 1 := by omega
      let e := kanPi_simplicialEM_self_succ (ZMod 2) 2
      have h2 : e (Additive.ofMul (y * y)) = 0 := by rw [ofMul_mul, map_add]; exact CharTwo.add_self_eq_zero _
      exact congrArg Additive.toMul (e.injective (h2.trans (map_zero e).symm))
    · exact (kanPi_simplicialEM_ne (ZMod 2) hm3).elim _ 1
  · let e := kanPi_simplicialEM_self_succ (ZMod 2) 2
    exact ⟨Additive.toMul (e.symm 0), Additive.toMul (e.symm 1), fun h =>
      zero_ne_one (e.symm.injective (congrArg Additive.ofMul h))⟩

end TwoTorsionWhitehead

end SymmetryPhysics.Topology.GeometricBordism.Mod2Whitehead
