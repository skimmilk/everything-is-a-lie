/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Parity

/-!
# Rooted Multigraph Spanning Trees and Permutation-Flip Parity

Provides the graph-theoretic core used to derive primal and dual spanning trees of any finite
connected combinatorial planar map:

1. **Multigraph Walks (`IsMGWalk`, `MGConnected`):** polymorphic oriented walks supporting
   self-loops and parallel edges.
2. **Inductive Growing Spanning Tree (`PartialTree`, `buildSpanningTree`):** grows a rooted
   spanning tree one vertex and one edge at a time on any finite connected multigraph, recording:
   - exact vertex/edge discovery order `steps : List (V × E)`;
   - unique tree paths `treePath` with `tree_edge_compat`;
   - triangularity of endpoint indices (`index_le_of_endpoint`) and distinct endpoints
     (`edge_src_ne_tgt`);
   - acyclicity in the parity form `no_even_subset`: no nonempty subset `C ⊆ T` has even
     dart-degree at every vertex.
3. **Permutation-Flip Parity (`even_flips_of_perm`):** for any bijection `π : Equiv.Perm X` on a
   finite type `X` and any `P : X → Bool`, `|{x | P x ≠ P (π x)}|` is even.
-/

namespace SymmetryPhysics.YangMills2D.PlanarMapTriangulation

section GenericMultigraphTree

/-- Starting vertex of an oriented multigraph edge step `(e, dir)`. -/
def mgWalkSrc {V E : Type*} (src tgt : E → V) (s : E × Bool) : V :=
  if s.2 then src s.1 else tgt s.1

/-- Ending vertex of an oriented multigraph edge step `(e, dir)`. -/
def mgWalkTgt {V E : Type*} (src tgt : E → V) (s : E × Bool) : V :=
  if s.2 then tgt s.1 else src s.1

/-- Oriented multigraph walk predicate from `u` to `v`. -/
def IsMGWalk {V E : Type*} (src tgt : E → V) : V → V → List (E × Bool) → Prop
  | u, v, [] => u = v
  | u, v, s :: w => mgWalkSrc src tgt s = u ∧ IsMGWalk src tgt (mgWalkTgt src tgt s) v w

lemma isMGWalk_append {V E : Type*} {src tgt : E → V} {u v w₀ : V}
    {p₁ p₂ : List (E × Bool)} (h₁ : IsMGWalk src tgt u v p₁) (h₂ : IsMGWalk src tgt v w₀ p₂) :
    IsMGWalk src tgt u w₀ (p₁ ++ p₂) := by
  induction p₁ generalizing u with
  | nil => exact h₁ ▸ h₂
  | cons s p ih => exact ⟨h₁.1, ih h₁.2⟩

/-- Connectivity of a multigraph `(V, E, src, tgt)`. -/
def MGConnected {V E : Type*} (src tgt : E → V) : Prop :=
  ∀ u v : V, ∃ w : List (E × Bool), IsMGWalk src tgt u v w

/-- If a walk starts in `S` and ends outside `S`, some edge along the walk crosses from `S` to
outside `S`. -/
lemma exists_crossing_edge_of_walk {V E : Type*} [DecidableEq V] {src tgt : E → V}
    (S : Finset V) {u v : V} {w : List (E × Bool)}
    (hw : IsMGWalk src tgt u v w) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ e : E, (src e ∈ S ∧ tgt e ∉ S) ∨ (tgt e ∈ S ∧ src e ∉ S) := by
  induction w generalizing u with
  | nil => exact absurd (hw ▸ hu) hv
  | cons s w ih =>
    by_cases ht : mgWalkTgt src tgt s ∈ S
    · exact ih hw.2 ht
    · refine ⟨s.1, ?_⟩
      rcases s with ⟨e, b⟩
      cases b
      · have hs : tgt e = u := hw.1
        have ht' : src e ∉ S := ht
        exact Or.inr ⟨hs ▸ hu, ht'⟩
      · have hs : src e = u := hw.1
        have ht' : tgt e ∉ S := ht
        exact Or.inl ⟨hs ▸ hu, ht'⟩

/-- Intermediate (and final) rooted tree built by adding one new vertex and one crossing edge at a
time, maintaining exact discovery order, tree paths, compatibility, and acyclicity (no nonempty
even-degree edge subset). -/
structure PartialTree {V E : Type*} [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (root : V) where
  discovered : Finset V
  steps : List (V × E)
  root_mem : root ∈ discovered
  discovered_card : discovered.card = steps.length + 1
  steps_nodup_fst : (steps.map Prod.fst).Nodup
  steps_nodup_snd : (steps.map Prod.snd).Nodup
  steps_fst_ne_root : ∀ p ∈ steps, p.1 ≠ root
  mem_discovered_iff : ∀ v : V, v ∈ discovered ↔ v = root ∨ v ∈ steps.map Prod.fst
  edge_endpoints_in : ∀ p ∈ steps, src p.2 ∈ discovered ∧ tgt p.2 ∈ discovered
  step_endpoints_prefix : ∀ (k : ℕ) (hk : k < steps.length),
    let p := steps[k]
    (src p.2 = p.1 ∧ (tgt p.2 = root ∨ ∃ m : ℕ, ∃ hm : m < k, (steps[m]'(lt_trans hm hk)).1 = tgt p.2)) ∨
    (tgt p.2 = p.1 ∧ (src p.2 = root ∨ ∃ m : ℕ, ∃ hm : m < k, (steps[m]'(lt_trans hm hk)).1 = src p.2))
  treePath : V → List (E × Bool)
  treePath_root : treePath root = []
  treePath_valid : ∀ v ∈ discovered, IsMGWalk src tgt root v (treePath v)
  treePath_in_tree : ∀ v ∈ discovered, ∀ s ∈ treePath v, s.1 ∈ steps.map Prod.snd
  tree_edge_compat : ∀ e ∈ steps.map Prod.snd,
    treePath (tgt e) = treePath (src e) ++ [(e, true)] ∨
    treePath (src e) = treePath (tgt e) ++ [(e, false)]
  no_even_subset : ∀ C : Finset E,
    (∀ e ∈ C, e ∈ steps.map Prod.snd) →
    (∀ v : V, Even ((C.filter fun e => src e = v).card + (C.filter fun e => tgt e = v).card)) →
    C = ∅

namespace PartialTree

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {src tgt : E → V} {root : V}

/-- Initial single-vertex tree `{root}` with no edges. -/
def singleton (src tgt : E → V) (root : V) : PartialTree src tgt root where
  discovered := {root}
  steps := []
  root_mem := Finset.mem_singleton_self root
  discovered_card := rfl
  steps_nodup_fst := List.nodup_nil
  steps_nodup_snd := List.nodup_nil
  steps_fst_ne_root := fun _ h => nomatch h
  mem_discovered_iff := fun v => by simp
  edge_endpoints_in := fun _ h => nomatch h
  step_endpoints_prefix := fun _ hk => nomatch hk
  treePath := fun _ => []
  treePath_root := rfl
  treePath_valid := fun v hv => by rw [Finset.mem_singleton.mp hv]; rfl
  treePath_in_tree := fun _ _ _ hs => nomatch hs
  tree_edge_compat := fun _ he => nomatch he
  no_even_subset := fun C hC _ => by
    ext e; simp only [Finset.notMem_empty, iff_false]
    intro he; exact nomatch hC e he

/-- Extend a partial tree by one crossing edge `eNew` connecting an old vertex in `T.discovered`
to a new vertex `vNew ∉ T.discovered`. -/
def extend (T : PartialTree src tgt root) (eNew : E) (dir : Bool)
    (hOld : (if dir then src eNew else tgt eNew) ∈ T.discovered)
    (hNew : (if dir then tgt eNew else src eNew) ∉ T.discovered) :
    PartialTree src tgt root :=
  let vOld := if dir then src eNew else tgt eNew
  let vNew := if dir then tgt eNew else src eNew
  have hOld' : vOld ∈ T.discovered := hOld
  have hNew' : vNew ∉ T.discovered := hNew
  have hvNew_ne_root : vNew ≠ root := fun h => hNew' (h.symm ▸ T.root_mem)
  have hvNew_ne_old : vNew ≠ vOld := fun h => hNew' (h.symm ▸ hOld')
  have hvNew_not_fst : vNew ∉ T.steps.map Prod.fst := fun h =>
    hNew' ((T.mem_discovered_iff vNew).mpr (Or.inr h))
  have heNew_not_snd : eNew ∉ T.steps.map Prod.snd := by
    intro h
    rcases List.mem_map.mp h with ⟨p, hp, rfl⟩
    have ⟨hs, ht⟩ := T.edge_endpoints_in p hp
    cases dir
    · exact hNew hs
    · exact hNew ht
  let steps' := T.steps ++ [(vNew, eNew)]
  let discovered' := insert vNew T.discovered
  let treePath' : V → List (E × Bool) := fun v =>
    if v = vNew then T.treePath vOld ++ [(eNew, dir)] else T.treePath v
  { discovered := discovered'
    steps := steps'
    root_mem := Finset.mem_insert_of_mem T.root_mem
    discovered_card := by
      dsimp only [discovered', steps']
      rw [Finset.card_insert_of_notMem hNew', T.discovered_card, List.length_append,
        List.length_singleton]
    steps_nodup_fst := by
      dsimp only [steps']
      rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨T.steps_nodup_fst, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
      rw [List.mem_singleton.mp hb] at heq; dsimp only at heq
      exact hvNew_not_fst (heq ▸ ha)
    steps_nodup_snd := by
      dsimp only [steps']
      rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨T.steps_nodup_snd, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
      rw [List.mem_singleton.mp hb] at heq; dsimp only at heq
      exact heNew_not_snd (heq ▸ ha)
    steps_fst_ne_root := by
      intro p hp
      simp only [steps', List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact T.steps_fst_ne_root p hp
      · exact hvNew_ne_root
    mem_discovered_iff := fun v => by
      simp only [discovered', steps', Finset.mem_insert, List.map_append, List.map_singleton,
        List.mem_append, List.mem_singleton, T.mem_discovered_iff]
      tauto
    edge_endpoints_in := by
      intro p hp
      simp only [steps', List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · have ⟨hs, ht⟩ := T.edge_endpoints_in p hp
        exact ⟨Finset.mem_insert_of_mem hs, Finset.mem_insert_of_mem ht⟩
      · cases dir
        · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hOld⟩
        · exact ⟨Finset.mem_insert_of_mem hOld, Finset.mem_insert_self _ _⟩
    step_endpoints_prefix := by
      intro k hk
      have hlen : steps'.length = T.steps.length + 1 := by simp [steps']
      by_cases hlt : k < T.steps.length
      · have hget : steps'[k] = T.steps[k] := List.getElem_append_left hlt
        simp only [hget]
        rcases T.step_endpoints_prefix k hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; refine ⟨h1, h2.imp id ?_⟩
          rintro ⟨m, hm, hmeq⟩
          exact ⟨m, hm, by rw [List.getElem_append_left (lt_trans hm hlt)]; exact hmeq⟩
        · right; refine ⟨h1, h2.imp id ?_⟩
          rintro ⟨m, hm, hmeq⟩
          exact ⟨m, hm, by rw [List.getElem_append_left (lt_trans hm hlt)]; exact hmeq⟩
      · have hkeq : k = T.steps.length := by omega
        subst hkeq
        have hget : steps'[T.steps.length] = (vNew, eNew) := by simp [steps']
        simp only [hget]
        have hold_mem : vOld = root ∨ ∃ m : ℕ, ∃ hm : m < T.steps.length,
            (steps'[m]'(lt_trans hm hk)).1 = vOld := by
          rcases (T.mem_discovered_iff vOld).mp hOld' with hroot | hmem
          · exact Or.inl hroot
          · right
            rcases List.mem_map.mp hmem with ⟨q, hq, hq1⟩
            rcases List.mem_iff_getElem.mp hq with ⟨m, hm, hmq⟩
            refine ⟨m, hm, ?_⟩
            rw [List.getElem_append_left hm, hmq, hq1]
        cases dir
        · exact Or.inl ⟨rfl, hold_mem⟩
        · exact Or.inr ⟨rfl, hold_mem⟩
    treePath := treePath'
    treePath_root := by simp [treePath', hvNew_ne_root.symm, T.treePath_root]
    treePath_valid := by
      intro v hv
      simp only [discovered', Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · simp only [treePath', ↓reduceIte]
        have hstep : IsMGWalk src tgt vOld vNew [(eNew, dir)] := by
          cases dir <;> simp [IsMGWalk, mgWalkSrc, mgWalkTgt, vOld, vNew]
        exact isMGWalk_append (T.treePath_valid vOld hOld') hstep
      · have hne : v ≠ vNew := fun h => hNew' (h ▸ hv)
        simp only [treePath', hne, ↓reduceIte]
        exact T.treePath_valid v hv
    treePath_in_tree := by
      intro v hv s hs
      simp only [discovered', Finset.mem_insert] at hv
      simp only [steps', List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
      rcases hv with rfl | hv
      · simp only [treePath', ↓reduceIte, List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | rfl
        · exact Or.inl (T.treePath_in_tree vOld hOld' s hs)
        · exact Or.inr rfl
      · have hne : v ≠ vNew := fun h => hNew' (h ▸ hv)
        simp only [treePath', hne, ↓reduceIte] at hs
        exact Or.inl (T.treePath_in_tree v hv s hs)
    tree_edge_compat := by
      intro e he
      simp only [steps', List.map_append, List.map_singleton, List.mem_append,
        List.mem_singleton] at he
      rcases he with he | rfl
      · rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
        have ⟨hs, ht⟩ := T.edge_endpoints_in p hp
        have hns : src p.2 ≠ vNew := fun h => hNew' (h ▸ hs)
        have hnt : tgt p.2 ≠ vNew := fun h => hNew' (h ▸ ht)
        simp only [treePath', hns, hnt, ↓reduceIte]
        exact T.tree_edge_compat p.2 he
      · cases dir
        · right
          have hne : tgt e ≠ src e := hvNew_ne_old.symm
          simp only [treePath', vOld, vNew, Bool.false_eq_true, ↓reduceIte, hne]
        · left
          have hne : src e ≠ tgt e := hvNew_ne_old.symm
          simp only [treePath', vOld, vNew, ↓reduceIte, hne]
    no_even_subset := by
      intro C hC heven
      have heNew_not_mem : eNew ∉ C := by
        intro hmem
        have hdeg := heven vNew
        have hsrc_eq : C.filter (fun e => src e = vNew) =
            if src eNew = vNew then {eNew} else ∅ := by
          ext e
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨heC, hse⟩
            have heeq : e = eNew := by
              have h1 := hC e heC
              simp only [steps', List.map_append, List.map_singleton, List.mem_append,
                List.mem_singleton] at h1
              rcases h1 with hold | heq
              · rcases List.mem_map.mp hold with ⟨p, hp, rfl⟩
                exact absurd (hse ▸ (T.edge_endpoints_in p hp).1) hNew'
              · exact heq
            subst heeq; simp [hse]
          · intro h
            split_ifs at h with hse
            · rw [Finset.mem_singleton.mp h]; exact ⟨hmem, hse⟩
            · exact nomatch h
        have htgt_eq : C.filter (fun e => tgt e = vNew) =
            if tgt eNew = vNew then {eNew} else ∅ := by
          ext e
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨heC, hte⟩
            have heeq : e = eNew := by
              have h1 := hC e heC
              simp only [steps', List.map_append, List.map_singleton, List.mem_append,
                List.mem_singleton] at h1
              rcases h1 with hold | heq
              · rcases List.mem_map.mp hold with ⟨p, hp, rfl⟩
                exact absurd (hte ▸ (T.edge_endpoints_in p hp).2) hNew'
              · exact heq
            subst heeq; simp [hte]
          · intro h
            split_ifs at h with hte
            · rw [Finset.mem_singleton.mp h]; exact ⟨hmem, hte⟩
            · exact nomatch h
        rw [hsrc_eq, htgt_eq] at hdeg
        cases dir
        · have hs : src eNew = vNew := rfl
          have ht : tgt eNew ≠ vNew := hvNew_ne_old.symm
          simp [hs, ht] at hdeg
        · have hs : src eNew ≠ vNew := hvNew_ne_old.symm
          have ht : tgt eNew = vNew := rfl
          simp [hs, ht] at hdeg
      refine T.no_even_subset C (fun e heC => ?_) heven
      have h1 := hC e heC
      simp only [steps', List.map_append, List.map_singleton, List.mem_append,
        List.mem_singleton] at h1
      rcases h1 with hold | rfl
      · exact hold
      · exact absurd heC heNew_not_mem }

/-- Edge set of a partial tree as a `Finset`. -/
def edgeFinset (T : PartialTree src tgt root) : Finset E :=
  (T.steps.map Prod.snd).toFinset

lemma mem_edgeFinset_iff (T : PartialTree src tgt root) (e : E) :
    e ∈ T.edgeFinset ↔ e ∈ T.steps.map Prod.snd :=
  List.mem_toFinset

lemma edgeFinset_card (T : PartialTree src tgt root) :
    T.edgeFinset.card = T.steps.length := by
  rw [edgeFinset, List.toFinset_card_of_nodup T.steps_nodup_snd, List.length_map]

lemma steps_fst_injective (T : PartialTree src tgt root) {a b : ℕ}
    (ha : a < T.steps.length) (hb : b < T.steps.length)
    (hab : (T.steps[a]).1 = (T.steps[b]).1) : a = b := by
  have hnd := T.steps_nodup_fst
  rw [List.nodup_iff_injective_getElem] at hnd
  have ha' : a < (T.steps.map Prod.fst).length := by simpa using ha
  have hb' : b < (T.steps.map Prod.fst).length := by simpa using hb
  have h1 : (T.steps.map Prod.fst)[a]'ha' = (T.steps.map Prod.fst)[b]'hb' := by
    simpa using hab
  exact Fin.mk.inj (@hnd ⟨a, ha'⟩ ⟨b, hb'⟩ h1)

lemma steps_snd_injective (T : PartialTree src tgt root) {a b : ℕ}
    (ha : a < T.steps.length) (hb : b < T.steps.length)
    (hab : (T.steps[a]).2 = (T.steps[b]).2) : a = b := by
  have hnd := T.steps_nodup_snd
  rw [List.nodup_iff_injective_getElem] at hnd
  have ha' : a < (T.steps.map Prod.snd).length := by simpa using ha
  have hb' : b < (T.steps.map Prod.snd).length := by simpa using hb
  have h1 : (T.steps.map Prod.snd)[a]'ha' = (T.steps.map Prod.snd)[b]'hb' := by
    simpa using hab
  exact Fin.mk.inj (@hnd ⟨a, ha'⟩ ⟨b, hb'⟩ h1)

/-- If `T.steps[k].1` is an endpoint of `T.steps[m].2`, then `k ≤ m` (the fundamental
triangularity property of the growing-tree discovery order). -/
lemma index_le_of_endpoint (T : PartialTree src tgt root) {k m : ℕ}
    (hk : k < T.steps.length) (hm : m < T.steps.length)
    (hend : src (T.steps[m]).2 = (T.steps[k]).1 ∨ tgt (T.steps[m]).2 = (T.steps[k]).1) :
    k ≤ m := by
  have hroot_ne : (T.steps[k]).1 ≠ root := T.steps_fst_ne_root _ (List.getElem_mem hk)
  rcases T.step_endpoints_prefix m hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hend with hs | ht
    · have hkm := T.steps_fst_injective hm hk (h1.symm.trans hs); omega
    · rcases h2 with htr | ⟨j, hj, hjeq⟩
      · exact absurd (ht.symm.trans htr) hroot_ne
      · have hjk := T.steps_fst_injective (lt_trans hj hm) hk (hjeq.trans ht); omega
  · rcases hend with hs | ht
    · rcases h2 with hsr | ⟨j, hj, hjeq⟩
      · exact absurd (hs.symm.trans hsr) hroot_ne
      · have hjk := T.steps_fst_injective (lt_trans hj hm) hk (hjeq.trans hs); omega
    · have hkm := T.steps_fst_injective hm hk (h1.symm.trans ht); omega

/-- Every edge in `T` has two distinct endpoints (`src e ≠ tgt e`). -/
lemma edge_src_ne_tgt (T : PartialTree src tgt root) {k : ℕ} (hk : k < T.steps.length) :
    src (T.steps[k]).2 ≠ tgt (T.steps[k]).2 := by
  intro heq
  have hroot_ne : (T.steps[k]).1 ≠ root := T.steps_fst_ne_root _ (List.getElem_mem hk)
  rcases T.step_endpoints_prefix k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases h2 with htr | ⟨j, hj, hjeq⟩
    · exact hroot_ne (h1.symm.trans (heq.trans htr))
    · have := T.steps_fst_injective (lt_trans hj hk) hk (hjeq.trans (heq.symm.trans h1)); omega
  · rcases h2 with hsr | ⟨j, hj, hjeq⟩
    · exact hroot_ne (h1.symm.trans (heq.symm.trans hsr))
    · have := T.steps_fst_injective (lt_trans hj hk) hk (hjeq.trans (heq.trans h1)); omega

end PartialTree

/-- Grow any `PartialTree` to a full spanning tree (`discovered = Finset.univ`) on a finite
connected multigraph. -/
noncomputable def growToSpanningTree {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {src tgt : E → V} (hconn : MGConnected src tgt) (root : V)
    (T : PartialTree src tgt root) :
    { T' : PartialTree src tgt root // T'.discovered = Finset.univ } :=
  if h : T.discovered = Finset.univ then
    ⟨T, h⟩
  else
    have hex_v : ∃ v : V, v ∉ T.discovered := by
      by_contra hall
      push Not at hall
      exact h (Finset.eq_univ_iff_forall.mpr hall)
    let v := Classical.choose hex_v
    have hv : v ∉ T.discovered := Classical.choose_spec hex_v
    let w := Classical.choose (hconn root v)
    have hw : IsMGWalk src tgt root v w := Classical.choose_spec (hconn root v)
    have hex_e := exists_crossing_edge_of_walk T.discovered hw T.root_mem hv
    let eNew := Classical.choose hex_e
    have heNew := Classical.choose_spec hex_e
    let dir : Bool := decide (src eNew ∈ T.discovered)
    have hOld : (if dir then src eNew else tgt eNew) ∈ T.discovered := by
      rcases heNew with ⟨hs, _⟩ | ⟨ht, hs⟩
      · have hd : dir = true := decide_eq_true hs
        simp only [hd, ↓reduceIte]; exact hs
      · have hd : dir = false := decide_eq_false hs
        simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact ht
    have hNew : (if dir then tgt eNew else src eNew) ∉ T.discovered := by
      rcases heNew with ⟨hs, ht⟩ | ⟨ht, hs⟩
      · have hd : dir = true := decide_eq_true hs
        simp only [hd, ↓reduceIte]; exact ht
      · have hd : dir = false := decide_eq_false hs
        simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact hs
    let T1 := T.extend eNew dir hOld hNew
    have hdec : Fintype.card V - T1.discovered.card < Fintype.card V - T.discovered.card := by
      have hcard1 : T1.discovered.card = T.discovered.card + 1 := by
        dsimp only [T1, PartialTree.extend]
        exact Finset.card_insert_of_notMem hNew
      have hlt : T.discovered.card < Fintype.card V :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h)
      omega
    growToSpanningTree hconn root T1
termination_by Fintype.card V - T.discovered.card

/-- Construct a full rooted spanning tree on any finite connected multigraph `(V, E, src, tgt)`. -/
noncomputable def buildSpanningTree {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {src tgt : E → V} (hconn : MGConnected src tgt) (root : V) :
    { T : PartialTree src tgt root // T.discovered = Finset.univ } :=
  growToSpanningTree hconn root (PartialTree.singleton src tgt root)

end GenericMultigraphTree

/-! ### Permutation-Flip Parity Lemma -/

/-- For any permutation `π` of a finite type `X` and any boolean predicate `P : X → Bool`, the
number of elements `x` where `P x ≠ P (π x)` is always even. -/
theorem even_flips_of_perm {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (P : X → Bool) :
    Even (Finset.univ.filter fun x : X => P x ≠ P (π x)).card := by
  let S_tt := Finset.univ.filter fun x : X => P x = true ∧ P (π x) = true
  let S_tf := Finset.univ.filter fun x : X => P x = true ∧ P (π x) = false
  let S_ft := Finset.univ.filter fun x : X => P x = false ∧ P (π x) = true
  have h1 : (Finset.univ.filter fun x : X => P x = true).card = S_tt.card + S_tf.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp [S_tt, S_tf]; cases P (π x) <;> simp
    · rw [Finset.disjoint_filter]; intro x _ h1 h2; exact absurd (h1.2.symm.trans h2.2) (by decide)
  have h2 : (Finset.univ.filter fun x : X => P (π x) = true).card = S_tt.card + S_ft.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp [S_tt, S_ft]; cases P x <;> simp
    · rw [Finset.disjoint_filter]; intro x _ h1 h2; exact absurd (h1.1.symm.trans h2.1) (by decide)
  have hbij : (Finset.univ.filter fun x : X => P (π x) = true).card =
      (Finset.univ.filter fun x : X => P x = true).card := by
    refine Finset.card_bij (fun x _ => π x) ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
    · intro x _ y _ hxy; exact π.injective hxy
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨π.symm y, by simp [hy], π.apply_symm_apply y⟩
  have htf_eq_ft : S_tf.card = S_ft.card := by omega
  have hflips : (Finset.univ.filter fun x : X => P x ≠ P (π x)).card = S_tf.card + S_ft.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
        S_tf, S_ft]
      cases P x <;> cases P (π x) <;> decide
    · rw [Finset.disjoint_filter]; intro x _ h1 h2; exact absurd (h1.1.symm.trans h2.1) (by decide)
  rw [hflips, htf_eq_ft]
  exact ⟨S_ft.card, rfl⟩

end SymmetryPhysics.YangMills2D.PlanarMapTriangulation
