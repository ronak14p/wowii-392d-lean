-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section
open Finset SimpleGraph
namespace MatchingBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
def Covers (G : SimpleGraph V) (C : Finset V) := ∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C

omit [DecidableEq V] in
theorem min_cover (G : SimpleGraph V) :
    ∃ C : Finset V, Covers G C ∧ ∀ D, Covers G D → C.card ≤ D.card := by
  classical
  let sets := (univ : Finset (Finset V)).filter (Covers G)
  have hn : sets.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,fun x _ _ => Or.inl (mem_univ x)⟩⟩
  obtain ⟨C,hc,hm⟩ := exists_min_image sets Finset.card hn
  exact ⟨C,(mem_filter.mp hc).2,fun D hd => hm D (mem_filter.mpr ⟨mem_univ _,hd⟩)⟩

theorem match_side (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool)
    (bip : ∀ {x y}, G.Adj x y → side x ≠ side y)
    (C : Finset V) (cover : Covers G C) (minimal : ∀ D, Covers G D → C.card ≤ D.card)
    (b : Bool) :
    ∃ f : {x : V // x ∈ C ∧ side x = b} → V, Function.Injective f ∧
      ∀ x, f x ∉ C ∧ G.Adj x.val (f x) := by
  classical
  let L := {x : V // x ∈ C ∧ side x = b}
  let adj (x : L) := G.neighborFinset x.val \ C
  have hall (s : Finset L) : s.card ≤ (s.biUnion adj).card := by
    let E : L ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    let A := s.map E
    let U := s.biUnion adj
    have incl : A ⊆ C := by
      intro v hv
      obtain ⟨u,_,rfl⟩ := mem_map.mp hv
      exact u.property.1
    have add {x y : V} (hx : x ∈ A) (hy : y ∉ C) (e : G.Adj x y) : y ∈ U := by
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      exact mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hy⟩⟩
    have colour {x : V} (hx : x ∈ A) : side x = b := by
      obtain ⟨u,_,rfl⟩ := mem_map.mp hx
      exact u.property.2
    have kept : Covers G ((C \ A) ∪ U) := by
      intro x y e
      by_cases hx : x ∈ C \ A
      · exact Or.inl (mem_union_left _ hx)
      by_cases hy : y ∈ C \ A
      · exact Or.inr (mem_union_left _ hy)
      simp only [mem_sdiff,not_and,not_not] at hx hy
      rcases cover x y e with cx | cy
      · have ax := hx cx
        have ny : y ∉ C := fun cy => bip e ((colour ax).trans (colour (hy cy)).symm)
        exact Or.inr (mem_union_right _ (add ax ny e))
      · have ay := hy cy
        have nx : x ∉ C := fun cx => bip e ((colour (hx cx)).trans (colour ay).symm)
        exact Or.inl (mem_union_right _ (add ay nx e.symm))
    have hm := (minimal _ kept).trans (card_union_le _ _)
    have eq := card_sdiff_add_card_eq_card incl
    have hs : A.card = s.card := card_map _
    change s.card ≤ U.card
    omega
  obtain ⟨f,hf,ha⟩ := (all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
  exact ⟨f,hf,fun x => ⟨(mem_sdiff.mp (ha x)).2, (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (ha x)).1⟩⟩

/-- Distinct edges indexed by one selected endpoint, with both endpoints in the support set. -/
def Pairing (G : SimpleGraph V) (U C : Finset V) : Prop :=
  ∃ f : ↥C ↪ V, ∀ x, x.val ∈ U ∧ f x ∈ U ∧ f x ∉ C ∧ G.Adj x.val (f x)

theorem konig (H G : SimpleGraph V) (U : Finset V) (side : V → Bool)
    (edges : ∀ {v w}, H.Adj v w → G.Adj v w ∧ v ∈ U ∧ w ∈ U ∧ side v ≠ side w) :
    ∃ C, Covers H C ∧ Pairing G U C := by
  classical
  obtain ⟨C,covers,small⟩ := min_cover H
  have bip {x y} (e : H.Adj x y) := (edges e).2.2.2
  choose f hi he using fun b => match_side H side (@bip) C covers small b
  let endpoint (x : ↥C) := f (side x.val) ⟨x.val,x.property,rfl⟩
  have he' (x : ↥C) : endpoint x ∉ C ∧ H.Adj x.val (endpoint x) :=
    he _ ⟨x.val,x.property,rfl⟩
  have inj : Function.Injective endpoint := by
    intro x y same
    have hx := bip (he' x).2
    have hy := bip (he' y).2
    rw [same] at hx
    have col : side x.val = side y.val := by
      cases a : side x.val <;> cases b : side y.val <;> cases c : side (endpoint y) <;> simp_all
    have point (u : ↥C) (a : Bool) (h : side u.val = a) :
        endpoint u = f a ⟨u.val,u.property,h⟩ := by
      cases h
      rfl
    rw [point x _ col, point y _ rfl] at same
    exact Subtype.ext (congrArg (fun p : {z : V // z ∈ C ∧ side z = side y.val} => p.val) (hi _ same))
  refine ⟨C,covers,⟨⟨endpoint,inj⟩,?_⟩⟩
  intro x
  obtain ⟨e,hx,hy,_⟩ := edges (he' x).2
  exact ⟨hx,hy,(he' x).1,e⟩

def cutGraph (G : SimpleGraph V) (side : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ side x ≠ side y
  symm := ⟨fun _ _ h => ⟨h.1.symm,Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

omit [DecidableEq V] in
/-- A prescribed independent set sees all its edges cross. Every other nonisolated
vertex can simultaneously see at least one crossing edge. -/
theorem mixed_cut (G : SimpleGraph V) (A : Finset V)
    (indep : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) :
    ∃ side : V → Bool,
      (∀ x ∈ A, ∀ y, G.Adj x y → (cutGraph G side).Adj x y) ∧
      ∀ x, (∃ y, G.Adj x y) → ∃ y, (cutGraph G side).Adj x y := by
  classical
  let ok (s : V → Bool) := ∀ x ∈ A, ∀ y, G.Adj x y → s x ≠ s y
  let choices := (univ : Finset (V → Bool)).filter ok
  let good (s : V → Bool) := univ.filter fun x => ∃ y, (cutGraph G s).Adj x y
  have start : choices.Nonempty := by
    use fun v => decide (v ∈ A)
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro x hx y e
    have hy : y ∉ A := fun h => indep x hx y h e
    simp [hx,hy]
  obtain ⟨s,hs,largest⟩ := exists_max_image choices (fun t => (good t).card) start
  have preserve := (mem_filter.mp hs).2
  refine ⟨s,fun x hx y e => ⟨e,preserve x hx y e⟩,?_⟩
  rintro x ⟨z,ez⟩
  by_contra! bad
  have same {y} (e : G.Adj x y) : s x = s y :=
    Classical.byContradiction fun he => bad y ⟨e,he⟩
  let t := Function.update s x (!s x)
  have unchanged {u v : V} (h : (cutGraph G s).Adj u v) : (cutGraph G t).Adj u v := by
    have hu : u ≠ x := fun eq => by subst u; exact h.2 (same h.1)
    have hv : v ≠ x := fun eq => by subst v; exact h.2 (same h.1.symm).symm
    exact ⟨h.1,by simpa [t,hu,hv] using h.2⟩
  have ht : t ∈ choices := by
    refine mem_filter.mpr ⟨mem_univ _,fun u hu v e => ?_⟩
    exact (unchanged ⟨e,preserve u hu v e⟩).2
  have incl : good s ⊆ good t := by
    intro u h
    obtain ⟨v,e⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,v,unchanged e⟩
  have lost : x ∉ good s := fun h => (mem_filter.mp h).2.elim fun v e => bad v e
  have gained : x ∈ good t := by
    refine mem_filter.mpr ⟨mem_univ _,z,ez,?_⟩
    simp [t,ez.ne.symm,← same ez]
  have bigger := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨incl,(by
    intro h; exact lost (h ▸ gained))⟩)
  exact (Nat.not_lt_of_ge (largest _ ht)) bigger

def onSet (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ U ∧ y ∈ U
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def Near (G : SimpleGraph V) (x : V) (S : Finset V) := ∃ y ∈ S, G.Adj x y
def Twice (G : SimpleGraph V) (x : V) (S : Finset V) :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj x a ∧ G.Adj x b

theorem select (G : SimpleGraph V) (U A : Finset V)
    (indep : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) :
    ∃ C, Pairing G U C ∧
      (∀ x ∈ A, x ∈ U → x ∉ C → ∀ y ∈ U, G.Adj x y → y ∈ C) ∧
      ∀ x ∈ U, x ∉ C → Near G x U → Near G x C := by
  classical
  let R := onSet G U
  obtain ⟨s,ha,hn⟩ := mixed_cut R A (fun x hx y hy e => indep x hx y hy e.1)
  let H := cutGraph R s
  obtain ⟨C,cover,matching⟩ := konig H G U s (fun e => ⟨e.1.1,e.1.2.1,e.1.2.2,e.2⟩)
  refine ⟨C,matching,?_,?_⟩
  · intro x hx xu xc y yu e
    exact (cover x y (ha x hx y ⟨e,xu,yu⟩)).resolve_left xc
  · rintro x xu xc ⟨y,yu,e⟩
    obtain ⟨z,ez⟩ := hn x ⟨y,e,xu,yu⟩
    exact ⟨z,(cover x z ez).resolve_left xc,ez.1.1⟩

noncomputable def Outside (G : SimpleGraph V) (Q : Finset V) : Finset V := by
  classical
  exact univ.filter fun v => v ∉ Q ∧ ¬Near G v Q

theorem mem_outside (G : SimpleGraph V) (Q : Finset V) (v : V) :
    v ∈ Outside G Q ↔ v ∉ Q ∧ ¬Near G v Q := by
  classical
  simp [Outside]

theorem finish (G : SimpleGraph V) (Q : Finset V)
    (enough : ∀ x ∉ Q, ∃ a b, a ≠ b ∧ G.Adj x a ∧ G.Adj x b)
    (indep : ∀ x ∈ Outside G Q, ∀ y ∈ Outside G Q, ¬G.Adj x y) :
    ∃ C, Pairing G Qᶜ C ∧ ∀ x ∉ Q ∪ C, Twice G x (Q ∪ C) := by
  classical
  obtain ⟨C,matchC,all,one⟩ := select G Qᶜ (Outside G Q) indep
  refine ⟨C,matchC,?_⟩
  intro x hx
  obtain ⟨xq,xc⟩ := not_or.mp (fun h => hx (mem_union.mpr h))
  obtain ⟨a,b,ab,ea,eb⟩ := enough x xq
  by_cases has : Near G x Q
  · obtain ⟨p,hp,ep⟩ := has
    by_cases two : Twice G x Q
    · obtain ⟨u,hu,v,hv,uv,eu,ev⟩ := two
      exact ⟨u,mem_union_left _ hu,v,mem_union_left _ hv,uv,eu,ev⟩
    have nr : Near G x Qᶜ := by
      by_cases aq : a ∈ Q
      · have bq : b ∉ Q := fun hb => two ⟨a,aq,b,hb,ab,ea,eb⟩
        exact ⟨b,mem_compl.mpr bq,eb⟩
      · exact ⟨a,mem_compl.mpr aq,ea⟩
    obtain ⟨y,yc,ey⟩ := one x (mem_compl.mpr xq) xc nr
    have ly := (matchC.choose_spec ⟨y,yc⟩).1
    exact ⟨p,mem_union_left _ hp,y,mem_union_right _ yc,
      fun e => (mem_compl.mp ly) (e ▸ hp),ep,ey⟩
  · have all_neighbors :=  all x ((mem_outside ..).mpr ⟨xq,has⟩) (mem_compl.mpr xq) xc
    have ac := all_neighbors a (mem_compl.mpr fun aq => has ⟨a,aq,ea⟩) ea
    have bc := all_neighbors b (mem_compl.mpr fun bq => has ⟨b,bq,eb⟩) eb
    exact ⟨a,mem_union_right _ ac,b,mem_union_right _ bc,ab,ea,eb⟩

theorem join {G : SimpleGraph V} {U W C S : Finset V}
    (hC : Pairing G U C) (hS : Pairing G W S) (dis : Disjoint U W) :
    Pairing G univ (C ∪ S) ∧ (C ∪ S).card = C.card + S.card := by
  classical
  obtain ⟨f,hf⟩ := hC
  obtain ⟨g,hg⟩ := hS
  have cu {x} (hx : x ∈ C) := (hf ⟨x,hx⟩).1
  have sw {x} (hx : x ∈ S) := (hg ⟨x,hx⟩).1
  have cs : Disjoint C S := Finset.disjoint_left.mpr (fun _ hx hy => Finset.disjoint_left.mp dis (cu hx) (sw hy))
  let dest (x : ↥(C ∪ S)) := if hc : x.val ∈ C then f ⟨x.val,hc⟩
    else g ⟨x.val,(mem_union.mp x.property).resolve_left hc⟩
  have inj : Function.Injective dest := by
    intro x y eq
    by_cases hx : x.val ∈ C <;> by_cases hy : y.val ∈ C
    · simp only [dest,dite_eq_left hx,dite_eq_left hy] at eq
      exact Subtype.ext (congrArg (fun v : ↥C => v.val) (f.injective eq))
    · simp only [dest,dite_eq_left hx,dite_eq_right hy] at eq
      exact False.elim (Finset.disjoint_left.mp dis (hf _).2.1 (eq ▸ (hg _).2.1))
    · simp only [dest,dite_eq_right hx,dite_eq_left hy] at eq
      exact False.elim (Finset.disjoint_left.mp dis (hf _).2.1 (eq ▸ (hg _).2.1))
    · simp only [dest,dite_eq_right hx,dite_eq_right hy] at eq
      exact Subtype.ext (congrArg (fun v : ↥S => v.val) (g.injective eq))
  refine ⟨⟨⟨dest,inj⟩,?_⟩,card_union_of_disjoint cs⟩
  intro x
  refine ⟨mem_univ _,mem_univ _,?_⟩
  change dest x ∉ C ∪ S ∧ G.Adj x.val (dest x)
  by_cases hx : x.val ∈ C
  · simp only [dest,dite_eq_left hx]
    obtain ⟨_,fu,fc,e⟩ := hf ⟨x,hx⟩
    exact ⟨fun h => (mem_union.mp h).elim fc (fun s => Finset.disjoint_left.mp dis fu (sw s)),e⟩
  · simp only [dest,dite_eq_right hx]
    obtain ⟨_,gw,gs,e⟩ := hg ⟨x,(mem_union.mp x.property).resolve_left hx⟩
    exact ⟨fun h => (mem_union.mp h).elim (fun c => Finset.disjoint_left.mp dis (cu c) gw) gs,e⟩

noncomputable def nb (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact univ.filter fun x => Near G x S
omit [DecidableEq V] in
theorem mem_nb (G : SimpleGraph V) (S : Finset V) (v : V) : v ∈ nb G S ↔ Near G v S := by
  classical
  simp [nb]

variable (G : SimpleGraph V) [DecidableRel G.Adj]
def leaves := univ.filter fun v => G.degree v = 1
def minima := univ.filter fun v => ∀ w, G.degree v ≤ G.degree w

theorem leaf_pairing (P : Finset V) (hp : ∀ x ∈ P, G.degree x = 1) :
    Pairing G (P ∪ (nb G P \ P)) (nb G P \ P) := by
  classical
  let S := nb G P \ P
  have leaf (x : ↥S) := (mem_nb G P x.val).mp (mem_sdiff.mp x.property).1
  choose f hf e using leaf
  have inj : Function.Injective f := by
    intro x y eq
    obtain ⟨a,_,uniq⟩ := (G.degree_eq_one_iff_existsUnique_adj.mp (hp _ (hf x)))
    have e2 := (e y).symm
    rw [← eq] at e2
    exact Subtype.ext ((uniq _ (e x).symm).trans (uniq _ e2).symm)
  exact ⟨⟨f,inj⟩,fun x => ⟨mem_union_right _ x.property,mem_union_left _ (hf x),
    fun h => (mem_sdiff.mp h).2 (hf x),e x⟩⟩

/-- A matching is described by its set of first endpoints and an injective choice of
second endpoints disjoint from that set. This also describes matchings of an induced subgraph. -/
theorem pendant_bound (positive : ∀ v, 0 < G.degree v) :
    let P := leaves G
    let B := (nb G (nb G P))ᶜ
    ∃ D M N : Finset V, (∀ x ∉ D, Twice G x D) ∧
      Pairing G univ M ∧ Pairing G B N ∧ D.card ≤ M.card + N.card + P.card := by
  classical
  let P := leaves G
  let S := nb G P \ P
  let B := (nb G (nb G P))ᶜ
  have hp (v) (h : v ∈ P) : G.degree v = 1 := (mem_filter.mp h).2
  obtain ⟨N,matchN,_,one⟩ := select G B ∅ (by simp)
  let Q := (P ∪ S) ∪ N
  have pq : P ⊆ Q := fun _ h => mem_union_left _ (mem_union_left _ h)
  have sq : nb G P ⊆ Q := by
    intro v h
    by_cases p : v ∈ P
    · exact pq p
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨h,p⟩))
  have nq : N ⊆ Q := subset_union_right
  have rem {x} (h : x ∈ Outside G Q) : x ∈ B := by
    apply mem_compl.mpr
    intro hh
    obtain ⟨v,hv,e⟩ := (mem_nb ..).mp hh
    exact ((mem_outside ..).mp h).2 ⟨v,sq hv,e⟩
  have independent : ∀ x ∈ Outside G Q, ∀ y ∈ Outside G Q, ¬G.Adj x y := by
    intro x hx y hy e
    obtain ⟨ax,bx⟩ := (mem_outside ..).mp hx
    obtain ⟨z,hz,ez⟩ := one x (rem hx) (fun m => ax (nq m)) ⟨y,rem hy,e⟩
    exact bx ⟨z,nq hz,ez⟩
  have enough (x) (hx : x ∉ Q) : ∃ a b, a ≠ b ∧ G.Adj x a ∧ G.Adj x b := by
    have nx : G.degree x ≠ 1 := fun h => hx (pq (mem_filter.mpr ⟨mem_univ _,h⟩))
    have card : 1 < (G.neighborFinset x).card := by
      rw [card_neighborFinset_eq_degree]
      have := positive x
      omega
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp card
    exact ⟨a,b,ne,(G.mem_neighborFinset _ _).mp ha,(G.mem_neighborFinset _ _).mp hb⟩
  obtain ⟨C,matchC,dom⟩ := finish G Q enough independent
  have di : Disjoint (P ∪ S) Qᶜ := Finset.disjoint_left.mpr
    (fun _ h hc => (mem_compl.mp hc) (mem_union_left _ h))
  obtain ⟨both,size⟩ := join (leaf_pairing G P hp) matchC di
  refine ⟨Q ∪ C,S ∪ C,N,dom,both,matchN,?_⟩
  change (Q ∪ C).card ≤ (S ∪ C).card + N.card + P.card
  change (S ∪ C).card = S.card + C.card at size
  rw [size]
  have c1 := card_union_le Q C
  have c2 := card_union_le (P ∪ S) N
  have c3 := card_union_le P S
  dsimp only [Q] at c1 ⊢
  omega

/-- Minimum size of a 2-dominating set. The full vertex set always qualifies. -/
noncomputable def gamma2 (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ D : Finset V, (∀ v ∉ D, Twice G v D) ∧ D.card = n}

/-- Matching number of the subgraph induced by U. -/
noncomputable def matching (G : SimpleGraph V) (U : Finset V) : ℕ := by
  classical
  exact univ.sup fun C : Finset V => if Pairing G U C then C.card else 0

omit [DecidableEq V] in
theorem matching_bound {G : SimpleGraph V} {U C : Finset V} (h : Pairing G U C) :
    C.card ≤ matching G U := by
  classical
  have bound := Finset.le_sup (f := fun Z : Finset V => if Pairing G U Z then Z.card else 0) (mem_univ C)
  simpa only [ite_eq_left h,matching] using bound

theorem leaves_bound (positive : ∀ v, 0 < G.degree v) :
    gamma2 G ≤ matching G univ + matching G (nb G (nb G (leaves G)))ᶜ + (leaves G).card := by
  obtain ⟨D,M,N,dom,m,n,size⟩ := pendant_bound G positive
  have upper : gamma2 G ≤ D.card := Nat.sInf_le (show ∃ Z, (∀ v ∉ Z, Twice G v Z) ∧ Z.card = D.card from ⟨D,dom,rfl⟩)
  have hm := matching_bound m
  have hn := matching_bound n
  omega

/-- Graffiti.pc 392d for connected graphs of order greater than two. -/
theorem conjecture392d (hn : 2 < Fintype.card V) (connected : G.Connected) :
    gamma2 G ≤ matching G univ + matching G (nb G (nb G (leaves G)))ᶜ + (minima G).card := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have pos (v : V) : 0 < G.degree v := connected.preconnected.degree_pos_of_nontrivial v
  have inc : leaves G ⊆ minima G := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun v => ?_⟩
    rw [(mem_filter.mp hx).2]
    exact pos v
  exact (leaves_bound G pos).trans (Nat.add_le_add_left (card_le_card inc) _)

end MatchingBudget
