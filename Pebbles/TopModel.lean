import Pebbles.Corollaries

namespace Pebbles

universe v u

variable {σ : Voc.{v}} {k : Nat}

namespace TopModel

def leT (K : Model.{v, u} σ) : Option K.W → Option K.W → Prop
  | _, none => True
  | none, some _ => False
  | some w, some w' => K.le w w'

theorem leT_refl (K : Model.{v, u} σ) : ∀ x, leT K x x
  | none => True.intro
  | some w => K.le_refl w

theorem leT_trans (K : Model.{v, u} σ) :
    ∀ {x y z : Option K.W}, leT K x y → leT K y z → leT K x z
  | _, _, none, _, _ => True.intro
  | _, none, some _, _, h2 => False.elim h2
  | none, some _, some _, h1, _ => False.elim h1
  | some _, some _, some _, h1, h2 => K.le_trans h1 h2

def addTop (K : Model.{v, u} σ) (c0 : K.D) : Model.{v, u} σ where
  W := Option K.W
  le := leT K
  le_refl := leT_refl K
  le_trans := leT_trans K
  D := K.D
  dom := fun x c => match x with
    | none => True
    | some w => K.dom w c
  dom_mono := fun {x y} c h hc => by
    cases y with
    | none => exact True.intro
    | some y =>
      cases x with
      | none => exact False.elim h
      | some x => exact K.dom_mono c h hc
  dom_nonempty := fun x => by
    cases x with
    | none => exact ⟨c0, True.intro⟩
    | some w => exact K.dom_nonempty w
  eqv := fun x c d => match x with
    | none => True
    | some w => K.eqv w c d
  eqv_refl := fun x c => by
    cases x with
    | none => exact True.intro
    | some w => exact K.eqv_refl w c
  eqv_symm := fun {x c d} h => by
    cases x with
    | none => exact True.intro
    | some w => exact K.eqv_symm h
  eqv_trans := fun {x c d e} h1 h2 => by
    cases x with
    | none => exact True.intro
    | some w => exact K.eqv_trans h1 h2
  eqv_mono := fun {x y} c d h he => by
    cases y with
    | none => exact True.intro
    | some y =>
      cases x with
      | none => exact False.elim h
      | some x => exact K.eqv_mono c d h he
  rel := fun R x t => match x with
    | none => True
    | some w => K.rel R w t
  rel_mono := fun R {x y} t h hr => by
    cases y with
    | none => exact True.intro
    | some y =>
      cases x with
      | none => exact False.elim h
      | some x => exact K.rel_mono R t h hr
  rel_congr := fun R x t t' h hr => by
    cases x with
    | none => exact True.intro
    | some w => exact K.rel_congr R w t t' h hr
  abn := fun x => match x with
    | none => True
    | some w => K.abn w
  abn_mono := fun {x y} h ha => by
    cases y with
    | none => exact True.intro
    | some y =>
      cases x with
      | none => exact False.elim h
      | some x => exact K.abn_mono h ha

variable (K : Model.{v, u} σ) (c0 : K.D)

theorem top_triv : ∀ (n : Nat) (S : Fin k → Prop) (b : Fin k → K.D),
    Triv (addTop K c0) n S (none : Option K.W) b := by
  intro n
  induction n with
  | zero =>
    intro S b
    exact ⟨True.intro, fun _ _ _ _ => True.intro, fun _ _ _ => True.intro⟩
  | succ n ih =>
    intro S b
    refine ⟨⟨True.intro, fun _ _ _ _ => True.intro, fun _ _ _ => True.intro⟩, ?_⟩
    intro i v' hv d _
    cases v' with
    | none => exact ih _ _
    | some v' => exact False.elim hv

def ZKT : Rel K (addTop K c0) k :=
  fun _ _ w a v b => v = none ∨ (v = some w ∧ b = a)

def ZTK : Rel (addTop K c0) K k :=
  fun _ _ v b w a => v = some w ∧ b = a

theorem backForth_KT : BackForth K (addTop K c0) (ZKT K c0 (k := k)) (ZTK K c0) where
  atom := by
    intro n S w a v b hz
    cases hz with
    | inl e =>
      subst e
      exact ⟨fun _ => True.intro, fun _ _ _ _ _ => True.intro, fun _ _ _ _ => True.intro⟩
    | inr e =>
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨fun h => h, fun _ _ _ _ h => h, fun _ _ _ h => h⟩
  imp := by
    intro n S w a v b hz v' hv hnt
    cases v' with
    | none => exact (hnt (top_triv K c0 n S b)).elim
    | some v' =>
      cases hz with
      | inl e => subst e; exact False.elim hv
      | inr e =>
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨v', hv, ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  ex := by
    intro n S w a v b hz i c hc
    cases hz with
    | inl e => subst e; exact ⟨c, True.intro, Or.inl rfl⟩
    | inr e =>
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨c, hc, Or.inr ⟨rfl, rfl⟩⟩
  all := by
    intro n S w a v b hz i v' hv d hd
    cases v' with
    | none =>
      obtain ⟨c, hc⟩ := K.dom_nonempty w
      exact ⟨w, c, K.le_refl w, hc, Or.inl rfl⟩
    | some v' =>
      cases hz with
      | inl e => subst e; exact False.elim hv
      | inr e =>
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨v', d, hv, hd, Or.inr ⟨rfl, rfl⟩⟩

theorem backForth_TK : BackForth (addTop K c0) K (ZTK K c0 (k := k)) (ZKT K c0) where
  atom := by
    intro n S v b w a hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨fun h => h, fun _ _ _ _ h => h, fun _ _ _ h => h⟩
  imp := by
    intro n S v b w a hz w' hw _
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨some w', hw, Or.inr ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  ex := by
    intro n S v b w a hz i d hd
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨d, hd, ⟨rfl, rfl⟩⟩
  all := by
    intro n S v b w a hz i w' hw c hc
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨some w', c, hw, hc, ⟨rfl, rfl⟩⟩

theorem wins_to_top (p n : Nat) (S : Fin k → Prop) (w : K.W) (a : Fin k → K.D) :
    Wins p K (addTop K c0) n S w a (some w) a :=
  wins_of_backForth p K (addTop K c0) (ZKT K c0) (ZTK K c0) (backForth_KT K c0)
    (backForth_TK K c0) n S w a (some w) a (Or.inr ⟨rfl, rfl⟩)

theorem wins_from_top (p n : Nat) (S : Fin k → Prop) (w : K.W) (a : Fin k → K.D) :
    Wins p (addTop K c0) K n S (some w) a w a :=
  wins_of_backForth p (addTop K c0) K (ZTK K c0) (ZKT K c0) (backForth_TK K c0)
    (backForth_KT K c0) n S (some w) a w a ⟨rfl, rfl⟩

theorem forces_addTop (φ : Formula σ k) (w : K.W) (a : Fin k → K.D) :
    Forces K φ w a ↔ Forces (addTop K c0) φ (some w) a := by
  obtain ⟨n, hr⟩ := exists_rank φ
  obtain ⟨p, hb⟩ := Formula.exists_bound φ hr
  have hf : φ.FVIn (fun _ => True) := fvIn_of_all φ _ (fun _ => True.intro)
  exact ⟨(wins_to_top K c0 p n _ w a).pres φ hb hf, (wins_from_top K c0 p n _ w a).pres φ hb hf⟩

theorem not_winsU_addTop (hK : K.Intuitionistic) (p n : Nat) (S : Fin k → Prop) (w : K.W)
    (a : Fin k → K.D) : ¬ WinsU (p + 1) K (addTop K c0) n S w a (some w) a := by
  intro h
  obtain ⟨w', _, h2, _⟩ := h.world none True.intro
  exact hK w' (h2.atom.1 True.intro)

end TopModel

end Pebbles
