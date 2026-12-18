{-
  Sectioned spans and their comparisons. A comparison remembers the
  function on marks. Along a path of span maps this function must vary
  dependently. The arrow condition alone is propositional.
-}
module Cubical.Categories.Span.Section.Bicategory where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Map
open import Cubical.Categories.Span.Properties
open import Cubical.Categories.Span.Horizontal
open import Cubical.Categories.Span.Inverse
import Cubical.Categories.Span.Coherence as Laws
open import Cubical.Categories.Span.Section
open import Cubical.Categories.Span.Section.Marking
open import Cubical.Categories.Span.Section.Preservation
open import Cubical.WildCat.Base
open import Cubical.WildCat.Properties
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Functor

open WildCat
open wildIsIso
open WildBicategory
open WildNatIso
open WildNatTrans

module _ {ℓ ℓ'} where
  private variable
    A B C D : Category ℓ ℓ'

  record Sectioned (A B : Category ℓ ℓ') : Type (ℓ-suc (ℓ-max ℓ ℓ')) where
    constructor marked
    field
      base : Span A B ℓ ℓ'
      choice : Section base
      marks : Marking choice

  open Sectioned

  present : {S : Span A B ℓ ℓ'} → Section S → Sectioned A B
  present s = marked _ s (canonical s)

  one : (A : Category ℓ ℓ') → Sectioned A A
  one A = marked (idSpan A) (identitySection A) (identityMarking A)

  seq : Sectioned A B → Sectioned B C → Sectioned A C
  seq (marked S s M) (marked T t N) =
    marked (composeSpan S T) (composeSection s t) (pairMarking M N)

  Hom : Sectioned A B → Sectioned A B → Type (ℓ-max ℓ ℓ')
  Hom X Y = Σ[ m ∈ SpanMap (X .base) (Y .base) ]
    Preserves (X .marks) (Y .marks) m

  compare : {X Y : Sectioned A B} (m : SpanMap (X .base) (Y .base)) →
    PreservesSection (X .choice) (Y .choice) m → Hom X Y
  compare {X = X} {Y} m p = m , onMarks (X .marks) (Y .marks) m p

  commutes : {X Y : Sectioned A B} (f : Hom X Y) →
    PreservesSection (X .choice) (Y .choice) (f .fst)
  commutes {X = X} {Y} (m , k) =
    preservesSection (X .marks) (Y .marks) m k

  private
    over : {X Y : Sectioned A B} {f g : Hom X Y} (p : f .fst ≡ g .fst) →
      PathP (λ i → Action (X .marks) (Y .marks) (p i))
        (f .snd .fst) (g .snd .fst) → f ≡ g
    over {X = X} {Y} {f} {g} p q i = p i , q i ,
      isProp→PathP (λ j → respectsProp (X .marks) (Y .marks) (p j) (q j))
        (f .snd .snd) (g .snd .snd) i

  SectionCat : (A B : Category ℓ ℓ') → WildCat _ _
  SectionCat A B .ob = Sectioned A B
  SectionCat A B .Hom[_,_] = Hom
  SectionCat A B .id = idSpanMap _ , (λ _ u → u) , λ _ _ _ _ _ e → e
  SectionCat A B ._⋆_ (f , k , p) (g , l , q) =
    f ⋆S g , (λ x u → l _ (k x u)) ,
    λ x y u v h e → q _ _ _ _ _ (p x y u v h e)
  SectionCat A B .⋆IdL {X} {Y} f =
    over {X = X} {Y} (⋆S-idL (f .fst)) (λ _ → f .snd .fst)
  SectionCat A B .⋆IdR {X} {Y} f =
    over {X = X} {Y} (⋆S-idR (f .fst)) (λ _ → f .snd .fst)
  SectionCat A B .⋆Assoc {X} {_} {_} {Y} f g h = over {X = X} {Y}
    (⋆S-assoc (f .fst) (g .fst) (h .fst))
    (λ _ x u → h .snd .fst _ (g .snd .fst _ (f .snd .fst x u)))

  tensor : {X X' : Sectioned A B} {Y Y' : Sectioned B C} →
    Hom X X' → Hom Y Y' → Hom (seq X Y) (seq X' Y')
  tensor (f , k , p) (g , l , q) = horizontal f g ,
    (λ x u → k _ (u .fst) , l _ (u .snd)) ,
    λ x y u v h e → p _ _ _ _ _ (e .fst) , q _ _ _ _ _ (e .snd)

  private
    invert : {X Y : Sectioned A B} (e : SpanIso (X .base) (Y .base))
      (p : Preserves (X .marks) (Y .marks) (isoMap e))
      (q : Preserves (Y .marks) (X .marks) (Inverse.inverse e)) →
      PathP (λ i → Action (Y .marks) (Y .marks) (Inverse.sec e i))
        (λ x u → p .fst _ (q .fst x u)) (λ _ u → u) →
      PathP (λ i → Action (X .marks) (X .marks) (Inverse.Other.law e i))
        (λ x u → q .fst _ (p .fst x u)) (λ _ u → u) →
      wildIsIso {C = SectionCat A B} {x = X} {y = Y} (isoMap e , p)
    invert e p q s r .inv' = Inverse.inverse e , q
    invert {Y = Y} e p q s r .sect = over {X = Y} {Y} (Inverse.sec e) s
    invert {A = A} {B} {X} {Y} e p q s r .retr =
      twoSections (SectionCat A B) {X} {Y}
      (isoMap e , p) (Inverse.inverse e , q) (Inverse.Other.back e , p)
      (over {X = Y} {Y} (Inverse.sec e) s)
      (over {X = X} {X} (Inverse.Other.law e) r)

  private
    dropL : (X : Sectioned A B) → Hom (seq (one A) X) X
    dropL X = isoMap (composeSpan-idL (X .base)) ,
      (λ _ u → u .snd) , λ _ _ _ _ _ e → e .snd

    dropR : (X : Sectioned A B) → Hom (seq X (one B)) X
    dropR X = isoMap (composeSpan-idR (X .base)) ,
      (λ _ u → u .fst) , λ _ _ _ _ _ e → e .fst

    regroup : (X : Sectioned A B) (Y : Sectioned B C) (Z : Sectioned C D) →
      Hom (seq (seq X Y) Z) (seq X (seq Y Z))
    regroup X Y Z = isoMap (composeSpan-assoc (X .base) (Y .base) (Z .base)) ,
      (λ { _ ((u , v) , w) → u , v , w }) ,
      λ { _ _ _ _ _ ((p , q) , r) → p , q , r }

  SectionedSpans : WildBicategory (ℓ-suc (ℓ-max ℓ ℓ'))
    (ℓ-suc (ℓ-max ℓ ℓ')) (ℓ-max ℓ ℓ')
  SectionedSpans .Obj = Category ℓ ℓ'
  SectionedSpans .hom = SectionCat
  SectionedSpans .unit = one
  SectionedSpans .comp₁ A B C .WildFunctor.F-ob (X , Y) = seq X Y
  SectionedSpans .comp₁ A B C .WildFunctor.F-hom
    {X , Y} {U , V} (f , g) = tensor {X = X} {U} {Y} {V} f g
  SectionedSpans .comp₁ A B C .WildFunctor.F-id {X , Y} =
    over {X = seq X Y} {seq X Y}
      (horizontal-id (X .base) (Y .base)) (λ _ _ u → u)
  SectionedSpans .comp₁ A B C .WildFunctor.F-seq
    {X , Y} {_} {Z , W} (f , g) (h , k) =
    over {X = seq X Y} {seq Z W}
      (interchange (f .fst) (g .fst) (h .fst) (k .fst))
      (λ _ x u → h .snd .fst _ (f .snd .fst _ (u .fst)) ,
                 k .snd .fst _ (g .snd .fst _ (u .snd)))
  SectionedSpans .unitorL A B .trans .N-ob = dropL
  SectionedSpans .unitorL A B .trans .N-hom {X} {Y} f =
    over {X = seq (one A) X} {Y} (Laws.idL-natural (f .fst))
      (λ _ _ u → f .snd .fst _ (u .snd))
  SectionedSpans .unitorL A B .isIs X =
    invert {X = seq (one A) X} {X}
      (composeSpan-idL (X .base)) (dropL X .snd)
      ((λ _ u → tt* , u) , λ _ _ _ _ _ e → tt* , e)
      (λ _ _ u → u) (λ _ _ u → u)
  SectionedSpans .unitorR A B .trans .N-ob = dropR
  SectionedSpans .unitorR A B .trans .N-hom {X} {Y} f =
    over {X = seq X (one B)} {Y} (Laws.idR-natural (f .fst))
      (λ _ _ u → f .snd .fst _ (u .fst))
  SectionedSpans .unitorR A B .isIs X =
    invert {X = seq X (one B)} {X}
      (composeSpan-idR (X .base)) (dropR X .snd)
      ((λ _ u → u , tt*) , λ _ _ _ _ _ e → e , tt*)
      (λ _ _ u → u) (λ _ _ u → u)
  SectionedSpans .associator A B C D .trans .N-ob (X , Y , Z) = regroup X Y Z
  SectionedSpans .associator A B C D .trans .N-hom
    {X , Y , Z} {U , V , W} (f , g , h) =
    over {X = seq (seq X Y) Z} {seq U (seq V W)}
      (Laws.assoc-natural (f .fst) (g .fst) (h .fst))
      (λ _ _ u → f .snd .fst _ (u .fst .fst) ,
                 g .snd .fst _ (u .fst .snd) , h .snd .fst _ (u .snd))
  SectionedSpans .associator A B C D .isIs (X , Y , Z) =
    invert {X = seq (seq X Y) Z} {seq X (seq Y Z)}
      (composeSpan-assoc (X .base) (Y .base) (Z .base))
      (regroup X Y Z .snd)
      ((λ { _ (u , v , w) → (u , v) , w }) ,
       λ { _ _ _ _ _ (p , q , r) → (p , q) , r })
      (λ _ _ u → u) (λ _ _ u → u)
  SectionedSpans .triangle A B C X Y =
    over {X = seq (seq X (one B)) Y} {seq X Y}
      (Laws.triangle (X .base) (Y .base))
      (λ _ _ u → u .fst .fst , u .snd)
  SectionedSpans .pentagon A B C D E X Y Z W =
    over {X = seq (seq (seq X Y) Z) W} {seq X (seq Y (seq Z W))}
      (Laws.pentagon (X .base) (Y .base) (Z .base) (W .base))
      (λ { _ _ (((u , v) , w) , z) → u , v , w , z })
