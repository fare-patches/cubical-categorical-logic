{-
  Marks present a section. Evaluation at its chosen representatives
  determines a map on marks, even when the state spaces have higher
  paths. This identifies the comparisons of SectionedSpans with span
  maps equipped with a path of functors and a compatible left triangle.
-}
module Cubical.Categories.Span.Section.Equivalence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Map
open import Cubical.Categories.Span.Section
open import Cubical.Categories.Span.Section.Marking
open import Cubical.Categories.Span.Section.Preservation
open import Cubical.Categories.Span.Section.Bicategory
open import Cubical.WildCat.Base using (WildCatIso; wildiso; WildCat)

open Functor
open Span
open SpanMap
open Section
open Marking
open Sectioned

private
  -- Above a prescribed path on objects, paths of functors form a
  -- proposition. This also applies to the sides of a varying square.
  pathProp : ∀ {ℓ ℓ'} {A B : Category ℓ ℓ'} {F G : Functor A B}
    (r : F .F-ob ≡ G .F-ob) →
    isProp (fiber (cong {x = F} {y = G} F-ob) r)
  pathProp r (p , u) (q , v) i =
    let z = isPropSingl (cong F-ob p , sym u) (cong F-ob q , sym v)
    in FunctorPath≡ {p = p} {q = q} (λ j → z j .fst) i , sym (z i .snd)

  module Evaluation {ℓ ℓ'} {A B : Category ℓ ℓ'} {S : Span A B ℓ ℓ'}
    {s : Section S} (M : Marking s) (D : Category.ob (S .apex) → Type ℓ)
    where
    L = S .left
    Values = (a : Category.ob A) → D (s .σ ⟅ a ⟆)
    Maps = (x : Category.ob (S .apex)) → M .Mark x → D x

    at : Maps → Values
    at k a = k _ (M .pick a)

    route = λ (x : Category.ob (S .apex)) (u : M .Mark x)
      (a : Category.ob A) (p : L ⟅ x ⟆ ≡ a) →
      M .unique a (s .σ ⟅ a ⟆ , M .pick a , λ i → s .law i ⟅ a ⟆)
        (x , u , p)

    along : Values → ∀ x → M .Mark x → singl (L ⟅ x ⟆) → D x
    along z x u (a , p) =
      transport (λ i → D (route x u a p i .fst)) (z a)

    extend : Values → Maps
    extend z x u = along z x u (_ , refl)

    extend-at : ∀ k → extend (at k) ≡ k
    extend-at k = funExt λ x → funExt λ u →
      let r = route x u _ refl
      in fromPathP {A = λ i → D (r i .fst)} (λ i → k _ (r i .snd .fst))

    at-extend : ∀ z → at (extend z) ≡ z
    at-extend z = funExt λ a →
      let x = s .σ ⟅ a ⟆
          u = M .pick a
          h = λ i → s .law i ⟅ a ⟆
          loop = isProp→isSet (M .unique a) _ _ (route x u a h) refl
      in cong (along z x u) (isPropSingl (_ , refl) (a , h)) ∙
         (λ i → transport (λ j → D (loop i j .fst)) (z a)) ∙
         transportRefl (z a)

  module RoundTrip {ℓ ℓ'} {A B : Category ℓ ℓ'} {S T : Span A B ℓ ℓ'}
    {s : Section S} {t : Section T} (M : Marking s) (N : Marking t)
    (m : SpanMap S T) where
    open Evaluation M (λ x → N .Mark (m .map ⟅ x ⟆))
    read = preservesSection M N m
    write = onMarks M N m
    l = (inclusion s ⋆S m) .leg₁

    value : PreservesSection s t m → Values
    value p a = transport (λ i → N .Mark (p .fst (~ i) ⟅ a ⟆)) (N .pick a)

    -- Read the path of marks backwards, then extend over all marks.
    write-read : ∀ k → write (read k) ≡ k
    write-read k = Σ≡Prop (respectsProp M N m)
      (cong extend (funExt atPick) ∙ extend-at (k .fst))
      where
      atPick : ∀ a → value (read k) a ≡ at (k .fst) a
      atPick a = fromPathP {A = λ i → N .Mark (read k .fst (~ i) ⟅ a ⟆)}
        (λ i → N .unique a
          (m .map ⟅ s .σ ⟅ a ⟆ ⟆ , k .fst _ (M .pick a) , λ j → l j ⟅ a ⟆)
          (t .σ ⟅ a ⟆ , N .pick a , λ j → t .law j ⟅ a ⟆) (~ i) .snd .fst)

    module _ (p : PreservesSection s t m) where
      private
        k = write p
        q = read k
        -- The two paths live in a contractible type only when we
        -- retain the representative, its mark and the meaning path.
        square = λ (a : Category.ob A) →
          let x = m .map ⟅ s .σ ⟅ a ⟆ ⟆
              start = λ j → l j ⟅ a ⟆
              end = t .σ ⟅ a ⟆ , N .pick a , λ j → t .law j ⟅ a ⟆
          in isProp→SquareP (λ _ _ → N .unique a)
            (λ i → x , at-extend (value p) i a , start)
            (λ _ → end)
            (N .unique a (x , at (k .fst) a , start) end)
            (λ j → p .fst j ⟅ a ⟆ ,
              transport-filler (λ i → N .Mark (p .fst (~ i) ⟅ a ⟆))
                (N .pick a) (~ j) , λ r → p .snd j r ⟅ a ⟆)

        paths : q .fst ≡ p .fst
        paths = FunctorPath≡ (λ i j a → square a i j .fst)

      read-write : q ≡ p
      read-write i .fst = paths i
      read-write i .snd j = isProp→SquareP
        (λ u v → pathProp {F = T .left ∘F paths u v} {G = 𝟙⟨ A ⟩}
          (λ r a → square a u v .snd .snd r))
        (λ _ → l , refl) (λ _ → t .law , refl)
        (λ v → q .snd v , refl) (λ v → p .snd v , refl) i j .fst

module _ {ℓ ℓ'} {A B : Category ℓ ℓ'} where
  comparisons : (X Y : Sectioned A B) →
    Hom X Y ≃ (Σ[ m ∈ SpanMap (X .base) (Y .base) ]
      PreservesSection (X .choice) (Y .choice) m)
  comparisons X Y = isoToEquiv (iso
    (λ f → f .fst , commutes {X = X} {Y} f)
    (λ { (m , p) → compare {X = X} {Y} m p })
    (λ { (m , p) i → m , RoundTrip.read-write (X .marks) (Y .marks) m p i })
    (λ { (m , k) i → m , RoundTrip.write-read (X .marks) (Y .marks) m k i }))

  module _ {S : Span A B ℓ ℓ'} {s : Section S} where
    private
      same : PreservesSection s s (idSpanMap S)
      same .fst = Functor≡ (λ _ → refl) (λ _ → refl)
      same .snd = FunctorSquare ((inclusion s ⋆S idSpanMap S) .leg₁)
        (s .law) (λ i → S .left ∘F same .fst i) refl
        (λ i j a → lUnit (λ r → s .law r ⟅ a ⟆) (~ i) j)

      change : (M N : Marking s) → Hom (marked S s M) (marked S s N)
      change M N = compare {X = marked S s M} {marked S s N} (idSpanMap S) same

      chosenMark : (M N : Marking s) (a : Category.ob A) →
        change M N .snd .fst _ (M .pick a) ≡ N .pick a
      chosenMark M N a =
        let module E = Evaluation M (N .Mark)
        in cong (λ z → z a) (E.at-extend (RoundTrip.value M N (idSpanMap S)
             same)) ∙ transportRefl (N .pick a)

      C = SectionCat A B

      cancel : (M N : Marking s) →
        C .WildCat._⋆_ {marked S s M} {marked S s N} {marked S s M}
          (change M N) (change N M) ≡ C .WildCat.id {marked S s M}
      cancel M N i = r i , acts i , isProp→PathP
        (λ j → respectsProp M M (r j) (acts j))
        (λ x y u v f e → change N M .snd .snd x y _ _ f
          (change M N .snd .snd x y u v f e))
        (λ _ _ _ _ _ e → e) i
        where
        module E = Evaluation M (M .Mark)
        r = ⋆S-idL (idSpanMap S)
        f = change M N .snd .fst
        g = change N M .snd .fst
        composite : E.Maps
        composite x u = g x (f x u)
        acts : composite ≡ (λ _ u → u)
        acts = sym (E.extend-at composite) ∙
          cong E.extend (funExt λ a →
            cong (g _) (chosenMark M N a) ∙ chosenMark N M a) ∙
          E.extend-at (λ _ u → u)

    -- Both directions lie over the identity of the underlying span.
    changeMarking : (M N : Marking s) →
      WildCatIso C (marked S s M) (marked S s N)
    changeMarking M N = wildiso (change M N) (change N M)
      (cancel N M) (cancel M N)

module _ {ℓ ℓ'} {A B : Category ℓ ℓ'} where
  canonicalComposite : {C : Category ℓ ℓ'}
    {S : Span A B ℓ ℓ'} {T : Span B C ℓ ℓ'} (s : Section S) (t : Section T) →
    WildCatIso (SectionCat A C) (seq (present s) (present t))
      (present (composeSection s t))
  canonicalComposite s t =
    changeMarking (pairMarking (canonical s) (canonical t))
                  (canonical (composeSection s t))
