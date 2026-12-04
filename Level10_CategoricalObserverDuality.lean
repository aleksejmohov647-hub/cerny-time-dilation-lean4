namespace Level10_CategoricalObserverDuality

open Level0_Difference Level1_FanoLogic Level6_TamariK4AndPregeometricTime
open Level9_PregeometricInformationEntropy

/-- Категориальная дуальность Наблюдатель ↔ Объект на 16-элементной решётке:
    1) Контравариантность (обращение морфизмов порядка): a ≤ b ↔ ¬b ≤ ¬a.
    2) Инволютивность функтора дуальности: ¬(¬a) = a.
    3) Тотальный запрет самосовпадения: ни один из 16 контекстов не равен
       своему дуальному образу (∀ a, a.ortho ≠ a). -/
theorem observer_categorical_contravariant_duality :
    (∀ a ∈ allLatticeElems, ∀ b ∈ allLatticeElems,
      a.le b = b.ortho.le a.ortho) ∧
    (∀ a ∈ allLatticeElems, a.ortho.ortho = a) ∧
    (∀ a ∈ allLatticeElems, a.ortho ≠ a) := by
  decide

/-- 42 состояния 3-мерного ассоциаэдра K₅ (5 актов различения, C₅ = 42). -/
def k5States : List AssocTree := catalanTrees 4

/-- Все 84 направленных перехода Хассе в решётке Тамари K₅. -/
def k5Edges : List (AssocTree × AssocTree) :=
  k5States.flatMap fun u => (tamariStep u).map fun v => (u, v)

/-- Транзитивное замыкание эволюции на K₅ за ≤ 6 шагов. -/
def reachableFutureK5 (u : AssocTree) : List AssocTree :=
  let s1 := tamariStep u
  let s2 := s1.flatMap tamariStep
  let s3 := s2.flatMap tamariStep
  let s4 := s3.flatMap tamariStep
  let s5 := s4.flatMap tamariStep
  let s6 := s5.flatMap tamariStep
  (s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6).eraseDups

def pastOriginK5 : AssocTree :=
  .node pastOriginK4 .leaf

def futureSinkK5 : AssocTree :=
  .node .leaf futureSinkK4

/-- Теорема об эволюции и информационной цене на 3-мерном ассоциаэдре K₅:
    1) Число состояний K₅ равно C₅ = 42, число переходов = 84 (половина |PSL(2,7)|).
    2) Ацикличность догеометрического времени сохраняется на K₅:
       ни одно из 42 состояний не достижимо из самого себя (u ∉ Future(u)),
       а конечное будущее достижимо из начального прошлого за ≤ 6 шагов.
    3) Информационная цена памяти на K₅ ограничена снизу значением 12
       и достигает максимума 14 на крайних цепях прошлого и будущего. -/
theorem tamari_k5_evolution_and_memory_bounds :
    (k5States.length = 42) ∧
    (k5Edges.length = 84) ∧
    (∀ u ∈ k5States, u ∉ reachableFutureK5 u) ∧
    (futureSinkK5 ∈ reachableFutureK5 pastOriginK5) ∧
    (memoryCost pastOriginK5 = 14 ∧ memoryCost futureSinkK5 = 14) ∧
    (∀ t ∈ k5States, 12 ≤ memoryCost t ∧ memoryCost t ≤ 14) := by
  decide

end Level10_CategoricalObserverDuality
