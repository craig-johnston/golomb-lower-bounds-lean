import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6530 : Forces 15 137 11 [1,3,0,0,0,0,0,8,9,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c5245a9055344f34518828c2),(2,p 0x3a73165cb52452904d13cd24418820c2),(2,p 0x398c2a529244f3491c318818c2)] ?_
  decide +kernel

theorem step6531 : Forces 15 137 11 [1,3,10,0,0,0,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x1d398b3a62922d482a9a268a41852082902),(267,p 0x1d398b365a922d482a9a268a41852082902),(133,p 0x1d398b365a922d48269a268a41852082902),(267,p 0x1d398b325a922d48269a268a41852082902),(200,p 0x1d398b2e5a9229482689a58841842082102),(400,p 0xc63079a294a)] ?_
  decide +kernel

theorem step6532 : Forces 15 137 11 [1,3,0,10,0,0,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62922d482a9a2394834518828c2),(1,p 0x1d398b2e5a9229482689e314824418820c2)] ?_
  decide +kernel

theorem step15307 : Forces 15 137 12 [1,3,0,0,10,0,0,8,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step15308 : Forces 15 137 12 [1,3,11,0,10,0,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 10000 [(435,p 0xe9cc59d314916a4154c831468a41852082902),(435,p 0xe9cc5992d4916a4134c831468a41852082902),(434,p 0xe9cc5972d4914a41344731458841842082102)] ?_
  decide +kernel

theorem step15309 : Forces 15 137 12 [1,3,0,11,10,0,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a4154c8314398834518828c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step27127 : Forces 15 137 13 [1,3,0,0,10,11,0,8,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step34523 : Forces 15 137 14 [1,3,12,0,10,11,0,8,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34524 : Forces 15 137 14 [1,3,12,13,10,11,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step34525 : Forces 15 137 14 [1,3,12,0,10,11,13,8,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step34526 : Forces 15 137 14 [1,3,12,0,10,11,0,8,9,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34527 : Forces 15 137 14 [1,3,12,0,10,11,0,8,9,0,6,13,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a4911ce6162106)] ?_
  decide +kernel

theorem step27128 : Forces 15 137 13 [1,3,12,0,10,11,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34524⟩, True.intro⟩, True.intro⟩, step34525⟩, True.intro⟩, True.intro⟩, step34526⟩, True.intro⟩, step34527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27129 : Forces 15 137 13 [1,3,0,12,10,11,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a92730839439c834518828c2),(1,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step27130 : Forces 15 137 13 [1,3,0,0,10,11,12,8,9,0,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0xe9cc5992d4916a40d2c418820c2)] ?_
  decide +kernel

theorem step27131 : Forces 15 137 13 [1,3,0,0,10,11,0,8,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step27132 : Forces 15 137 13 [1,3,0,0,10,11,0,8,9,0,6,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step15310 : Forces 15 137 12 [1,3,0,0,10,11,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27128⟩, step27129⟩, True.intro⟩, True.intro⟩, step27130⟩, True.intro⟩, True.intro⟩, step27131⟩, True.intro⟩, step27132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15311 : Forces 15 137 12 [1,3,0,0,10,0,11,8,9,0,6,0,5,2] [] Required := by
  refine priced 10000 [(435,p 0xe9cc59d314916a40a51c992628f2c518828c2),(217,p 0x74e62cc96a48b520990628d2c518828c2),(218,p 0x74e62cc96a48b520990628d2c418820c2),(434,p 0x74e62cb96a48a52088e628b24418820c2)] ?_
  decide +kernel

theorem step15312 : Forces 15 137 12 [1,3,0,0,10,0,0,8,9,11,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step15313 : Forces 15 137 12 [1,3,0,0,10,0,0,8,9,0,6,11,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step6533 : Forces 15 137 11 [1,3,0,0,10,0,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15308⟩, step15309⟩, True.intro⟩, step15310⟩, step15311⟩, True.intro⟩, True.intro⟩, step15312⟩, True.intro⟩, step15313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15314 : Forces 15 137 12 [1,3,0,0,0,10,0,8,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step15315 : Forces 15 137 12 [1,3,11,0,0,10,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 10000 [(435,p 0xe9cc59d2d4916a41524e62268a41852082902),(435,p 0xe9cc59b2d4916a41324e62268a41852082902),(434,p 0xe9cc5972d4914a41320e61e58841842082102)] ?_
  decide +kernel

theorem step15316 : Forces 15 137 12 [1,3,0,11,0,10,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a41524e622394834518828c2),(1,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step27133 : Forces 15 137 13 [1,3,0,0,11,10,0,8,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step34528 : Forces 15 137 14 [1,3,12,0,11,10,0,8,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34529 : Forces 15 137 14 [1,3,12,13,11,10,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step34530 : Forces 15 137 14 [1,3,12,0,11,10,13,8,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step34531 : Forces 15 137 14 [1,3,12,0,11,10,0,8,9,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34532 : Forces 15 137 14 [1,3,12,0,11,10,0,8,9,0,6,13,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a4911ce6162106)] ?_
  decide +kernel

theorem step27134 : Forces 15 137 13 [1,3,12,0,11,10,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34529⟩, True.intro⟩, True.intro⟩, step34530⟩, True.intro⟩, True.intro⟩, step34531⟩, True.intro⟩, step34532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27135 : Forces 15 137 13 [1,3,0,12,11,10,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a92730839439c834518828c2),(1,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step27136 : Forces 15 137 13 [1,3,0,0,11,10,12,8,9,0,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0xe9cc5992d4916a40d2c418820c2)] ?_
  decide +kernel

theorem step27137 : Forces 15 137 13 [1,3,0,0,11,10,0,8,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step27138 : Forces 15 137 13 [1,3,0,0,11,10,0,8,9,0,6,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step15317 : Forces 15 137 12 [1,3,0,0,11,10,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27134⟩, step27135⟩, True.intro⟩, True.intro⟩, step27136⟩, True.intro⟩, True.intro⟩, step27137⟩, True.intro⟩, step27138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15318 : Forces 15 137 12 [1,3,0,0,0,10,11,8,9,0,6,0,5,2] [] Required := by
  refine priced 10004 [(286,p 0xe9cc59d314916a40b51c528c4cf34518828c2),(285,p 0x3a731664b5245a9044d24418820c2),(858,p 0x3a73165cb52452903cd24418820c2),(285,p 0x529418c6)] ?_
  decide +kernel

theorem step15319 : Forces 15 137 12 [1,3,0,0,0,10,0,8,9,11,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step15320 : Forces 15 137 12 [1,3,0,0,0,10,0,8,9,0,6,11,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step6534 : Forces 15 137 11 [1,3,0,0,0,10,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15315⟩, step15316⟩, step15317⟩, True.intro⟩, step15318⟩, True.intro⟩, True.intro⟩, step15319⟩, True.intro⟩, step15320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6535 : Forces 15 137 11 [1,3,0,0,0,0,10,8,9,0,6,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x1d398b3a62922d4816a3934cf2c518828c2),(175,p 0x1d398b325a922d4814a39344d2c518828c2),(527,p 0xe9cc5972d4914a4113cd24418820c2),(351,p 0xe9cc5972d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step6536 : Forces 15 137 11 [1,3,0,0,0,0,0,8,9,10,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0xe9cc58e62873125d54cf34618830c2),(91,p 0xe9cc58e62863125d34cf34618830c2),(91,p 0xe9cc58e628631255344f34518828c2),(363,p 0x74e62c73144d344d2c518828c2),(91,p 0x3a73164d13cd24418820c2),(273,p 0x3a73164d13cb24418820c2),(91,p 0x3a73164d13cb24318818c2),(91,p 0x318c)] ?_
  decide +kernel

theorem step6537 : Forces 15 137 11 [1,3,0,0,0,0,0,8,9,0,6,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step2667 : Forces 15 137 10 [1,3,0,0,0,0,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6531⟩, step6532⟩, step6533⟩, step6534⟩, step6535⟩, True.intro⟩, True.intro⟩, step6536⟩, True.intro⟩, step6537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2668 : Forces 15 137 10 [1,3,0,0,0,0,0,8,0,9,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a7316398a2e5a5055344d2c518828c2)] ?_
  decide +kernel

theorem step2669 : Forces 15 137 10 [1,3,0,0,0,0,0,8,0,0,6,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xeb25a5055344f34518828c2),(2,p 0xbae52504d13cd24418820c2),(2,p 0xaaa4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step2670 : Forces 15 137 10 [1,3,0,0,0,0,0,0,8,0,6,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x74e62ce98a49755344f34518828c2),(2,p 0x74e62cb96a4954d13cd24418820c2),(2,p 0xe630a94a49344f3491c318818c2)] ?_
  decide +kernel

theorem step6538 : Forces 15 137 11 [1,3,9,0,0,0,0,0,8,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa9a278c41852082902),(2,p 0x3a73165cb524aa689e68841842082102),(2,p 0x731854a5249a279a2108)] ?_
  decide +kernel

theorem step6539 : Forces 15 137 11 [1,3,9,10,0,0,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62925d54d11ca40c51852882942),(1,p 0x3a73165cb524aa689e3148)] ?_
  decide +kernel

theorem step6540 : Forces 15 137 11 [1,3,9,0,10,0,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x1d398b3a72925d54c931478c41862083102),(2,p 0x1d398b2e5a925533c731458a41842082102),(1,p 0x18c60a52889e318c),(1,p 0xa52889e318c),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step15321 : Forces 15 137 12 [1,3,9,0,0,10,0,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e62278c41852082902),(2,p 0x1d398b2e5a9255320e61e68841842082102),(2,p 0x398c2a52924d11ce61a2108)] ?_
  decide +kernel

theorem step15322 : Forces 15 137 12 [1,3,9,11,0,10,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492ea9273111ca40c51852882942),(1,p 0x1d398b2e5a9255320e61e3148)] ?_
  decide +kernel

theorem step15323 : Forces 15 137 12 [1,3,9,0,11,10,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9cc59d39492ea92730939478c41862083102),(555,p 0x74e62cb96a49344739858841842082102),(556,p 0x294a2239ce),(1666,p 0x2239ce)] ?_
  decide +kernel

theorem step15324 : Forces 15 137 12 [1,3,9,0,0,10,11,0,8,0,6,0,5,2] [] Required := by
  refine priced 10004 [(313,p 0xe9cc59d39492e5a0e29062678c41862083102),(156,p 0xe9cc59d31492e520e25062278c41862083102),(781,p 0xe9cc5972d49264a0e21061e58841842082102),(469,p 0x14a508420294a)] ?_
  decide +kernel

theorem step15325 : Forces 15 137 12 [1,3,9,0,0,10,0,11,8,0,6,0,5,2] [] Required := by
  refine priced 10003 [(143,p 0xe9cc59d394918a41728e62678c41862083102),(428,p 0xe9cc5992d4916a41320e61e68a41852082902),(858,p 0xe9cc5972d4914a41320e61e58841842082102),(428,p 0x14a50739c294a),(714,p 0x294a)] ?_
  decide +kernel

theorem step15326 : Forces 15 137 12 [1,3,9,0,0,10,0,0,8,11,6,0,5,2] [] Required := by
  refine priced 10001 [(227,p 0xe9cc58e62873126572ce62678c41862083102),(455,p 0xe9cc58e62873125d724e62278c41862083102),(227,p 0x74e62c63145d320e61e58841842082102)] ?_
  decide +kernel

theorem step15327 : Forces 15 137 12 [1,3,9,0,0,10,0,0,8,0,6,11,5,2] [] Required := by
  refine priced 10001 [(98,p 0x3a72925d728e62678e41862083102),(20,p 0x3a72925d524e62678e41862083102),(98,p 0x3a6a925d524e62678e41862083102),(19,p 0x3a6a925d524e62268c41862083102),(196,p 0x3a5a925d524e62268c41852082902),(157,p 0x3a5a9255524e62268c41852082902),(373,p 0x2e5a9255320e61e58a41842082102),(490,p 0xb94a4934473986922106),(157,p 0x529444739c294a)] ?_
  decide +kernel

theorem step6541 : Forces 15 137 11 [1,3,9,0,0,10,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15322⟩, step15323⟩, True.intro⟩, step15324⟩, step15325⟩, True.intro⟩, step15326⟩, True.intro⟩, step15327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6542 : Forces 15 137 11 [1,3,9,0,0,0,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b2e5a924c941c79e58841842082102),(1666,p 0x14a5084206962108),(1667,p 0x529421081a294a)] ?_
  decide +kernel

theorem step6543 : Forces 15 137 11 [1,3,9,0,0,0,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(714,p 0x1d398b365a922d482a9a268a41852082902),(715,p 0x1d398b2e5a9229482679a58841842082102),(714,p 0x79a294a),(714,p 0x1a294a)] ?_
  decide +kernel

theorem step6544 : Forces 15 137 11 [1,3,9,0,0,0,0,0,8,10,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63089e6962108)] ?_
  decide +kernel

theorem step6545 : Forces 15 137 11 [1,3,9,0,0,0,0,0,8,0,6,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x89e6962108)] ?_
  decide +kernel

theorem step2671 : Forces 15 137 10 [1,3,9,0,0,0,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6539⟩, step6540⟩, step6541⟩, step6542⟩, step6543⟩, True.intro⟩, step6544⟩, True.intro⟩, step6545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2672 : Forces 15 137 10 [1,3,0,9,0,0,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a731674c524baa9a2394834518828c2),(1,p 0x3a73165cb524aa689e314824418820c2)] ?_
  decide +kernel

end Pure15L137
