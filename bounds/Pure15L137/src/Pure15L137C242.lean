import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6554 : Forces 15 137 11 [1,3,0,0,0,9,0,0,8,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa49cc44f34518828c2),(2,p 0x3a73165cb524aa641cc3cd24418820c2),(2,p 0x731854a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step15356 : Forces 15 137 12 [1,3,10,0,0,9,0,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e62278c41852082902),(2,p 0x1d398b2e5a9255320e61e68841842082102),(2,p 0x398c2a52924d11ce61a2108)] ?_
  decide +kernel

theorem step15357 : Forces 15 137 12 [1,3,10,11,0,9,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492ea9273111ca40c51852882942),(1,p 0x1d398b2e5a9255320e61e3148)] ?_
  decide +kernel

theorem step27193 : Forces 15 137 13 [1,3,10,0,11,9,0,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step27194 : Forces 15 137 13 [1,3,10,12,11,9,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step27195 : Forces 15 137 13 [1,3,10,0,11,9,12,0,8,0,6,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x74e62ce9ca4972d0712830941478c41862083102),(555,p 0x3a73165cb524992838841858841842082102),(556,p 0x4210)] ?_
  decide +kernel

theorem step27196 : Forces 15 137 13 [1,3,10,0,11,9,0,12,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step27197 : Forces 15 137 13 [1,3,10,0,11,9,0,0,8,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step27198 : Forces 15 137 13 [1,3,10,0,11,9,0,0,8,0,6,12,5,2] [] Required := by
  refine priced 3 [(1,p 0x2e52924d11ce6162106)] ?_
  decide +kernel

theorem step15358 : Forces 15 137 12 [1,3,10,0,11,9,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27194⟩, True.intro⟩, True.intro⟩, step27195⟩, step27196⟩, True.intro⟩, step27197⟩, True.intro⟩, step27198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15359 : Forces 15 137 12 [1,3,10,0,0,9,11,0,8,0,6,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0xe9cc59d39492e5a0e29062678e41862083102),(238,p 0xe9cc59d39492e5a0e29062678c41862083102),(714,p 0xe9cc5972d49264a0e21061e58841842082102),(239,p 0x8420294a)] ?_
  decide +kernel

theorem step27199 : Forces 15 137 13 [1,3,10,0,0,9,0,11,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27200 : Forces 15 137 13 [1,3,10,12,0,9,0,11,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a9273111ca40c51852882942),(1,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step40203 : Forces 15 137 16 [1,3,10,0,12,9,0,11,8,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step40204 : Forces 15 137 16 [1,3,10,15,12,9,0,11,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62ce9ca48b520b94730939439c8),(91,p 0x74e62ce98a48b520b92730939439c8),(91,p 0x74e62ce98a48b520a92730839439c8),(363,p 0x3a731674b5245a904c939841ca),(91,p 0x3a73165cb52452904c839839ca),(364,p 0x1d398b2e5a924c839839ca)] ?_
  decide +kernel

theorem step41950 : Forces 15 137 17 [1,3,10,0,12,9,15,11,8,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41951 : Forces 15 137 17 [1,3,10,16,12,9,15,11,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step41952 : Forces 15 137 17 [1,3,10,0,12,9,15,11,8,16,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step41953 : Forces 15 137 17 [1,3,10,0,12,9,15,11,8,0,6,16,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step40205 : Forces 15 137 16 [1,3,10,0,12,9,15,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41952⟩, True.intro⟩, step41953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40206 : Forces 15 137 16 [1,3,10,0,12,9,0,11,8,15,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step40207 : Forces 15 137 16 [1,3,10,0,12,9,0,11,8,0,6,15,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step38233 : Forces 15 137 15 [1,3,10,0,12,9,0,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step40203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40204⟩, True.intro⟩, True.intro⟩, step40205⟩, True.intro⟩, True.intro⟩, step40206⟩, True.intro⟩, step40207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34598 : Forces 15 137 14 [1,3,10,0,12,9,0,11,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38233
  decide +kernel

theorem step27201 : Forces 15 137 13 [1,3,10,0,12,9,0,11,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step34598
  decide +kernel

theorem step27202 : Forces 15 137 13 [1,3,10,0,0,9,12,11,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step27203 : Forces 15 137 13 [1,3,10,0,0,9,0,11,8,12,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a7316398a18c49524e62268a41852082902),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step27204 : Forces 15 137 13 [1,3,10,0,0,9,0,11,8,0,6,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step15360 : Forces 15 137 12 [1,3,10,0,0,9,0,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27200⟩, step27201⟩, True.intro⟩, step27202⟩, True.intro⟩, True.intro⟩, step27203⟩, True.intro⟩, step27204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15361 : Forces 15 137 12 [1,3,10,0,0,9,0,0,8,11,6,0,5,2] [] Required := by
  refine priced 10001 [(227,p 0xe9cc58e62873126572ce62678c41862083102),(455,p 0xe9cc58e62873125d724e62278c41862083102),(227,p 0x74e62c63145d320e61e58841842082102)] ?_
  decide +kernel

theorem step15362 : Forces 15 137 12 [1,3,10,0,0,9,0,0,8,0,6,11,5,2] [] Required := by
  refine priced 10003 [(37,p 0x3a62925d524e62278c41862083102),(593,p 0x3a62925d524e62278c41852082902),(36,p 0x3a62925d524e62268c41852082902),(13,p 0x365a925d524e62268c41852082902),(73,p 0x2e5a9255320e61e68a41842082102),(131,p 0x2e5a9255320e61e68841842082102),(74,p 0x2e5a924d320e61e58841842082102),(122,p 0x2e52924d11ce61a48841842082102),(352,p 0x2a52924d11ce61a2108),(24,p 0x52944c739c294a),(148,p 0x529444739c294a)] ?_
  decide +kernel

theorem step6555 : Forces 15 137 11 [1,3,10,0,0,9,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15357⟩, step15358⟩, True.intro⟩, step15359⟩, step15360⟩, True.intro⟩, step15361⟩, True.intro⟩, step15362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6556 : Forces 15 137 11 [1,3,0,10,0,9,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62925d524e622394834518828c2),(1,p 0x1d398b2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step15363 : Forces 15 137 12 [1,3,0,0,10,9,0,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step27205 : Forces 15 137 13 [1,3,11,0,10,9,0,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step27206 : Forces 15 137 13 [1,3,11,12,10,9,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step34599 : Forces 15 137 14 [1,3,11,0,10,9,12,0,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34600 : Forces 15 137 14 [1,3,11,13,10,9,12,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step34601 : Forces 15 137 14 [1,3,11,0,10,9,12,13,8,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step34602 : Forces 15 137 14 [1,3,11,0,10,9,12,0,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34603 : Forces 15 137 14 [1,3,11,0,10,9,12,0,8,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step27207 : Forces 15 137 13 [1,3,11,0,10,9,12,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34601⟩, True.intro⟩, step34602⟩, True.intro⟩, step34603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34604 : Forces 15 137 14 [1,3,11,0,10,9,0,12,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34605 : Forces 15 137 14 [1,3,11,13,10,9,0,12,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41954 : Forces 15 137 17 [1,3,11,0,10,9,13,12,8,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41955 : Forces 15 137 17 [1,3,11,16,10,9,13,12,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e),(2,p 0x3a73165cb5245290),(2,p 0x398c2a5292)] ?_
  decide +kernel

theorem step41956 : Forces 15 137 17 [1,3,11,0,10,9,13,12,8,16,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step41957 : Forces 15 137 17 [1,3,11,0,10,9,13,12,8,0,6,16,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step40208 : Forces 15 137 16 [1,3,11,0,10,9,13,12,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41956⟩, True.intro⟩, step41957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38234 : Forces 15 137 15 [1,3,11,0,10,9,13,12,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40208
  decide +kernel

theorem step34606 : Forces 15 137 14 [1,3,11,0,10,9,13,12,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38234
  decide +kernel

theorem step34607 : Forces 15 137 14 [1,3,11,0,10,9,0,12,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34608 : Forces 15 137 14 [1,3,11,0,10,9,0,12,8,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step27208 : Forces 15 137 13 [1,3,11,0,10,9,0,12,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34605⟩, True.intro⟩, True.intro⟩, step34606⟩, True.intro⟩, True.intro⟩, step34607⟩, True.intro⟩, step34608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27209 : Forces 15 137 13 [1,3,11,0,10,9,0,0,8,12,6,0,5,2] [] Required := by
  refine priced 10000 [(345,p 0x74e62c7314398932b94730939478c41862083102),(172,p 0x74e62c731439892ea92730839478c41852082902),(173,p 0x74e62c731431892ea92730839478c41852082902),(172,p 0x74e62c731431892ea92730839468c41852082902)] ?_
  decide +kernel

theorem step27210 : Forces 15 137 13 [1,3,11,0,10,9,0,0,8,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step15364 : Forces 15 137 12 [1,3,11,0,10,9,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27206⟩, True.intro⟩, True.intro⟩, step27207⟩, step27208⟩, True.intro⟩, step27209⟩, True.intro⟩, step27210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15365 : Forces 15 137 12 [1,3,0,11,10,9,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492ea92730839439c834518828c2),(1,p 0x74e62cb96a4954c839839ca24418820c2)] ?_
  decide +kernel

theorem step27211 : Forces 15 137 13 [1,3,0,0,10,9,11,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34609 : Forces 15 137 14 [1,3,12,0,10,9,11,0,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34610 : Forces 15 137 14 [1,3,12,13,10,9,11,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step38235 : Forces 15 137 15 [1,3,12,0,10,9,11,13,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38236 : Forces 15 137 15 [1,3,12,14,10,9,11,13,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step38237 : Forces 15 137 15 [1,3,12,0,10,9,11,13,8,14,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step38238 : Forces 15 137 15 [1,3,12,0,10,9,11,13,8,0,6,14,5,2] [] Required := by
  refine collision 7 9 11 14 21 ?_
  decide +kernel

theorem step34611 : Forces 15 137 14 [1,3,12,0,10,9,11,13,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38237⟩, True.intro⟩, step38238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34612 : Forces 15 137 14 [1,3,12,0,10,9,11,0,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34613 : Forces 15 137 14 [1,3,12,0,10,9,11,0,8,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step27212 : Forces 15 137 13 [1,3,12,0,10,9,11,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34611⟩, True.intro⟩, step34612⟩, True.intro⟩, step34613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27213 : Forces 15 137 13 [1,3,0,12,10,9,11,0,8,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step27214 : Forces 15 137 13 [1,3,0,0,10,9,11,12,8,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step27215 : Forces 15 137 13 [1,3,0,0,10,9,11,0,8,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step27216 : Forces 15 137 13 [1,3,0,0,10,9,11,0,8,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step15366 : Forces 15 137 12 [1,3,0,0,10,9,11,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27212⟩, step27213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27214⟩, True.intro⟩, step27215⟩, True.intro⟩, step27216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15367 : Forces 15 137 12 [1,3,0,0,10,9,0,11,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step15368 : Forces 15 137 12 [1,3,0,0,10,9,0,0,8,11,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step15369 : Forces 15 137 12 [1,3,0,0,10,9,0,0,8,0,6,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x1729492688e730b1c318818c2)] ?_
  decide +kernel

theorem step6557 : Forces 15 137 11 [1,3,0,0,10,9,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15364⟩, step15365⟩, True.intro⟩, True.intro⟩, step15366⟩, step15367⟩, True.intro⟩, step15368⟩, True.intro⟩, step15369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15370 : Forces 15 137 12 [1,3,0,0,0,9,10,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step15371 : Forces 15 137 12 [1,3,11,0,0,9,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0xe9cc59d39492e5a0e29062678e41862083102),(238,p 0xe9cc59d39492e5a0e29062678c41862083102),(714,p 0xe9cc5972d49264a0e21061e58841842082102),(239,p 0x8420294a)] ?_
  decide +kernel

theorem step15372 : Forces 15 137 12 [1,3,0,11,0,9,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e250622394834518828c2),(1,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step27217 : Forces 15 137 13 [1,3,0,0,11,9,10,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34614 : Forces 15 137 14 [1,3,12,0,11,9,10,0,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34615 : Forces 15 137 14 [1,3,12,13,11,9,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step38239 : Forces 15 137 15 [1,3,12,0,11,9,10,13,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38240 : Forces 15 137 15 [1,3,12,14,11,9,10,13,8,0,6,0,5,2] [] Required := by
  refine collision 1 5 5 9 40 ?_
  decide +kernel

theorem step38241 : Forces 15 137 15 [1,3,12,0,11,9,10,13,8,14,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step38242 : Forces 15 137 15 [1,3,12,0,11,9,10,13,8,0,6,14,5,2] [] Required := by
  refine collision 7 9 11 14 21 ?_
  decide +kernel

theorem step34616 : Forces 15 137 14 [1,3,12,0,11,9,10,13,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38241⟩, True.intro⟩, step38242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34617 : Forces 15 137 14 [1,3,12,0,11,9,10,0,8,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34618 : Forces 15 137 14 [1,3,12,0,11,9,10,0,8,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step27218 : Forces 15 137 13 [1,3,12,0,11,9,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34616⟩, True.intro⟩, step34617⟩, True.intro⟩, step34618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27219 : Forces 15 137 13 [1,3,0,12,11,9,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step27220 : Forces 15 137 13 [1,3,0,0,11,9,10,12,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step27221 : Forces 15 137 13 [1,3,0,0,11,9,10,0,8,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step27222 : Forces 15 137 13 [1,3,0,0,11,9,10,0,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step15373 : Forces 15 137 12 [1,3,0,0,11,9,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27218⟩, step27219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27220⟩, True.intro⟩, step27221⟩, True.intro⟩, step27222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15374 : Forces 15 137 12 [1,3,0,0,0,9,10,11,8,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step15375 : Forces 15 137 12 [1,3,0,0,0,9,10,0,8,11,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step15376 : Forces 15 137 12 [1,3,0,0,0,9,10,0,8,0,6,11,5,2] [] Required := by
  refine priced 10001 [(94,p 0x3a62925ca41c4a0c44f34518828c2),(283,p 0x3a629254941c4a0c3cd24418820c2),(95,p 0x3a629254941c420c3cd24418820c2),(1037,p 0x2e5a9254941c420c3cd24418820c2),(95,p 0x172d4926420e3cb24418820c2)] ?_
  decide +kernel

theorem step6558 : Forces 15 137 11 [1,3,0,0,0,9,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15371⟩, step15372⟩, step15373⟩, True.intro⟩, True.intro⟩, step15374⟩, True.intro⟩, step15375⟩, True.intro⟩, step15376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15377 : Forces 15 137 12 [1,3,0,0,0,9,0,10,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step27223 : Forces 15 137 13 [1,3,11,0,0,9,0,10,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27224 : Forces 15 137 13 [1,3,11,12,0,9,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a9273111ca40c51852882942),(1,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step34619 : Forces 15 137 14 [1,3,11,0,12,9,0,10,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34620 : Forces 15 137 14 [1,3,11,13,12,9,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41958 : Forces 15 137 17 [1,3,11,0,12,9,13,10,8,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41959 : Forces 15 137 17 [1,3,11,16,12,9,13,10,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step41960 : Forces 15 137 17 [1,3,11,0,12,9,13,10,8,16,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step41961 : Forces 15 137 17 [1,3,11,0,12,9,13,10,8,0,6,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step40209 : Forces 15 137 16 [1,3,11,0,12,9,13,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41960⟩, True.intro⟩, step41961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38243 : Forces 15 137 15 [1,3,11,0,12,9,13,10,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40209
  decide +kernel

theorem step34621 : Forces 15 137 14 [1,3,11,0,12,9,13,10,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38243
  decide +kernel

theorem step34622 : Forces 15 137 14 [1,3,11,0,12,9,0,10,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step34623 : Forces 15 137 14 [1,3,11,0,12,9,0,10,8,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step27225 : Forces 15 137 13 [1,3,11,0,12,9,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34620⟩, True.intro⟩, True.intro⟩, step34621⟩, True.intro⟩, True.intro⟩, step34622⟩, True.intro⟩, step34623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27226 : Forces 15 137 13 [1,3,11,0,0,9,12,10,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step27227 : Forces 15 137 13 [1,3,11,0,0,9,0,10,8,12,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step27228 : Forces 15 137 13 [1,3,11,0,0,9,0,10,8,0,6,12,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step15378 : Forces 15 137 12 [1,3,11,0,0,9,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27224⟩, step27225⟩, True.intro⟩, step27226⟩, True.intro⟩, True.intro⟩, step27227⟩, True.intro⟩, step27228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15379 : Forces 15 137 12 [1,3,0,11,0,9,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a41524e622394834518828c2),(1,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step27229 : Forces 15 137 13 [1,3,0,0,11,9,0,10,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step34624 : Forces 15 137 14 [1,3,12,0,11,9,0,10,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34625 : Forces 15 137 14 [1,3,12,13,11,9,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step38244 : Forces 15 137 15 [1,3,12,0,11,9,13,10,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38245 : Forces 15 137 15 [1,3,12,14,11,9,13,10,8,0,6,0,5,2] [] Required := by
  refine collision 1 5 5 9 40 ?_
  decide +kernel

theorem step38246 : Forces 15 137 15 [1,3,12,0,11,9,13,10,8,14,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step38247 : Forces 15 137 15 [1,3,12,0,11,9,13,10,8,0,6,14,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step34626 : Forces 15 137 14 [1,3,12,0,11,9,13,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38246⟩, True.intro⟩, step38247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34627 : Forces 15 137 14 [1,3,12,0,11,9,0,10,8,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34628 : Forces 15 137 14 [1,3,12,0,11,9,0,10,8,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step27230 : Forces 15 137 13 [1,3,12,0,11,9,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34625⟩, True.intro⟩, True.intro⟩, step34626⟩, True.intro⟩, True.intro⟩, step34627⟩, True.intro⟩, step34628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27231 : Forces 15 137 13 [1,3,0,12,11,9,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a92730839439c834518828c2),(1,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step34629 : Forces 15 137 14 [1,3,0,0,11,9,12,10,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step38248 : Forces 15 137 15 [1,3,13,0,11,9,12,10,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38249 : Forces 15 137 15 [1,3,13,14,11,9,12,10,8,0,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step38250 : Forces 15 137 15 [1,3,13,0,11,9,12,10,8,14,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step38251 : Forces 15 137 15 [1,3,13,0,11,9,12,10,8,0,6,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step34630 : Forces 15 137 14 [1,3,13,0,11,9,12,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38250⟩, True.intro⟩, step38251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34631 : Forces 15 137 14 [1,3,0,13,11,9,12,10,8,0,6,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step34632 : Forces 15 137 14 [1,3,0,0,11,9,12,10,8,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step34633 : Forces 15 137 14 [1,3,0,0,11,9,12,10,8,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step27232 : Forces 15 137 13 [1,3,0,0,11,9,12,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34630⟩, step34631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34632⟩, True.intro⟩, step34633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27233 : Forces 15 137 13 [1,3,0,0,11,9,0,10,8,12,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step27234 : Forces 15 137 13 [1,3,0,0,11,9,0,10,8,0,6,12,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step15380 : Forces 15 137 12 [1,3,0,0,11,9,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27230⟩, step27231⟩, True.intro⟩, True.intro⟩, step27232⟩, True.intro⟩, True.intro⟩, step27233⟩, True.intro⟩, step27234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15381 : Forces 15 137 12 [1,3,0,0,0,9,11,10,8,0,6,0,5,2] [] Required := by
  refine priced 10004 [(286,p 0xe9cc59d314916a40b51c528c4cf34518828c2),(285,p 0x3a731664b5245a9044d24418820c2),(858,p 0x3a73165cb52452903cd24418820c2),(285,p 0x529418c6)] ?_
  decide +kernel

theorem step15382 : Forces 15 137 12 [1,3,0,0,0,9,0,10,8,11,6,0,5,2] [] Required := by
  refine priced 14 [(1,p 0xe9cc58e628731231882e59cc4cf34618830c2)] ?_
  decide +kernel

theorem step15383 : Forces 15 137 12 [1,3,0,0,0,9,0,10,8,0,6,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step6559 : Forces 15 137 11 [1,3,0,0,0,9,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15378⟩, step15379⟩, step15380⟩, True.intro⟩, step15381⟩, True.intro⟩, True.intro⟩, step15382⟩, True.intro⟩, step15383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6560 : Forces 15 137 11 [1,3,0,0,0,9,0,0,8,10,6,0,5,2] [] Required := by
  refine priced 73 [(3,p 0x1d398b1cc50e624cae59cc44f34618830c2),(3,p 0x1d398b1cc50c624baa49cc44f34518828c2),(1,p 0x74c62c89e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step6561 : Forces 15 137 11 [1,3,0,0,0,9,0,0,8,0,6,10,5,2] [] Required := by
  refine priced 3 [(1,p 0x5ca5249a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step2674 : Forces 15 137 10 [1,3,0,0,0,9,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6555⟩, step6556⟩, step6557⟩, True.intro⟩, step6558⟩, step6559⟩, True.intro⟩, step6560⟩, True.intro⟩, step6561⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
