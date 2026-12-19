import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6482 : Forces 15 137 11 [1,3,0,0,0,8,0,0,9,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa49cc44f34518828c2),(2,p 0x3a73165cb524aa641cc3cd24418820c2),(2,p 0x731854a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step15167 : Forces 15 137 12 [1,3,10,0,0,8,0,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e62278c41852082902),(2,p 0x1d398b2e5a9255320e61e68841842082102),(2,p 0x398c2a52924d11ce61a2108)] ?_
  decide +kernel

theorem step15168 : Forces 15 137 12 [1,3,10,11,0,8,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492ea9273111ca40c51852882942),(1,p 0x1d398b2e5a9255320e61e3148)] ?_
  decide +kernel

theorem step26935 : Forces 15 137 13 [1,3,10,0,11,8,0,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step26936 : Forces 15 137 13 [1,3,10,12,11,8,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step40167 : Forces 15 137 16 [1,3,10,0,11,8,12,0,9,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step40168 : Forces 15 137 16 [1,3,10,15,11,8,12,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step41886 : Forces 15 137 17 [1,3,10,0,11,8,12,15,9,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41887 : Forces 15 137 17 [1,3,10,16,11,8,12,15,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 27 ?_
  decide +kernel

theorem step41888 : Forces 15 137 17 [1,3,10,0,11,8,12,15,9,16,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step41889 : Forces 15 137 17 [1,3,10,0,11,8,12,15,9,0,6,16,5,2] [] Required := by
  refine collision 6 8 10 13 27 ?_
  decide +kernel

theorem step40169 : Forces 15 137 16 [1,3,10,0,11,8,12,15,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41888⟩, True.intro⟩, step41889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40170 : Forces 15 137 16 [1,3,10,0,11,8,12,0,9,15,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc4972d0712830941478c41862083102),(1,p 0xc6304210)] ?_
  decide +kernel

theorem step40171 : Forces 15 137 16 [1,3,10,0,11,8,12,0,9,0,6,15,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step38145 : Forces 15 137 15 [1,3,10,0,11,8,12,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step40167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40169⟩, True.intro⟩, step40170⟩, True.intro⟩, step40171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34338 : Forces 15 137 14 [1,3,10,0,11,8,12,0,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38145
  decide +kernel

theorem step26937 : Forces 15 137 13 [1,3,10,0,11,8,12,0,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step34338
  decide +kernel

theorem step40172 : Forces 15 137 16 [1,3,10,0,11,8,0,12,9,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step40173 : Forces 15 137 16 [1,3,10,15,11,8,0,12,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41890 : Forces 15 137 17 [1,3,10,0,11,8,15,12,9,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41891 : Forces 15 137 17 [1,3,10,16,11,8,15,12,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 27 ?_
  decide +kernel

theorem step42427 : Forces 15 137 18 [1,3,10,0,11,8,15,12,9,16,6,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42428 : Forces 15 137 18 [1,3,10,17,11,8,15,12,9,16,6,0,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step42429 : Forces 15 137 18 [1,3,10,0,11,8,15,12,9,16,6,17,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step41892 : Forces 15 137 17 [1,3,10,0,11,8,15,12,9,16,6,0,5,2] [] Required := by
  refine splitGap ?_ step42427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41893 : Forces 15 137 17 [1,3,10,0,11,8,15,12,9,0,6,16,5,2] [] Required := by
  refine collision 5 7 11 14 23 ?_
  decide +kernel

theorem step40174 : Forces 15 137 16 [1,3,10,0,11,8,15,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41892⟩, True.intro⟩, step41893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40175 : Forces 15 137 16 [1,3,10,0,11,8,0,12,9,15,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step40176 : Forces 15 137 16 [1,3,10,0,11,8,0,12,9,0,6,15,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step38146 : Forces 15 137 15 [1,3,10,0,11,8,0,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step40172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40173⟩, True.intro⟩, True.intro⟩, step40174⟩, True.intro⟩, True.intro⟩, step40175⟩, True.intro⟩, step40176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34339 : Forces 15 137 14 [1,3,10,0,11,8,0,12,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38146
  decide +kernel

theorem step26938 : Forces 15 137 13 [1,3,10,0,11,8,0,12,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step34339
  decide +kernel

theorem step26939 : Forces 15 137 13 [1,3,10,0,11,8,0,0,9,12,6,0,5,2] [] Required := by
  refine priced 10000 [(345,p 0x74e62c7314398932b94730939478c41862083102),(172,p 0x74e62c731439892ea92730839478c41852082902),(173,p 0x74e62c731431892ea92730839478c41852082902),(172,p 0x74e62c731431892ea92730839468c41852082902)] ?_
  decide +kernel

theorem step26940 : Forces 15 137 13 [1,3,10,0,11,8,0,0,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step15169 : Forces 15 137 12 [1,3,10,0,11,8,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26936⟩, True.intro⟩, True.intro⟩, step26937⟩, step26938⟩, True.intro⟩, step26939⟩, True.intro⟩, step26940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26941 : Forces 15 137 13 [1,3,10,0,0,8,11,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e25062278c41852082902),(2,p 0xe9cc5972d492a4a0e21061e68841842082102),(2,p 0xe630a94a49321071a2108)] ?_
  decide +kernel

theorem step26942 : Forces 15 137 13 [1,3,10,12,0,8,11,0,9,0,6,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x74e62ce9ca4972d071483131ca40e51872883942),(1087,p 0xe9cc5972d492a4a0e21061e3148),(218,p 0x74c62cb96a49321071e2948)] ?_
  decide +kernel

theorem step40177 : Forces 15 137 16 [1,3,10,0,12,8,11,0,9,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step40178 : Forces 15 137 16 [1,3,10,15,12,8,11,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step41894 : Forces 15 137 17 [1,3,10,0,12,8,11,15,9,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41895 : Forces 15 137 17 [1,3,10,16,12,8,11,15,9,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step41896 : Forces 15 137 17 [1,3,10,0,12,8,11,15,9,16,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step41897 : Forces 15 137 17 [1,3,10,0,12,8,11,15,9,0,6,16,5,2] [] Required := by
  refine priced 10001 [(357,p 0x1d314916a40a51c78c41862083102),(1072,p 0x5cb52458841842082102)] ?_
  decide +kernel

theorem step40179 : Forces 15 137 16 [1,3,10,0,12,8,11,15,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41896⟩, True.intro⟩, step41897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40180 : Forces 15 137 16 [1,3,10,0,12,8,11,0,9,15,6,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0x3a7316398a1cc4972d0712830941478c41862083102),(323,p 0xe9cc58c628992838841858841842082102)] ?_
  decide +kernel

theorem step40181 : Forces 15 137 16 [1,3,10,0,12,8,11,0,9,0,6,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step38147 : Forces 15 137 15 [1,3,10,0,12,8,11,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step40177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40179⟩, True.intro⟩, step40180⟩, True.intro⟩, step40181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34340 : Forces 15 137 14 [1,3,10,0,12,8,11,0,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38147
  decide +kernel

theorem step26943 : Forces 15 137 13 [1,3,10,0,12,8,11,0,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step34340
  decide +kernel

theorem step26944 : Forces 15 137 13 [1,3,10,0,0,8,11,12,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b2e5a9229481e68841842082102),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step26945 : Forces 15 137 13 [1,3,10,0,0,8,11,0,9,12,6,0,5,2] [] Required := by
  refine priced 10002 [(472,p 0x74e62c731439892e5a0e29062678c41862083102),(94,p 0x74e62c731439892e520e29062278c41862083102),(189,p 0x3a7316358a2a4a0e21061e68841842082102),(94,p 0x1d398b2a4a0e21061e68841842082102),(189,p 0x1d398b2a4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step26946 : Forces 15 137 13 [1,3,10,0,0,8,11,0,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step15170 : Forces 15 137 12 [1,3,10,0,0,8,11,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26942⟩, step26943⟩, True.intro⟩, True.intro⟩, step26944⟩, True.intro⟩, step26945⟩, True.intro⟩, step26946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26947 : Forces 15 137 13 [1,3,10,0,0,8,0,11,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step26948 : Forces 15 137 13 [1,3,10,12,0,8,0,11,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a9273111ca40c51852882942),(1,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step26949 : Forces 15 137 13 [1,3,10,0,12,8,0,11,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step26950 : Forces 15 137 13 [1,3,10,0,0,8,12,11,9,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step26951 : Forces 15 137 13 [1,3,10,0,0,8,0,11,9,12,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a7316398a18c49524e62268a41852082902),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step26952 : Forces 15 137 13 [1,3,10,0,0,8,0,11,9,0,6,12,5,2] [] Required := by
  refine priced 10000 [(1304,p 0x172d4914a41320e61e68841842082102),(435,p 0x2e52924473986922106),(435,p 0xb94a48739c6922106),(435,p 0x2a52921ce71a2108)] ?_
  decide +kernel

theorem step15171 : Forces 15 137 12 [1,3,10,0,0,8,0,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26948⟩, step26949⟩, True.intro⟩, step26950⟩, True.intro⟩, True.intro⟩, step26951⟩, True.intro⟩, step26952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15172 : Forces 15 137 12 [1,3,10,0,0,8,0,0,9,11,6,0,5,2] [] Required := by
  refine priced 10001 [(227,p 0xe9cc58e62873126572ce62678c41862083102),(455,p 0xe9cc58e62873125d724e62278c41862083102),(227,p 0x74e62c63145d320e61e58841842082102)] ?_
  decide +kernel

theorem step15173 : Forces 15 137 12 [1,3,10,0,0,8,0,0,9,0,6,11,5,2] [] Required := by
  refine priced 10003 [(37,p 0x3a62925d524e62278c41862083102),(593,p 0x3a62925d524e62278c41852082902),(36,p 0x3a62925d524e62268c41852082902),(13,p 0x365a925d524e62268c41852082902),(73,p 0x2e5a9255320e61e68a41842082102),(131,p 0x2e5a9255320e61e68841842082102),(74,p 0x2e5a924d320e61e58841842082102),(122,p 0x2e52924d11ce61a48841842082102),(352,p 0x2a52924d11ce61a2108),(24,p 0x52944c739c294a),(148,p 0x529444739c294a)] ?_
  decide +kernel

theorem step6483 : Forces 15 137 11 [1,3,10,0,0,8,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15168⟩, step15169⟩, True.intro⟩, step15170⟩, step15171⟩, True.intro⟩, step15172⟩, True.intro⟩, step15173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6484 : Forces 15 137 11 [1,3,0,10,0,8,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62925d524e622394834518828c2),(1,p 0x1d398b2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step15174 : Forces 15 137 12 [1,3,0,0,10,8,0,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step26953 : Forces 15 137 13 [1,3,11,0,10,8,0,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step26954 : Forces 15 137 13 [1,3,11,12,10,8,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step34341 : Forces 15 137 14 [1,3,11,0,10,8,12,0,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34342 : Forces 15 137 14 [1,3,11,13,10,8,12,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step41898 : Forces 15 137 17 [1,3,11,0,10,8,12,13,9,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41899 : Forces 15 137 17 [1,3,11,16,10,8,12,13,9,0,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 34 ?_
  decide +kernel

theorem step41900 : Forces 15 137 17 [1,3,11,0,10,8,12,13,9,16,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step41901 : Forces 15 137 17 [1,3,11,0,10,8,12,13,9,0,6,16,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step40182 : Forces 15 137 16 [1,3,11,0,10,8,12,13,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41900⟩, True.intro⟩, step41901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38148 : Forces 15 137 15 [1,3,11,0,10,8,12,13,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40182
  decide +kernel

theorem step34343 : Forces 15 137 14 [1,3,11,0,10,8,12,13,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38148
  decide +kernel

theorem step34344 : Forces 15 137 14 [1,3,11,0,10,8,12,0,9,13,6,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step34345 : Forces 15 137 14 [1,3,11,0,10,8,12,0,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step26955 : Forces 15 137 13 [1,3,11,0,10,8,12,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34343⟩, True.intro⟩, step34344⟩, True.intro⟩, step34345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34346 : Forces 15 137 14 [1,3,11,0,10,8,0,12,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34347 : Forces 15 137 14 [1,3,11,13,10,8,0,12,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step34348 : Forces 15 137 14 [1,3,11,0,10,8,13,12,9,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step34349 : Forces 15 137 14 [1,3,11,0,10,8,0,12,9,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34350 : Forces 15 137 14 [1,3,11,0,10,8,0,12,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step26956 : Forces 15 137 13 [1,3,11,0,10,8,0,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34347⟩, True.intro⟩, True.intro⟩, step34348⟩, True.intro⟩, True.intro⟩, step34349⟩, True.intro⟩, step34350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26957 : Forces 15 137 13 [1,3,11,0,10,8,0,0,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26958 : Forces 15 137 13 [1,3,11,0,10,8,0,0,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step15175 : Forces 15 137 12 [1,3,11,0,10,8,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26954⟩, True.intro⟩, True.intro⟩, step26955⟩, step26956⟩, True.intro⟩, step26957⟩, True.intro⟩, step26958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15176 : Forces 15 137 12 [1,3,0,11,10,8,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492ea92730839439c834518828c2),(1,p 0x74e62cb96a4954c839839ca24418820c2)] ?_
  decide +kernel

theorem step26959 : Forces 15 137 13 [1,3,0,0,10,8,11,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34351 : Forces 15 137 14 [1,3,12,0,10,8,11,0,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34352 : Forces 15 137 14 [1,3,12,13,10,8,11,0,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step38149 : Forces 15 137 15 [1,3,12,0,10,8,11,13,9,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38150 : Forces 15 137 15 [1,3,12,14,10,8,11,13,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step38151 : Forces 15 137 15 [1,3,12,0,10,8,11,13,9,14,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step38152 : Forces 15 137 15 [1,3,12,0,10,8,11,13,9,0,6,14,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step34353 : Forces 15 137 14 [1,3,12,0,10,8,11,13,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38151⟩, True.intro⟩, step38152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34354 : Forces 15 137 14 [1,3,12,0,10,8,11,0,9,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34355 : Forces 15 137 14 [1,3,12,0,10,8,11,0,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step26960 : Forces 15 137 13 [1,3,12,0,10,8,11,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34353⟩, True.intro⟩, step34354⟩, True.intro⟩, step34355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26961 : Forces 15 137 13 [1,3,0,12,10,8,11,0,9,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step34356 : Forces 15 137 14 [1,3,0,0,10,8,11,12,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step38153 : Forces 15 137 15 [1,3,13,0,10,8,11,12,9,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38154 : Forces 15 137 15 [1,3,13,14,10,8,11,12,9,0,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step38155 : Forces 15 137 15 [1,3,13,0,10,8,11,12,9,14,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step38156 : Forces 15 137 15 [1,3,13,0,10,8,11,12,9,0,6,14,5,2] [] Required := by
  refine collision 7 9 11 14 21 ?_
  decide +kernel

theorem step34357 : Forces 15 137 14 [1,3,13,0,10,8,11,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38155⟩, True.intro⟩, step38156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34358 : Forces 15 137 14 [1,3,0,13,10,8,11,12,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step34359 : Forces 15 137 14 [1,3,0,0,10,8,11,12,9,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34360 : Forces 15 137 14 [1,3,0,0,10,8,11,12,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step26962 : Forces 15 137 13 [1,3,0,0,10,8,11,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34357⟩, step34358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34359⟩, True.intro⟩, step34360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26963 : Forces 15 137 13 [1,3,0,0,10,8,11,0,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26964 : Forces 15 137 13 [1,3,0,0,10,8,11,0,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step15177 : Forces 15 137 12 [1,3,0,0,10,8,11,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26960⟩, step26961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26962⟩, True.intro⟩, step26963⟩, True.intro⟩, step26964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26965 : Forces 15 137 13 [1,3,0,0,10,8,0,11,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step34361 : Forces 15 137 14 [1,3,12,0,10,8,0,11,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34362 : Forces 15 137 14 [1,3,12,13,10,8,0,11,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step38157 : Forces 15 137 15 [1,3,12,0,10,8,13,11,9,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38158 : Forces 15 137 15 [1,3,12,14,10,8,13,11,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step38159 : Forces 15 137 15 [1,3,12,0,10,8,13,11,9,14,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step38160 : Forces 15 137 15 [1,3,12,0,10,8,13,11,9,0,6,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step34363 : Forces 15 137 14 [1,3,12,0,10,8,13,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38159⟩, True.intro⟩, step38160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34364 : Forces 15 137 14 [1,3,12,0,10,8,0,11,9,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34365 : Forces 15 137 14 [1,3,12,0,10,8,0,11,9,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step26966 : Forces 15 137 13 [1,3,12,0,10,8,0,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34362⟩, True.intro⟩, True.intro⟩, step34363⟩, True.intro⟩, True.intro⟩, step34364⟩, True.intro⟩, step34365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26967 : Forces 15 137 13 [1,3,0,12,10,8,0,11,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a92730839439c834518828c2),(1,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step26968 : Forces 15 137 13 [1,3,0,0,10,8,12,11,9,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step26969 : Forces 15 137 13 [1,3,0,0,10,8,0,11,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26970 : Forces 15 137 13 [1,3,0,0,10,8,0,11,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step15178 : Forces 15 137 12 [1,3,0,0,10,8,0,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26966⟩, step26967⟩, True.intro⟩, True.intro⟩, step26968⟩, True.intro⟩, True.intro⟩, step26969⟩, True.intro⟩, step26970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15179 : Forces 15 137 12 [1,3,0,0,10,8,0,0,9,11,6,0,5,2] [] Required := by
  refine priced 9999 [(467,p 0xe9cc58e628731265728e612728f34618830c2),(94,p 0xe9cc58e62873125d524e610728f34518828c2),(187,p 0xe9cc58e62863125d524e610728f34518828c2),(93,p 0xe9cc58e62863125d320e60e728d2c518828c2)] ?_
  decide +kernel

theorem step15180 : Forces 15 137 12 [1,3,0,0,10,8,0,0,9,0,6,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step6485 : Forces 15 137 11 [1,3,0,0,10,8,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15175⟩, step15176⟩, True.intro⟩, True.intro⟩, step15177⟩, step15178⟩, True.intro⟩, step15179⟩, True.intro⟩, step15180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15181 : Forces 15 137 12 [1,3,0,0,0,8,10,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step26971 : Forces 15 137 13 [1,3,11,0,0,8,10,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e25062278c41852082902),(2,p 0xe9cc5972d492a4a0e21061e68841842082102),(2,p 0xe630a94a49321071a2108)] ?_
  decide +kernel

theorem step26972 : Forces 15 137 13 [1,3,11,12,0,8,10,0,9,0,6,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x74e62ce9ca4972d071483131ca40e51872883942),(1087,p 0xe9cc5972d492a4a0e21061e3148),(218,p 0x74c62cb96a49321071e2948)] ?_
  decide +kernel

theorem step34366 : Forces 15 137 14 [1,3,11,0,12,8,10,0,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34367 : Forces 15 137 14 [1,3,11,13,12,8,10,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step41902 : Forces 15 137 17 [1,3,11,0,12,8,10,13,9,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41903 : Forces 15 137 17 [1,3,11,16,12,8,10,13,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step41904 : Forces 15 137 17 [1,3,11,0,12,8,10,13,9,16,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step41905 : Forces 15 137 17 [1,3,11,0,12,8,10,13,9,0,6,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step40183 : Forces 15 137 16 [1,3,11,0,12,8,10,13,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41904⟩, True.intro⟩, step41905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38161 : Forces 15 137 15 [1,3,11,0,12,8,10,13,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40183
  decide +kernel

theorem step34368 : Forces 15 137 14 [1,3,11,0,12,8,10,13,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38161
  decide +kernel

theorem step34369 : Forces 15 137 14 [1,3,11,0,12,8,10,0,9,13,6,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step34370 : Forces 15 137 14 [1,3,11,0,12,8,10,0,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step26973 : Forces 15 137 13 [1,3,11,0,12,8,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34368⟩, True.intro⟩, step34369⟩, True.intro⟩, step34370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26974 : Forces 15 137 13 [1,3,11,0,0,8,10,12,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step26975 : Forces 15 137 13 [1,3,11,0,0,8,10,0,9,12,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step26976 : Forces 15 137 13 [1,3,11,0,0,8,10,0,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step15182 : Forces 15 137 12 [1,3,11,0,0,8,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26972⟩, step26973⟩, True.intro⟩, True.intro⟩, step26974⟩, True.intro⟩, step26975⟩, True.intro⟩, step26976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15183 : Forces 15 137 12 [1,3,0,11,0,8,10,0,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e250622394834518828c2),(1,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step26977 : Forces 15 137 13 [1,3,0,0,11,8,10,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34371 : Forces 15 137 14 [1,3,12,0,11,8,10,0,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34372 : Forces 15 137 14 [1,3,12,13,11,8,10,0,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step38162 : Forces 15 137 15 [1,3,12,0,11,8,10,13,9,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38163 : Forces 15 137 15 [1,3,12,14,11,8,10,13,9,0,6,0,5,2] [] Required := by
  refine collision 1 5 5 9 40 ?_
  decide +kernel

theorem step38164 : Forces 15 137 15 [1,3,12,0,11,8,10,13,9,14,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step38165 : Forces 15 137 15 [1,3,12,0,11,8,10,13,9,0,6,14,5,2] [] Required := by
  refine collision 4 6 11 13 19 ?_
  decide +kernel

theorem step34373 : Forces 15 137 14 [1,3,12,0,11,8,10,13,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38164⟩, True.intro⟩, step38165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34374 : Forces 15 137 14 [1,3,12,0,11,8,10,0,9,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34375 : Forces 15 137 14 [1,3,12,0,11,8,10,0,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step26978 : Forces 15 137 13 [1,3,12,0,11,8,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34373⟩, True.intro⟩, step34374⟩, True.intro⟩, step34375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26979 : Forces 15 137 13 [1,3,0,12,11,8,10,0,9,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step34376 : Forces 15 137 14 [1,3,0,0,11,8,10,12,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step38166 : Forces 15 137 15 [1,3,13,0,11,8,10,12,9,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38167 : Forces 15 137 15 [1,3,13,14,11,8,10,12,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step38168 : Forces 15 137 15 [1,3,13,0,11,8,10,12,9,14,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step38169 : Forces 15 137 15 [1,3,13,0,11,8,10,12,9,0,6,14,5,2] [] Required := by
  refine collision 7 9 11 14 21 ?_
  decide +kernel

theorem step34377 : Forces 15 137 14 [1,3,13,0,11,8,10,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38168⟩, True.intro⟩, step38169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34378 : Forces 15 137 14 [1,3,0,13,11,8,10,12,9,0,6,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step34379 : Forces 15 137 14 [1,3,0,0,11,8,10,12,9,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34380 : Forces 15 137 14 [1,3,0,0,11,8,10,12,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step26980 : Forces 15 137 13 [1,3,0,0,11,8,10,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34377⟩, step34378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34379⟩, True.intro⟩, step34380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26981 : Forces 15 137 13 [1,3,0,0,11,8,10,0,9,12,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step26982 : Forces 15 137 13 [1,3,0,0,11,8,10,0,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step15184 : Forces 15 137 12 [1,3,0,0,11,8,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26978⟩, step26979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26980⟩, True.intro⟩, step26981⟩, True.intro⟩, step26982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15185 : Forces 15 137 12 [1,3,0,0,0,8,10,11,9,0,6,0,5,2] [] Required := by
  refine priced 10004 [(286,p 0xe9cc59d314916a40b51c528c4cf34518828c2),(285,p 0x3a731664b5245a9044d24418820c2),(858,p 0x3a73165cb52452903cd24418820c2),(285,p 0x529418c6)] ?_
  decide +kernel

theorem step15186 : Forces 15 137 12 [1,3,0,0,0,8,10,0,9,11,6,0,5,2] [] Required := by
  refine priced 10003 [(126,p 0xe9cc58e628731264b41c5a0c4cf34618830c2),(566,p 0xe9cc58e62873125cb41c520c44f34618830c2),(189,p 0x74e62c631454941c420c3cb24418820c2),(62,p 0x1d318b26420e3491c318818c2)] ?_
  decide +kernel

theorem step15187 : Forces 15 137 12 [1,3,0,0,0,8,10,0,9,0,6,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step6486 : Forces 15 137 11 [1,3,0,0,0,8,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15182⟩, step15183⟩, step15184⟩, True.intro⟩, True.intro⟩, step15185⟩, True.intro⟩, step15186⟩, True.intro⟩, step15187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15188 : Forces 15 137 12 [1,3,0,0,0,8,0,10,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step26983 : Forces 15 137 13 [1,3,11,0,0,8,0,10,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step26984 : Forces 15 137 13 [1,3,11,12,0,8,0,10,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a9273111ca40c51852882942),(1,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step34381 : Forces 15 137 14 [1,3,11,0,12,8,0,10,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34382 : Forces 15 137 14 [1,3,11,13,12,8,0,10,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41906 : Forces 15 137 17 [1,3,11,0,12,8,13,10,9,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41907 : Forces 15 137 17 [1,3,11,16,12,8,13,10,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step41908 : Forces 15 137 17 [1,3,11,0,12,8,13,10,9,16,6,0,5,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step41909 : Forces 15 137 17 [1,3,11,0,12,8,13,10,9,0,6,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step40184 : Forces 15 137 16 [1,3,11,0,12,8,13,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41908⟩, True.intro⟩, step41909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38170 : Forces 15 137 15 [1,3,11,0,12,8,13,10,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40184
  decide +kernel

theorem step34383 : Forces 15 137 14 [1,3,11,0,12,8,13,10,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38170
  decide +kernel

theorem step34384 : Forces 15 137 14 [1,3,11,0,12,8,0,10,9,13,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step34385 : Forces 15 137 14 [1,3,11,0,12,8,0,10,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step26985 : Forces 15 137 13 [1,3,11,0,12,8,0,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34382⟩, True.intro⟩, True.intro⟩, step34383⟩, True.intro⟩, True.intro⟩, step34384⟩, True.intro⟩, step34385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26986 : Forces 15 137 13 [1,3,11,0,0,8,12,10,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step26987 : Forces 15 137 13 [1,3,11,0,0,8,0,10,9,12,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a7316398a18c49524e62268a41852082902),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step26988 : Forces 15 137 13 [1,3,11,0,0,8,0,10,9,0,6,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step15189 : Forces 15 137 12 [1,3,11,0,0,8,0,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26984⟩, step26985⟩, True.intro⟩, step26986⟩, True.intro⟩, True.intro⟩, step26987⟩, True.intro⟩, step26988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15190 : Forces 15 137 12 [1,3,0,11,0,8,0,10,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a41524e622394834518828c2),(1,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step15191 : Forces 15 137 12 [1,3,0,0,11,8,0,10,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step15192 : Forces 15 137 12 [1,3,0,0,0,8,11,10,9,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step15193 : Forces 15 137 12 [1,3,0,0,0,8,0,10,9,11,6,0,5,2] [] Required := by
  refine priced 14 [(1,p 0xe9cc58e628731231882e59cc4cf34618830c2)] ?_
  decide +kernel

theorem step15194 : Forces 15 137 12 [1,3,0,0,0,8,0,10,9,0,6,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x1729492239cc34b1c318818c2)] ?_
  decide +kernel

theorem step6487 : Forces 15 137 11 [1,3,0,0,0,8,0,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15189⟩, step15190⟩, step15191⟩, True.intro⟩, step15192⟩, True.intro⟩, True.intro⟩, step15193⟩, True.intro⟩, step15194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6488 : Forces 15 137 11 [1,3,0,0,0,8,0,0,9,10,6,0,5,2] [] Required := by
  refine priced 73 [(3,p 0x1d398b1cc50e624cae59cc44f34618830c2),(3,p 0x1d398b1cc50c624baa49cc44f34518828c2),(1,p 0x74c62c89e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step6489 : Forces 15 137 11 [1,3,0,0,0,8,0,0,9,0,6,10,5,2] [] Required := by
  refine priced 3 [(1,p 0x5ca5249a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step2649 : Forces 15 137 10 [1,3,0,0,0,8,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6483⟩, step6484⟩, step6485⟩, True.intro⟩, step6486⟩, step6487⟩, True.intro⟩, step6488⟩, True.intro⟩, step6489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2650 : Forces 15 137 10 [1,3,0,0,0,8,0,0,0,9,6,0,5,2] [] Required := by
  refine priced 10003 [(44,p 0x3a7316398a3abae59cc4cf34618830c2),(702,p 0x3a7316398a32baa49cc44f34518828c2),(87,p 0x3a7316398a2ebaa49cc44d2c418820c2),(66,p 0x3a7316398a2eaa641cc3cb24418820c2),(154,p 0x3a7316318a2eaa641cc3cb24418820c2),(87,p 0x4d13c7398294a1c318818c2),(88,p 0x1344739c294a1c318818c2)] ?_
  decide +kernel

theorem step2651 : Forces 15 137 10 [1,3,0,0,0,8,0,0,0,0,6,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xeb2baa49cc44f34518828c2),(2,p 0xbaeaa641cc3cd24418820c2),(2,p 0xaaa9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step2652 : Forces 15 137 10 [1,3,0,0,0,0,8,0,0,0,6,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x74e62ceb2b94839344f34518828c2),(2,p 0x74e62cbaea9283913cd24418820c2),(2,p 0xe630aaa990838f3491c318818c2)] ?_
  decide +kernel

theorem step2653 : Forces 15 137 10 [1,3,9,0,0,0,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a73167595ca41c9a278c41852082902),(1,p 0x3a73165d74c941c89e58841842082102),(1,p 0x55321081a294a)] ?_
  decide +kernel

theorem step2654 : Forces 15 137 10 [1,3,0,9,0,0,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a73167595ca41c9a2394834518828c2),(1,p 0x3a73165d754941c89e314824418820c2)] ?_
  decide +kernel

end Pure15L137
