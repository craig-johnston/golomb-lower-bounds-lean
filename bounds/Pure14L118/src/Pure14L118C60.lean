import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12796 : Forces 14 118 10 [1,5,0,0,8,0,0,0,0,2,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step12797 : Forces 14 118 10 [1,5,9,0,8,0,0,0,0,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab51b55544831468a41852082902),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step12798 : Forces 14 118 10 [1,5,0,9,8,0,0,0,0,2,0,4,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d54c8314398834518828c2),(1,p 0xd9ab515553447314318824418820c2)] ?_
  decide +kernel

theorem step24043 : Forces 14 118 11 [1,5,0,0,8,9,0,0,0,2,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step24044 : Forces 14 118 11 [1,5,10,0,8,9,0,0,0,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daaa90730839468a41852082902),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step24045 : Forces 14 118 11 [1,5,0,10,8,9,0,0,0,2,0,4,3] [] Required := by
  refine priced 10002 [(9,p 0x6cd5a8db6b94730a39439c834618830c2),(32,p 0x6cd5a8db2b94730a39439c834618830c2),(21,p 0x6cd5a8db2b94730a39439c834618828c2),(9,p 0x6cd5a8db2a94730839439c834618828c2),(22,p 0x6cd5a8daea94730839439c834618828c2),(9,p 0x6cd5a8daea92730839439c834618828c2),(459,p 0x6cd5a8daea92730839439c834518828c2),(22,p 0x6cd5a8daaa92730839439c834518828c2),(9,p 0x366ad46d554939841ca34518828c2),(70,p 0x366ad45d554839841ca2c518828c2),(237,p 0x366ad45554c839839ca24418820c2),(343,p 0x366ad455544839839ca24418818c2),(57,p 0x2a89e39cc1c318818c2)] ?_
  decide +kernel

theorem step44876 : Forces 14 118 12 [1,5,0,0,8,9,10,0,0,2,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step44877 : Forces 14 118 12 [1,5,11,0,8,9,10,0,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step44878 : Forces 14 118 12 [1,5,0,11,8,9,10,0,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step83523 : Forces 14 118 13 [1,5,0,0,8,9,10,11,0,2,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step83524 : Forces 14 118 13 [1,5,12,0,8,9,10,11,0,2,0,4,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step83525 : Forces 14 118 13 [1,5,0,12,8,9,10,11,0,2,0,4,3] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(417,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step83526 : Forces 14 118 13 [1,5,0,0,8,9,10,11,12,2,0,4,3] [] Required := by
  refine priced 10000 [(541,p 0x1b356a1ab48f2c518828c2),(540,p 0x1b356a1ab48d2c518820c2),(270,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step83527 : Forces 14 118 13 [1,5,0,0,8,9,10,11,0,2,12,4,3] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step44879 : Forces 14 118 12 [1,5,0,0,8,9,10,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step83523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83524⟩, step83525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83526⟩, True.intro⟩, step83527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44880 : Forces 14 118 12 [1,5,0,0,8,9,10,0,11,2,0,4,3] [] Required := by
  refine priced 9999 [(417,p 0x366ad4356932520e290612828f34618830c2),(416,p 0x366ad435692e520e250610828f2c518828c2),(417,p 0x192d6a1084091c318818c2)] ?_
  decide +kernel

theorem step44881 : Forces 14 118 12 [1,5,0,0,8,9,10,0,0,2,11,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step24046 : Forces 14 118 11 [1,5,0,0,8,9,10,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step44876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44877⟩, step44878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step44879⟩, step44880⟩, True.intro⟩, step44881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44882 : Forces 14 118 12 [1,5,0,0,8,9,0,10,0,2,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step44883 : Forces 14 118 12 [1,5,11,0,8,9,0,10,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step44884 : Forces 14 118 12 [1,5,0,11,8,9,0,10,0,2,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step83528 : Forces 14 118 13 [1,5,0,0,8,9,11,10,0,2,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step83529 : Forces 14 118 13 [1,5,12,0,8,9,11,10,0,2,0,4,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step83530 : Forces 14 118 13 [1,5,0,12,8,9,11,10,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step83531 : Forces 14 118 13 [1,5,0,0,8,9,11,10,12,2,0,4,3] [] Required := by
  refine priced 10000 [(541,p 0x1b356a1ab48f2c518828c2),(540,p 0x1b356a1ab48d2c518820c2),(270,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step83532 : Forces 14 118 13 [1,5,0,0,8,9,11,10,0,2,12,4,3] [] Required := by
  refine collision 6 8 9 13 21 ?_
  decide +kernel

theorem step44885 : Forces 14 118 12 [1,5,0,0,8,9,11,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step83528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83529⟩, step83530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83531⟩, True.intro⟩, step83532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44886 : Forces 14 118 12 [1,5,0,0,8,9,0,10,11,2,0,4,3] [] Required := by
  refine priced 10000 [(345,p 0x366ad435691ab41728e614728f34618830c2),(172,p 0x366ad435691ab41524e612728f34518828c2),(173,p 0x366ad4356916b41524e610728f34518828c2),(172,p 0x366ad4356916b41524e610728d34518828c2)] ?_
  decide +kernel

theorem step44887 : Forces 14 118 12 [1,5,0,0,8,9,0,10,0,2,11,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step24047 : Forces 14 118 11 [1,5,0,0,8,9,0,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step44882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44883⟩, step44884⟩, True.intro⟩, True.intro⟩, step44885⟩, True.intro⟩, step44886⟩, True.intro⟩, step44887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24048 : Forces 14 118 11 [1,5,0,0,8,9,0,0,10,2,0,4,3] [] Required := by
  refine priced 10003 [(886,p 0x6cd5a86ad25d524e610728f34518828c2),(127,p 0x6cd5a86ad25511ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step24049 : Forces 14 118 11 [1,5,0,0,8,9,0,0,0,2,10,4,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step12799 : Forces 14 118 10 [1,5,0,0,8,9,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step24043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24044⟩, step24045⟩, True.intro⟩, True.intro⟩, step24046⟩, step24047⟩, step24048⟩, True.intro⟩, step24049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12800 : Forces 14 118 10 [1,5,0,0,8,0,9,0,0,2,0,4,3] [] Required := by
  refine priced 9997 [(588,p 0xd9ab51b54a41c890628f2c518828c2),(588,p 0xd9ab51954a41c890628d2c418820c2),(589,p 0x10840631818c6)] ?_
  decide +kernel

theorem step24050 : Forces 14 118 11 [1,5,0,0,8,0,0,9,0,2,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step24051 : Forces 14 118 11 [1,5,10,0,8,0,0,9,0,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8d94941544831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step24052 : Forces 14 118 11 [1,5,0,10,8,0,0,9,0,2,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d9694154c8314398834518828c2),(1,p 0x6cd5a8a949413447314318824418820c2)] ?_
  decide +kernel

theorem step44888 : Forces 14 118 12 [1,5,0,0,8,10,0,9,0,2,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step44889 : Forces 14 118 12 [1,5,11,0,8,10,0,9,0,2,0,4,3] [] Required := by
  refine priced 10000 [(556,p 0x366ad46cb4a0a90730839468a41852082902),(555,p 0x366ad464a4a0a90730839468a41852082902)] ?_
  decide +kernel

theorem step44890 : Forces 14 118 12 [1,5,0,11,8,10,0,9,0,2,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step83533 : Forces 14 118 13 [1,5,0,0,8,10,11,9,0,2,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step83534 : Forces 14 118 13 [1,5,12,0,8,10,11,9,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step83535 : Forces 14 118 13 [1,5,0,12,8,10,11,9,0,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step83536 : Forces 14 118 13 [1,5,0,0,8,10,11,9,12,2,0,4,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step83537 : Forces 14 118 13 [1,5,0,0,8,10,11,9,0,2,12,4,3] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step44891 : Forces 14 118 12 [1,5,0,0,8,10,11,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step83533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83534⟩, step83535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83536⟩, True.intro⟩, step83537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44892 : Forces 14 118 12 [1,5,0,0,8,10,0,9,11,2,0,4,3] [] Required := by
  refine priced 10000 [(345,p 0x366ad435691ab41728e614728f34618830c2),(172,p 0x366ad435691ab41524e612728f34518828c2),(173,p 0x366ad4356916b41524e610728f34518828c2),(172,p 0x366ad4356916b41524e610728d34518828c2)] ?_
  decide +kernel

theorem step44893 : Forces 14 118 12 [1,5,0,0,8,10,0,9,0,2,11,4,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step24053 : Forces 14 118 11 [1,5,0,0,8,10,0,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step44888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44889⟩, step44890⟩, True.intro⟩, True.intro⟩, step44891⟩, True.intro⟩, step44892⟩, True.intro⟩, step44893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24054 : Forces 14 118 11 [1,5,0,0,8,0,10,9,0,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8d94940a49c890628d2c518828c2)] ?_
  decide +kernel

theorem step24055 : Forces 14 118 11 [1,5,0,0,8,0,0,9,10,2,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step24056 : Forces 14 118 11 [1,5,0,0,8,0,0,9,0,2,10,4,3] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step12801 : Forces 14 118 10 [1,5,0,0,8,0,0,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step24050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24051⟩, step24052⟩, True.intro⟩, step24053⟩, step24054⟩, True.intro⟩, step24055⟩, True.intro⟩, step24056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12802 : Forces 14 118 10 [1,5,0,0,8,0,0,0,9,2,0,4,3] [] Required := by
  refine priced 119 [(2,p 0xd9ab50d5a4caaa92628f34518828c2),(6,p 0xd9ab50d5a4baa992628f34518828c2),(3,p 0xd9ab50d5a4aa6890628d2c518828c2),(2,p 0x6cc5a89a278e628b1c318818c2)] ?_
  decide +kernel

theorem step12803 : Forces 14 118 10 [1,5,0,0,8,0,0,0,0,2,9,4,3] [] Required := by
  refine priced 58 [(4,p 0x36baa990628f34518828c2),(2,p 0x2aaa688e628d24418820c2),(2,p 0x269a278c62891c318818c2)] ?_
  decide +kernel

theorem step6080 : Forces 14 118 9 [1,5,0,0,8,0,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step12796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12797⟩, step12798⟩, True.intro⟩, step12799⟩, step12800⟩, step12801⟩, step12802⟩, True.intro⟩, step12803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12804 : Forces 14 118 10 [1,5,0,0,0,8,0,0,0,2,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step24057 : Forces 14 118 11 [1,5,9,0,0,8,0,0,0,2,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step24058 : Forces 14 118 11 [1,5,9,10,0,8,0,0,0,2,0,4,3] [] Required := by
  refine priced 10002 [(9,p 0x6cd5a8db6b9473151ca40c51862883142),(32,p 0x6cd5a8db2b9473151ca40c51862883142),(21,p 0x6cd5a8db2b9473151ca40c51862882942),(9,p 0x6cd5a8db2a9473111ca40c51862882942),(22,p 0x6cd5a8daea9473111ca40c51862882942),(9,p 0x6cd5a8daea9273111ca40c51862882942),(459,p 0x6cd5a8daea9273111ca40c51852882942),(22,p 0x6cd5a8daaa9273111ca40c51852882942),(9,p 0x6cd5a8daaa92731118a40c51852882942),(70,p 0x6cd5a8baaa90731118a40a51852882942),(168,p 0xd9ab51555320e61e3148),(69,p 0xd9ab51555320e61e2948),(343,p 0xd9ab51555120e61e2948),(57,p 0x5513c7398314a)] ?_
  decide +kernel

theorem step44894 : Forces 14 118 12 [1,5,9,0,10,8,0,0,0,2,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step44895 : Forces 14 118 12 [1,5,9,11,10,8,0,0,0,2,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step83538 : Forces 14 118 13 [1,5,9,0,10,8,11,0,0,2,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step83539 : Forces 14 118 13 [1,5,9,12,10,8,11,0,0,2,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step131181 : Forces 14 118 14 [1,5,9,0,10,8,11,12,0,2,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131182 : Forces 14 118 14 [1,5,9,13,10,8,11,12,0,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step131183 : Forces 14 118 14 [1,5,9,0,10,8,11,12,13,2,0,4,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step131184 : Forces 14 118 14 [1,5,9,0,10,8,11,12,0,2,13,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step83540 : Forces 14 118 13 [1,5,9,0,10,8,11,12,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step131181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131183⟩, True.intro⟩, step131184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83541 : Forces 14 118 13 [1,5,9,0,10,8,11,0,12,2,0,4,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step83542 : Forces 14 118 13 [1,5,9,0,10,8,11,0,0,2,12,4,3] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step44896 : Forces 14 118 12 [1,5,9,0,10,8,11,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step83538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83540⟩, step83541⟩, True.intro⟩, step83542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83543 : Forces 14 118 13 [1,5,9,0,10,8,0,11,0,2,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83544 : Forces 14 118 13 [1,5,9,12,10,8,0,11,0,2,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step131185 : Forces 14 118 14 [1,5,9,0,10,8,12,11,0,2,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131186 : Forces 14 118 14 [1,5,9,13,10,8,12,11,0,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step131187 : Forces 14 118 14 [1,5,9,0,10,8,12,11,13,2,0,4,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step131188 : Forces 14 118 14 [1,5,9,0,10,8,12,11,0,2,13,4,3] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step83545 : Forces 14 118 13 [1,5,9,0,10,8,12,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step131185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131187⟩, True.intro⟩, step131188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83546 : Forces 14 118 13 [1,5,9,0,10,8,0,11,12,2,0,4,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step83547 : Forces 14 118 13 [1,5,9,0,10,8,0,11,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step44897 : Forces 14 118 12 [1,5,9,0,10,8,0,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step83543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83544⟩, True.intro⟩, True.intro⟩, step83545⟩, True.intro⟩, step83546⟩, True.intro⟩, step83547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44898 : Forces 14 118 12 [1,5,9,0,10,8,0,0,11,2,0,4,3] [] Required := by
  refine priced 4999 [(345,p 0x366ad435692ea92730839478c41852082902),(172,p 0x366ad435692aa90730739468a41842082102),(345,p 0x2239ce)] ?_
  decide +kernel

theorem step44899 : Forces 14 118 12 [1,5,9,0,10,8,0,0,0,2,11,4,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step24059 : Forces 14 118 11 [1,5,9,0,10,8,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step44894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44895⟩, True.intro⟩, True.intro⟩, step44896⟩, step44897⟩, step44898⟩, True.intro⟩, step44899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24060 : Forces 14 118 11 [1,5,9,0,0,8,10,0,0,2,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e29062278c41852082902),(1,p 0x6cd5a8aaa420e21061e58841842082102)] ?_
  decide +kernel

theorem step24061 : Forces 14 118 11 [1,5,9,0,0,8,0,10,0,2,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96941528e62278c41852082902),(1,p 0x6cd5a8a94941120e61e58841842082102)] ?_
  decide +kernel

theorem step24062 : Forces 14 118 11 [1,5,9,0,0,8,0,0,10,2,0,4,3] [] Required := by
  refine priced 100 [(1,p 0x6cd5a86ad265528e62278c41862083102),(1,p 0x6cd5a86ad25d528e62278c41852082902),(3,p 0x6cd5a86ad25d524e62278c41852082902),(1,p 0x6cd5a86ad255524e62278c41852082902),(1,p 0x6cd5a86ad255520e62268a41842082102),(1,p 0x6cd5a85ad255520e62268a41842082102),(3,p 0x366ad455120e61e58841842082102),(1,p 0xd9ab5154483987962106),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step24063 : Forces 14 118 11 [1,5,9,0,0,8,0,0,0,2,10,4,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step12805 : Forces 14 118 10 [1,5,9,0,0,8,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step24057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24058⟩, step24059⟩, True.intro⟩, step24060⟩, step24061⟩, step24062⟩, True.intro⟩, step24063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12806 : Forces 14 118 10 [1,5,0,9,0,8,0,0,0,2,0,4,3] [] Required := by
  refine priced 10002 [(192,p 0xd9ab51b65528e62641483c618830c2),(96,p 0xd9ab51b5d528e622414834618830c2),(97,p 0xd9ab51b5d524e622394834618830c2),(769,p 0xd9ab51755320e61e314824418820c2),(96,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step24064 : Forces 14 118 11 [1,5,0,0,9,8,0,0,0,2,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step44900 : Forces 14 118 12 [1,5,10,0,9,8,0,0,0,2,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step44901 : Forces 14 118 12 [1,5,10,11,9,8,0,0,0,2,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step83548 : Forces 14 118 13 [1,5,10,0,9,8,11,0,0,2,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step83549 : Forces 14 118 13 [1,5,10,12,9,8,11,0,0,2,0,4,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step131189 : Forces 14 118 14 [1,5,10,0,9,8,11,12,0,2,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131190 : Forces 14 118 14 [1,5,10,13,9,8,11,12,0,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step131191 : Forces 14 118 14 [1,5,10,0,9,8,11,12,13,2,0,4,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step131192 : Forces 14 118 14 [1,5,10,0,9,8,11,12,0,2,13,4,3] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step83550 : Forces 14 118 13 [1,5,10,0,9,8,11,12,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step131189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131191⟩, True.intro⟩, step131192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83551 : Forces 14 118 13 [1,5,10,0,9,8,11,0,12,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290712830841468a41852082902)] ?_
  decide +kernel

theorem step83552 : Forces 14 118 13 [1,5,10,0,9,8,11,0,0,2,12,4,3] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step44902 : Forces 14 118 12 [1,5,10,0,9,8,11,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step83548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83550⟩, step83551⟩, True.intro⟩, step83552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83553 : Forces 14 118 13 [1,5,10,0,9,8,0,11,0,2,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83554 : Forces 14 118 13 [1,5,10,12,9,8,0,11,0,2,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step131193 : Forces 14 118 14 [1,5,10,0,9,8,12,11,0,2,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131194 : Forces 14 118 14 [1,5,10,13,9,8,12,11,0,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step131195 : Forces 14 118 14 [1,5,10,0,9,8,12,11,13,2,0,4,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step131196 : Forces 14 118 14 [1,5,10,0,9,8,12,11,0,2,13,4,3] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step83555 : Forces 14 118 13 [1,5,10,0,9,8,12,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step131193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131195⟩, True.intro⟩, step131196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83556 : Forces 14 118 13 [1,5,10,0,9,8,0,11,12,2,0,4,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83557 : Forces 14 118 13 [1,5,10,0,9,8,0,11,0,2,12,4,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step44903 : Forces 14 118 12 [1,5,10,0,9,8,0,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step83553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83554⟩, True.intro⟩, True.intro⟩, step83555⟩, True.intro⟩, step83556⟩, True.intro⟩, step83557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44904 : Forces 14 118 12 [1,5,10,0,9,8,0,0,11,2,0,4,3] [] Required := by
  refine priced 4999 [(345,p 0x366ad435692ea92730839478c41852082902),(172,p 0x366ad435692aa90730739468a41842082102),(345,p 0x2239ce)] ?_
  decide +kernel

theorem step44905 : Forces 14 118 12 [1,5,10,0,9,8,0,0,0,2,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step24065 : Forces 14 118 11 [1,5,10,0,9,8,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step44900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44901⟩, True.intro⟩, True.intro⟩, step44902⟩, step44903⟩, step44904⟩, True.intro⟩, step44905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24066 : Forces 14 118 11 [1,5,0,10,9,8,0,0,0,2,0,4,3] [] Required := by
  refine priced 10002 [(9,p 0x6cd5a8db6b94730a39439c834618830c2),(32,p 0x6cd5a8db2b94730a39439c834618830c2),(21,p 0x6cd5a8db2b94730a39439c834618828c2),(9,p 0x6cd5a8db2a94730839439c834618828c2),(22,p 0x6cd5a8daea94730839439c834618828c2),(9,p 0x6cd5a8daea92730839439c834618828c2),(459,p 0x6cd5a8daea92730839439c834518828c2),(22,p 0x6cd5a8daaa92730839439c834518828c2),(9,p 0x366ad46d554939841ca34518828c2),(70,p 0x366ad45d554839841ca2c518828c2),(237,p 0x366ad45554c839839ca24418820c2),(343,p 0x366ad455544839839ca24418818c2),(57,p 0x2a89e39cc1c318818c2)] ?_
  decide +kernel

theorem step44906 : Forces 14 118 12 [1,5,0,0,9,8,10,0,0,2,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step44907 : Forces 14 118 12 [1,5,11,0,9,8,10,0,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step44908 : Forces 14 118 12 [1,5,0,11,9,8,10,0,0,2,0,4,3] [] Required := by
  refine priced 10002 [(9,p 0x1b356a36d96838a418520a34618830c2),(32,p 0x1b356a36c96838a418520a34618830c2),(21,p 0x1b356a36c96838a418520a34618828c2),(9,p 0x1b356a36c94838a418420a34618828c2),(22,p 0x1b356a36b94838a418420a34618828c2),(9,p 0x1b356a36b948389418420a34618828c2),(459,p 0x1b356a36b948389418420a34518828c2),(31,p 0x1b356a36a948389418420a34518828c2),(70,p 0x1b356a2ea948388418420a2c518828c2),(237,p 0xd9ab51554941c420c24418820c2),(343,p 0xd9ab51554841c420c24418818c2),(57,p 0x2a42101c318818c2)] ?_
  decide +kernel

theorem step44909 : Forces 14 118 12 [1,5,0,0,9,8,10,11,0,2,0,4,3] [] Required := by
  refine priced 10001 [(625,p 0x1b356a365a50292714930f34518828c2),(417,p 0x6cd5a8a94940d24418820c2),(208,p 0x6cd5a8a94940b24318818c2)] ?_
  decide +kernel

theorem step44910 : Forces 14 118 12 [1,5,0,0,9,8,10,0,11,2,0,4,3] [] Required := by
  refine priced 9999 [(417,p 0x366ad4356932520e290612828f34618830c2),(416,p 0x366ad435692e520e250610828f2c518828c2),(417,p 0x192d6a1084091c318818c2)] ?_
  decide +kernel

theorem step44911 : Forces 14 118 12 [1,5,0,0,9,8,10,0,0,2,11,4,3] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step24067 : Forces 14 118 11 [1,5,0,0,9,8,10,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step44906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44907⟩, step44908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step44909⟩, step44910⟩, True.intro⟩, step44911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44912 : Forces 14 118 12 [1,5,0,0,9,8,0,10,0,2,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step44913 : Forces 14 118 12 [1,5,11,0,9,8,0,10,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step44914 : Forces 14 118 12 [1,5,0,11,9,8,0,10,0,2,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44915 : Forces 14 118 12 [1,5,0,0,9,8,11,10,0,2,0,4,3] [] Required := by
  refine priced 10001 [(625,p 0x1b356a365a50292714930f34518828c2),(417,p 0x6cd5a8a94940d24418820c2),(208,p 0x6cd5a8a94940b24318818c2)] ?_
  decide +kernel

theorem step44916 : Forces 14 118 12 [1,5,0,0,9,8,0,10,11,2,0,4,3] [] Required := by
  refine priced 10000 [(345,p 0x366ad435691ab41728e614728f34618830c2),(172,p 0x366ad435691ab41524e612728f34518828c2),(173,p 0x366ad4356916b41524e610728f34518828c2),(172,p 0x366ad4356916b41524e610728d34518828c2)] ?_
  decide +kernel

theorem step44917 : Forces 14 118 12 [1,5,0,0,9,8,0,10,0,2,11,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step24068 : Forces 14 118 11 [1,5,0,0,9,8,0,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step44912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44913⟩, step44914⟩, True.intro⟩, True.intro⟩, step44915⟩, True.intro⟩, step44916⟩, True.intro⟩, step44917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24069 : Forces 14 118 11 [1,5,0,0,9,8,0,0,10,2,0,4,3] [] Required := by
  refine priced 10001 [(893,p 0x6cd5a86ad25d524e610728f34518828c2),(178,p 0x366ad45511ce60e72891c318818c2),(358,p 0x44739c18c6)] ?_
  decide +kernel

theorem step24070 : Forces 14 118 11 [1,5,0,0,9,8,0,0,0,2,10,4,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step12807 : Forces 14 118 10 [1,5,0,0,9,8,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step24064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24065⟩, step24066⟩, True.intro⟩, True.intro⟩, step24067⟩, step24068⟩, step24069⟩, True.intro⟩, step24070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24071 : Forces 14 118 11 [1,5,0,0,0,8,9,0,0,2,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step24072 : Forces 14 118 11 [1,5,10,0,0,8,9,0,0,2,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e29062278c41852082902),(1,p 0x6cd5a8aaa420e21061e58841842082102)] ?_
  decide +kernel

theorem step24073 : Forces 14 118 11 [1,5,0,10,0,8,9,0,0,2,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e250622394834518828c2),(1,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step44918 : Forces 14 118 12 [1,5,0,0,10,8,9,0,0,2,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step44919 : Forces 14 118 12 [1,5,11,0,10,8,9,0,0,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step44920 : Forces 14 118 12 [1,5,0,11,10,8,9,0,0,2,0,4,3] [] Required := by
  refine priced 10002 [(9,p 0x1b356a36d96838a418520a34618830c2),(32,p 0x1b356a36c96838a418520a34618830c2),(21,p 0x1b356a36c96838a418520a34618828c2),(9,p 0x1b356a36c94838a418420a34618828c2),(22,p 0x1b356a36b94838a418420a34618828c2),(9,p 0x1b356a36b948389418420a34618828c2),(459,p 0x1b356a36b948389418420a34518828c2),(31,p 0x1b356a36a948389418420a34518828c2),(70,p 0x1b356a2ea948388418420a2c518828c2),(237,p 0xd9ab51554941c420c24418820c2),(343,p 0xd9ab51554841c420c24418818c2),(57,p 0x2a42101c318818c2)] ?_
  decide +kernel

theorem step44921 : Forces 14 118 12 [1,5,0,0,10,8,9,11,0,2,0,4,3] [] Required := by
  refine priced 10001 [(625,p 0x1b356a365a50292714930f34518828c2),(417,p 0x6cd5a8a94940d24418820c2),(208,p 0x6cd5a8a94940b24318818c2)] ?_
  decide +kernel

theorem step44922 : Forces 14 118 12 [1,5,0,0,10,8,9,0,11,2,0,4,3] [] Required := by
  refine priced 9999 [(417,p 0x366ad4356932520e290612828f34618830c2),(416,p 0x366ad435692e520e250610828f2c518828c2),(417,p 0x192d6a1084091c318818c2)] ?_
  decide +kernel

theorem step44923 : Forces 14 118 12 [1,5,0,0,10,8,9,0,0,2,11,4,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step24074 : Forces 14 118 11 [1,5,0,0,10,8,9,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step44918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44919⟩, step44920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step44921⟩, step44922⟩, True.intro⟩, step44923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24075 : Forces 14 118 11 [1,5,0,0,0,8,9,10,0,2,0,4,3] [] Required := by
  refine priced 10000 [(500,p 0x6cd5a8d96940a49c524c44f34518828c2),(667,p 0x366ad454a4a04a4e3cd24418820c2),(166,p 0x1b356a2a52503cb24318818c2),(334,p 0x529418c6)] ?_
  decide +kernel

theorem step24076 : Forces 14 118 11 [1,5,0,0,0,8,9,0,10,2,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(167,p 0x6cd5a86ad25ca41c420c3cb24418820c2)] ?_
  decide +kernel

theorem step24077 : Forces 14 118 11 [1,5,0,0,0,8,9,0,0,2,10,4,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step12808 : Forces 14 118 10 [1,5,0,0,0,8,9,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step24071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24072⟩, step24073⟩, step24074⟩, True.intro⟩, True.intro⟩, step24075⟩, step24076⟩, True.intro⟩, step24077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24078 : Forces 14 118 11 [1,5,0,0,0,8,0,9,0,2,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step24079 : Forces 14 118 11 [1,5,10,0,0,8,0,9,0,2,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96941528e62278c41852082902),(1,p 0x6cd5a8a94941120e61e58841842082102)] ?_
  decide +kernel

theorem step24080 : Forces 14 118 11 [1,5,0,10,0,8,0,9,0,2,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96941524e622394834518828c2),(1,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step44924 : Forces 14 118 12 [1,5,0,0,10,8,0,9,0,2,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step83558 : Forces 14 118 13 [1,5,11,0,10,8,0,9,0,2,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83559 : Forces 14 118 13 [1,5,11,12,10,8,0,9,0,2,0,4,3] [] Required := by
  refine priced 10000 [(769,p 0x366ad46cb4a0a92730839439c8),(385,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step131197 : Forces 14 118 14 [1,5,11,0,10,8,12,9,0,2,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131198 : Forces 14 118 14 [1,5,11,13,10,8,12,9,0,2,0,4,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step131199 : Forces 14 118 14 [1,5,11,0,10,8,12,9,13,2,0,4,3] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a078c41862083102),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step131200 : Forces 14 118 14 [1,5,11,0,10,8,12,9,0,2,13,4,3] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step83560 : Forces 14 118 13 [1,5,11,0,10,8,12,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step131197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131199⟩, True.intro⟩, step131200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83561 : Forces 14 118 13 [1,5,11,0,10,8,0,9,12,2,0,4,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83562 : Forces 14 118 13 [1,5,11,0,10,8,0,9,0,2,12,4,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step44925 : Forces 14 118 12 [1,5,11,0,10,8,0,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step83558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83559⟩, True.intro⟩, True.intro⟩, step83560⟩, True.intro⟩, step83561⟩, True.intro⟩, step83562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44926 : Forces 14 118 12 [1,5,0,11,10,8,0,9,0,2,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44927 : Forces 14 118 12 [1,5,0,0,10,8,11,9,0,2,0,4,3] [] Required := by
  refine priced 10001 [(625,p 0x1b356a365a50292714930f34518828c2),(417,p 0x6cd5a8a94940d24418820c2),(208,p 0x6cd5a8a94940b24318818c2)] ?_
  decide +kernel

theorem step44928 : Forces 14 118 12 [1,5,0,0,10,8,0,9,11,2,0,4,3] [] Required := by
  refine priced 10000 [(345,p 0x366ad435691ab41728e614728f34618830c2),(172,p 0x366ad435691ab41524e612728f34518828c2),(173,p 0x366ad4356916b41524e610728f34518828c2),(172,p 0x366ad4356916b41524e610728d34518828c2)] ?_
  decide +kernel

theorem step44929 : Forces 14 118 12 [1,5,0,0,10,8,0,9,0,2,11,4,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step24081 : Forces 14 118 11 [1,5,0,0,10,8,0,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step44924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44925⟩, step44926⟩, True.intro⟩, True.intro⟩, step44927⟩, True.intro⟩, step44928⟩, True.intro⟩, step44929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24082 : Forces 14 118 11 [1,5,0,0,0,8,10,9,0,2,0,4,3] [] Required := by
  refine priced 10000 [(500,p 0x6cd5a8d96940a49c524c44f34518828c2),(667,p 0x366ad454a4a04a4e3cd24418820c2),(166,p 0x1b356a2a52503cb24318818c2),(334,p 0x529418c6)] ?_
  decide +kernel

theorem step24083 : Forces 14 118 11 [1,5,0,0,0,8,0,9,10,2,0,4,3] [] Required := by
  refine priced 40 [(2,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad22d682649cc3cd24418820c2),(1,p 0x1b356a2649cc3cd24418820c2)] ?_
  decide +kernel

theorem step24084 : Forces 14 118 11 [1,5,0,0,0,8,0,9,0,2,10,4,3] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f34518828c2),(2,p 0x1529282641cc3cd24418820c2),(2,p 0x1325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step12809 : Forces 14 118 10 [1,5,0,0,0,8,0,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step24078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24079⟩, step24080⟩, step24081⟩, True.intro⟩, step24082⟩, True.intro⟩, step24083⟩, True.intro⟩, step24084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12810 : Forces 14 118 10 [1,5,0,0,0,8,0,0,9,2,0,4,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a4caa51cc44f34618830c2),(1,p 0xd9ab50d5a4aaa51cc44f34418820c2),(1,p 0xd9ab50d5a4aa649cc3cd24418820c2),(1,p 0xc5ac89e39cc3491c318818c2)] ?_
  decide +kernel

theorem step12811 : Forces 14 118 10 [1,5,0,0,0,8,0,0,0,2,9,4,3] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f34518828c2),(2,p 0x2aaa641cc3cd24418820c2),(2,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6081 : Forces 14 118 9 [1,5,0,0,0,8,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step12804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12805⟩, step12806⟩, step12807⟩, True.intro⟩, step12808⟩, step12809⟩, step12810⟩, True.intro⟩, step12811⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
