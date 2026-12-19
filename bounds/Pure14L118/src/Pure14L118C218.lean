import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7052 : Forces 14 118 9 [1,3,0,0,0,5,0,6,0,0,7,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d282a49cc44f34518828c2),(2,p 0x366b166d529282641cc3cd24418820c2),(2,p 0x366b1655325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7053 : Forces 14 118 9 [1,3,8,0,0,5,0,6,0,0,7,0,2] [] Required := by
  refine priced 10003 [(106,p 0x1b358b36d9a941728e62678c41862083102),(320,p 0x1b358b36d96941324e62268c41862083102),(319,p 0x1b358b36b96941324e62268a41842082102),(106,p 0x1b358b36b94941320e61e68841842082102),(958,p 0x6cd62cba64a504473986922106)] ?_
  decide +kernel

theorem step14654 : Forces 14 118 10 [1,3,0,8,0,5,0,6,0,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e622394834518828c2),(2,p 0x1b358b36a94941320e61e314824418820c2),(2,p 0x6cd62caa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14655 : Forces 14 118 10 [1,3,9,8,0,5,0,6,0,0,7,0,2] [] Required := by
  refine priced 10000 [(593,p 0xd9ac59b6cb4a099273111ca40a51852882942),(85,p 0x366b166d72d282649cc3c62902946),(169,p 0x1b358b36b94941324e61e3148),(170,p 0x1b358b36b92941320e61e3148),(593,p 0x1b358b2e99294111ce61a2948),(85,p 0x6cd62c992940739c294a)] ?_
  decide +kernel

theorem step14656 : Forces 14 118 10 [1,3,0,8,9,5,0,6,0,0,7,0,2] [] Required := by
  refine priced 9999 [(58,p 0xd9ac59b6cc4a0b94730939449c844718838c2),(175,p 0xd9ac59b6cb4a0a92730939441c834618830c2),(523,p 0xd9ac59b6cb4a0a92730839439c834518828c2),(174,p 0xd9ac59b5ca4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step14657 : Forces 14 118 10 [1,3,0,8,0,5,9,6,0,0,7,0,2] [] Required := by
  refine priced 10002 [(833,p 0xd9ac59b5ca4a04a4e252622394824418820c2),(278,p 0xd9ac59b54a4a04a4e25261e314824418820c2),(278,p 0x6cd62cdaa525025271e314824418820c2),(278,p 0x6cd62cbaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step14658 : Forces 14 118 10 [1,3,0,8,0,5,0,6,9,0,7,0,2] [] Required := by
  refine priced 102 [(4,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b35491aa41524e622414834618830c2),(2,p 0xd9ac59b2d4914a41320e61a314824418820c2),(5,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step14659 : Forces 14 118 10 [1,3,0,8,0,5,0,6,0,9,7,0,2] [] Required := by
  refine priced 10003 [(323,p 0xd9ac58d628d9a941728e626414834618830c2),(322,p 0xd9ac58d628b94941320e61e31482c418820c2),(323,p 0xd9ac58d628a94941320e61e314824418820c2),(322,p 0xd9ac58d628a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step27807 : Forces 14 118 11 [1,3,0,8,0,5,0,6,0,0,7,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step27808 : Forces 14 118 11 [1,3,10,8,0,5,0,6,0,0,7,9,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step27809 : Forces 14 118 11 [1,3,0,8,10,5,0,6,0,0,7,9,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step27810 : Forces 14 118 11 [1,3,0,8,0,5,10,6,0,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step27811 : Forces 14 118 11 [1,3,0,8,0,5,0,6,10,0,7,9,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step27812 : Forces 14 118 11 [1,3,0,8,0,5,0,6,0,10,7,9,2] [] Required := by
  refine priced 10003 [(323,p 0xd9a941728e626414834618830c2),(322,p 0xb94941320e61e31482c418820c2),(323,p 0xa94941320e61e314824418820c2),(322,p 0xa94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step14660 : Forces 14 118 10 [1,3,0,8,0,5,0,6,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step27807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27808⟩, True.intro⟩, step27809⟩, True.intro⟩, step27810⟩, True.intro⟩, step27811⟩, step27812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7054 : Forces 14 118 9 [1,3,0,8,0,5,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step14654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14655⟩, True.intro⟩, step14656⟩, True.intro⟩, step14657⟩, True.intro⟩, step14658⟩, step14659⟩, True.intro⟩, step14660⟩, True.intro⟩
  decide +kernel

theorem step14661 : Forces 14 118 10 [1,3,0,0,8,5,0,6,0,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e610728f34518828c2),(2,p 0x1b358b36a94941320e60e728d24418820c2),(2,p 0xd9ac5954c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14662 : Forces 14 118 10 [1,3,9,0,8,5,0,6,0,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step14663 : Forces 14 118 10 [1,3,0,9,8,5,0,6,0,0,7,0,2] [] Required := by
  refine priced 9999 [(58,p 0xd9ac59b6cc4a0b94730939449c844718838c2),(175,p 0xd9ac59b6cb4a0a92730939441c834618830c2),(523,p 0xd9ac59b6cb4a0a92730839439c834518828c2),(174,p 0xd9ac59b5ca4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step14664 : Forces 14 118 10 [1,3,0,0,8,5,9,6,0,0,7,0,2] [] Required := by
  refine priced 10004 [(365,p 0xd9ac59b6cd4a05a4e292612929134618830c2),(156,p 0xd9ac59b5ca4a04a4e252612929134618830c2),(208,p 0x366b166d5252812938d1c318818c2),(1042,p 0x1b358b2e992940b1c318818c2)] ?_
  decide +kernel

theorem step14665 : Forces 14 118 10 [1,3,0,0,8,5,0,6,9,0,7,0,2] [] Required := by
  refine priced 10002 [(43,p 0xd9ac59b35491aa41728e612729134618830c2),(433,p 0xd9ac59b35491aa41728e612728f34618830c2),(217,p 0xd9ac59b354916a41324e612728f34618830c2),(43,p 0xd9ac59b2d4914a41324e612728f34618830c2),(390,p 0xd9ac58a52888e73091c318818c2)] ?_
  decide +kernel

theorem step14666 : Forces 14 118 10 [1,3,0,0,8,5,0,6,0,9,7,0,2] [] Required := by
  refine priced 10005 [(385,p 0xd9ac58d628d9a941728e612729134618830c2),(769,p 0xd9ac58d628b94941120e610728d24418820c2),(256,p 0x6b181c318818c2)] ?_
  decide +kernel

theorem step27813 : Forces 14 118 11 [1,3,0,0,8,5,0,6,0,0,7,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step27814 : Forces 14 118 11 [1,3,10,0,8,5,0,6,0,0,7,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step27815 : Forces 14 118 11 [1,3,0,10,8,5,0,6,0,0,7,9,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step27816 : Forces 14 118 11 [1,3,0,0,8,5,10,6,0,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step27817 : Forces 14 118 11 [1,3,0,0,8,5,0,6,10,0,7,9,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step27818 : Forces 14 118 11 [1,3,0,0,8,5,0,6,0,10,7,9,2] [] Required := by
  refine priced 99 [(2,p 0xd9a941528e612729134618830c2),(2,p 0xd9a941524e612728f34618830c2),(7,p 0xb94941120e610728d24418820c2),(3,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step14667 : Forces 14 118 10 [1,3,0,0,8,5,0,6,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step27813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27814⟩, step27815⟩, True.intro⟩, True.intro⟩, step27816⟩, True.intro⟩, step27817⟩, step27818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7055 : Forces 14 118 9 [1,3,0,0,8,5,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step14661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14662⟩, step14663⟩, True.intro⟩, True.intro⟩, step14664⟩, True.intro⟩, step14665⟩, step14666⟩, True.intro⟩, step14667⟩, True.intro⟩
  decide +kernel

theorem step7056 : Forces 14 118 9 [1,3,0,0,0,5,8,6,0,0,7,0,2] [] Required := by
  refine priced 9999 [(76,p 0x1b358b36d9a940d49c5a4c55344818840c2),(229,p 0x1b358b36c96940a49c4a4c4512c418820c2),(39,p 0x1b358b36b94940949c4a4c4512c418820c2),(229,p 0x1b358b36b94940949c4a4c44f24418820c2),(648,p 0xd9ac59b54a4a04a4e3cd24418820c2),(497,p 0x6cd62caa64a503491c318818c2)] ?_
  decide +kernel

theorem step14668 : Forces 14 118 10 [1,3,0,0,0,5,0,6,8,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a49cc44f34518828c2),(2,p 0x1b358b36529229482641cc3cd24418820c2),(2,p 0x366b16294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14669 : Forces 14 118 10 [1,3,9,0,0,5,0,6,8,0,7,0,2] [] Required := by
  refine priced 10004 [(429,p 0xd9ac59b35491aa41528e62678c41862083102),(95,p 0xd9ac59b354916a41324e62268c41862083102),(381,p 0x6cd62cb94a49120e61a58841842082102),(524,p 0x1b358b2e52924473986922106),(333,p 0x1b358b14a5111ce61a2108)] ?_
  decide +kernel

theorem step14670 : Forces 14 118 10 [1,3,0,9,0,5,0,6,8,0,7,0,2] [] Required := by
  refine priced 102 [(4,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b35491aa41524e622414834618830c2),(2,p 0xd9ac59b2d4914a41320e61a314824418820c2),(5,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step14671 : Forces 14 118 10 [1,3,0,0,9,5,0,6,8,0,7,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step14672 : Forces 14 118 10 [1,3,0,0,0,5,9,6,8,0,7,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step14673 : Forces 14 118 10 [1,3,0,0,0,5,0,6,8,9,7,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a49cc44f34518828c2),(2,p 0x366b16358a2641cc3cd24418820c2),(2,p 0x1b358b2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27819 : Forces 14 118 11 [1,3,0,0,0,5,0,6,8,0,7,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step27820 : Forces 14 118 11 [1,3,10,0,0,5,0,6,8,0,7,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step90308 : Forces 14 118 13 [1,3,0,10,0,5,0,6,8,0,7,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90309 : Forces 14 118 13 [1,3,12,10,0,5,0,6,8,0,7,9,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step90310 : Forces 14 118 13 [1,3,0,10,12,5,0,6,8,0,7,9,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step90311 : Forces 14 118 13 [1,3,0,10,0,5,12,6,8,0,7,9,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step90312 : Forces 14 118 13 [1,3,0,10,0,5,0,6,8,12,7,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step51375 : Forces 14 118 12 [1,3,0,10,0,5,0,6,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step90308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90309⟩, True.intro⟩, step90310⟩, True.intro⟩, step90311⟩, True.intro⟩, True.intro⟩, step90312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27821 : Forces 14 118 11 [1,3,0,10,0,5,0,6,8,0,7,9,2] [] Required := by
  refine advance 11 13 ?_ step51375
  decide +kernel

theorem step27822 : Forces 14 118 11 [1,3,0,0,10,5,0,6,8,0,7,9,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa41528e612729134618830c2),(666,p 0x294a1073891c318818c2)] ?_
  decide +kernel

theorem step27823 : Forces 14 118 11 [1,3,0,0,0,5,10,6,8,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step27824 : Forces 14 118 11 [1,3,0,0,0,5,0,6,8,10,7,9,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step14674 : Forces 14 118 10 [1,3,0,0,0,5,0,6,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step27819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27820⟩, step27821⟩, step27822⟩, True.intro⟩, step27823⟩, True.intro⟩, True.intro⟩, step27824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7057 : Forces 14 118 9 [1,3,0,0,0,5,0,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step14668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14669⟩, step14670⟩, step14671⟩, True.intro⟩, step14672⟩, True.intro⟩, True.intro⟩, step14673⟩, True.intro⟩, step14674⟩, True.intro⟩
  decide +kernel

theorem step7058 : Forces 14 118 9 [1,3,0,0,0,5,0,6,0,8,7,0,2] [] Required := by
  refine priced 10000 [(225,p 0x1b358b1ac51b35282e51cc4d134618830c2),(90,p 0x1b358b1ac51729282641cc44d2c418820c2),(226,p 0x1b358b1ac51729282641cc3cd2c418820c2),(180,p 0x1b358b1ac51729282241cc3cd2c418820c2),(315,p 0x1b358b1ac51729282241cc3cd24418820c2),(90,p 0x1b358b1ac51729282241cc3cd24318818c2),(45,p 0x1b358b1ac51729282241cc3cb24318818c2),(315,p 0x1b358b1ac51529282241cc3cb24318818c2),(46,p 0xd9ac59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step14675 : Forces 14 118 10 [1,3,0,0,0,5,0,6,0,0,7,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step14676 : Forces 14 118 10 [1,3,9,0,0,5,0,6,0,0,7,8,2] [] Required := by
  refine priced 10001 [(370,p 0x36b94941120e61a68a41842082102),(463,p 0x36b94941120e61a68841842082102),(371,p 0x2e992941120e61a68841842082102),(1018,p 0x2e99294111ce61a2108),(371,p 0x2a99294111ce61a2108),(1018,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step51376 : Forces 14 118 12 [1,3,0,9,0,5,0,6,0,0,7,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step51377 : Forces 14 118 12 [1,3,11,9,0,5,0,6,0,0,7,8,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step51378 : Forces 14 118 12 [1,3,0,9,11,5,0,6,0,0,7,8,2] [] Required := by
  refine priced 10003 [(93,p 0x1b6cd4a0a94730939441c834618830c2),(555,p 0x1b6cc4a0a92730939441c834618830c2),(93,p 0x1b5ca4a0990730839439c824418820c2),(278,p 0xdaa4a5044839839ca24418820c2)] ?_
  decide +kernel

theorem step51379 : Forces 14 118 12 [1,3,0,9,0,5,11,6,0,0,7,8,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step51380 : Forces 14 118 12 [1,3,0,9,0,5,0,6,11,0,7,8,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step51381 : Forces 14 118 12 [1,3,0,9,0,5,0,6,0,11,7,8,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941528e622414834618830c2),(555,p 0xb94941320e61e394824418820c2),(556,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step27825 : Forces 14 118 11 [1,3,0,9,0,5,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step51376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51377⟩, True.intro⟩, step51378⟩, True.intro⟩, step51379⟩, True.intro⟩, step51380⟩, step51381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14677 : Forces 14 118 10 [1,3,0,9,0,5,0,6,0,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step27825
  decide +kernel

theorem step51382 : Forces 14 118 12 [1,3,0,0,9,5,0,6,0,0,7,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step51383 : Forces 14 118 12 [1,3,11,0,9,5,0,6,0,0,7,8,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step51384 : Forces 14 118 12 [1,3,0,11,9,5,0,6,0,0,7,8,2] [] Required := by
  refine priced 10003 [(93,p 0x1b6cd4a0a94730939441c834618830c2),(555,p 0x1b6cc4a0a92730939441c834618830c2),(93,p 0x1b5ca4a0990730839439c824418820c2),(278,p 0xdaa4a5044839839ca24418820c2)] ?_
  decide +kernel

theorem step51385 : Forces 14 118 12 [1,3,0,0,9,5,11,6,0,0,7,8,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step51386 : Forces 14 118 12 [1,3,0,0,9,5,0,6,11,0,7,8,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step90313 : Forces 14 118 13 [1,3,0,0,9,5,0,6,0,11,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step90314 : Forces 14 118 13 [1,3,12,0,9,5,0,6,0,11,7,8,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90315 : Forces 14 118 13 [1,3,0,12,9,5,0,6,0,11,7,8,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step90316 : Forces 14 118 13 [1,3,0,0,9,5,12,6,0,11,7,8,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step90317 : Forces 14 118 13 [1,3,0,0,9,5,0,6,12,11,7,8,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step51387 : Forces 14 118 12 [1,3,0,0,9,5,0,6,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step90313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90314⟩, step90315⟩, True.intro⟩, True.intro⟩, step90316⟩, True.intro⟩, step90317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27826 : Forces 14 118 11 [1,3,0,0,9,5,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step51382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51383⟩, step51384⟩, True.intro⟩, True.intro⟩, step51385⟩, True.intro⟩, step51386⟩, step51387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14678 : Forces 14 118 10 [1,3,0,0,9,5,0,6,0,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step27826
  decide +kernel

theorem step14679 : Forces 14 118 10 [1,3,0,0,0,5,9,6,0,0,7,8,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step14680 : Forces 14 118 10 [1,3,0,0,0,5,0,6,9,0,7,8,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step14681 : Forces 14 118 10 [1,3,0,0,0,5,0,6,0,9,7,8,2] [] Required := by
  refine priced 10000 [(1333,p 0x1729282241cc3cd24418820c2),(667,p 0x1729282241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step7059 : Forces 14 118 9 [1,3,0,0,0,5,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step14675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14676⟩, step14677⟩, step14678⟩, True.intro⟩, step14679⟩, True.intro⟩, step14680⟩, step14681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3109 : Forces 14 118 8 [1,3,0,0,0,5,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step7052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7053⟩, step7054⟩, step7055⟩, True.intro⟩, step7056⟩, True.intro⟩, step7057⟩, step7058⟩, True.intro⟩, step7059⟩, True.intro⟩
  decide +kernel

theorem step7060 : Forces 14 118 9 [1,3,0,0,0,5,0,6,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step27827 : Forces 14 118 11 [1,3,8,0,0,5,0,6,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step27828 : Forces 14 118 11 [1,3,8,10,0,5,0,6,0,0,0,7,2] [] Required := by
  refine priced 10001 [(488,p 0x6db5ca4a0890730d18a40a51852882942),(1219,p 0xdaaa9294111ce61a2948),(244,p 0x36aa64a50447398314a),(1220,p 0x2eaa64a50447398314a),(975,p 0xbaa4a52)] ?_
  decide +kernel

theorem step27829 : Forces 14 118 11 [1,3,8,0,10,5,0,6,0,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x6db54a4a0990730839468a41852082902),(1,p 0xbaa992940739c2108),(2,p 0x175494a439ce),(1,p 0xbaa4a52)] ?_
  decide +kernel

theorem step27830 : Forces 14 118 11 [1,3,8,0,0,5,10,6,0,0,0,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x36daa525025271e68841842082102),(476,p 0x1b55325281a2108),(952,p 0x55325281a2108)] ?_
  decide +kernel

theorem step27831 : Forces 14 118 11 [1,3,8,0,0,5,0,6,10,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step134651 : Forces 14 118 14 [1,3,8,0,0,5,0,6,0,10,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step134652 : Forces 14 118 14 [1,3,8,13,0,5,0,6,0,10,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step161582 : Forces 14 118 15 [1,3,8,0,13,5,0,6,0,10,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step161583 : Forces 14 118 15 [1,3,8,14,13,5,0,6,0,10,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x1b356a2e5a504c939841ca)] ?_
  decide +kernel

theorem step174102 : Forces 14 118 16 [1,3,8,0,13,5,14,6,0,10,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174103 : Forces 14 118 16 [1,3,8,15,13,5,14,6,0,10,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x1b2d6a2a4a50)] ?_
  decide +kernel

theorem step174104 : Forces 14 118 16 [1,3,8,0,13,5,14,6,15,10,0,7,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step174105 : Forces 14 118 16 [1,3,8,0,13,5,14,6,0,10,15,7,2] [] Required := by
  refine collision 4 7 9 12 32 ?_
  decide +kernel

theorem step161584 : Forces 14 118 15 [1,3,8,0,13,5,14,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step174102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174104⟩, True.intro⟩, step174105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174106 : Forces 14 118 16 [1,3,8,0,13,5,0,6,14,10,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step181009 : Forces 14 118 17 [1,3,8,15,13,5,0,6,14,10,0,7,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step181010 : Forces 14 118 17 [1,3,8,15,13,5,16,6,14,10,0,7,2] [] Required := by
  refine collision 2 5 6 9 36 ?_
  decide +kernel

theorem step181011 : Forces 14 118 17 [1,3,8,15,13,5,0,6,14,10,16,7,2] [] Required := by
  refine collision 2 4 10 12 23 ?_
  decide +kernel

theorem step174107 : Forces 14 118 16 [1,3,8,15,13,5,0,6,14,10,0,7,2] [] Required := by
  refine splitGap ?_ step181009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174108 : Forces 14 118 16 [1,3,8,0,13,5,15,6,14,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step174109 : Forces 14 118 16 [1,3,8,0,13,5,0,6,14,10,15,7,2] [] Required := by
  refine collision 8 10 10 13 24 ?_
  decide +kernel

theorem step161585 : Forces 14 118 15 [1,3,8,0,13,5,0,6,14,10,0,7,2] [] Required := by
  refine splitGap ?_ step174106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174107⟩, True.intro⟩, True.intro⟩, step174108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174110 : Forces 14 118 16 [1,3,8,0,13,5,0,6,0,10,14,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step174111 : Forces 14 118 16 [1,3,8,15,13,5,0,6,0,10,14,7,2] [] Required := by
  refine collision 2 4 10 13 23 ?_
  decide +kernel

theorem step174112 : Forces 14 118 16 [1,3,8,0,13,5,15,6,0,10,14,7,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step174113 : Forces 14 118 16 [1,3,8,0,13,5,0,6,15,10,14,7,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step161586 : Forces 14 118 15 [1,3,8,0,13,5,0,6,0,10,14,7,2] [] Required := by
  refine splitGap ?_ step174110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174111⟩, True.intro⟩, True.intro⟩, step174112⟩, True.intro⟩, step174113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134653 : Forces 14 118 14 [1,3,8,0,13,5,0,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step161582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161583⟩, True.intro⟩, True.intro⟩, step161584⟩, True.intro⟩, step161585⟩, True.intro⟩, step161586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134654 : Forces 14 118 14 [1,3,8,0,0,5,13,6,0,10,0,7,2] [] Required := by
  refine priced 10001 [(1667,p 0xd96b51525281a48841842082102),(1666,p 0x16b59325281a2108),(1667,p 0x5ad625291a2108)] ?_
  decide +kernel

theorem step161587 : Forces 14 118 15 [1,3,8,0,0,5,0,6,13,10,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step161588 : Forces 14 118 15 [1,3,8,14,0,5,0,6,13,10,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xd96b51120e61a2948)] ?_
  decide +kernel

theorem step161589 : Forces 14 118 15 [1,3,8,0,14,5,0,6,13,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step161590 : Forces 14 118 15 [1,3,8,0,0,5,14,6,13,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step161591 : Forces 14 118 15 [1,3,8,0,0,5,0,6,13,10,14,7,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step134655 : Forces 14 118 14 [1,3,8,0,0,5,0,6,13,10,0,7,2] [] Required := by
  refine splitGap ?_ step161587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161588⟩, step161589⟩, True.intro⟩, step161590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134656 : Forces 14 118 14 [1,3,8,0,0,5,0,6,0,10,13,7,2] [] Required := by
  refine priced 10001 [(1429,p 0xa94941120e61a58841842082102),(1428,p 0x2a4a504473986922106)] ?_
  decide +kernel

theorem step90318 : Forces 14 118 13 [1,3,8,0,0,5,0,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step134651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134652⟩, step134653⟩, True.intro⟩, step134654⟩, True.intro⟩, step134655⟩, True.intro⟩, step134656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51388 : Forces 14 118 12 [1,3,8,0,0,5,0,6,0,10,0,7,2] [] Required := by
  refine advance 0 3 ?_ step90318
  decide +kernel

theorem step27832 : Forces 14 118 11 [1,3,8,0,0,5,0,6,0,10,0,7,2] [] Required := by
  refine advance 1 3 ?_ step51388
  decide +kernel

theorem step27833 : Forces 14 118 11 [1,3,8,0,0,5,0,6,0,0,10,7,2] [] Required := by
  refine priced 10002 [(667,p 0x36b94941120e61a68841842082102),(666,p 0x2e99294111ce61a58841842082102),(1334,p 0x2e99294111ce61a2108),(1333,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step14682 : Forces 14 118 10 [1,3,8,0,0,5,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step27827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27828⟩, step27829⟩, True.intro⟩, step27830⟩, True.intro⟩, step27831⟩, step27832⟩, step27833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7061 : Forces 14 118 9 [1,3,8,0,0,5,0,6,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14682
  decide +kernel

theorem step27834 : Forces 14 118 11 [1,3,0,8,0,5,0,6,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step27835 : Forces 14 118 11 [1,3,10,8,0,5,0,6,0,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step27836 : Forces 14 118 11 [1,3,0,8,10,5,0,6,0,0,0,7,2] [] Required := by
  refine priced 87 [(1,p 0x6db6cc4a0a92730939441c834618830c2),(2,p 0x6db6cc4a0a92730839441c834618830c2),(1,p 0x6db6cb4a0a92730839441c834618830c2),(3,p 0x6db6cb4a0a92730839441c834518828c2),(1,p 0x6db5ca4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step27837 : Forces 14 118 11 [1,3,0,8,0,5,10,6,0,0,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e25261e394824418820c2)] ?_
  decide +kernel

theorem step51389 : Forces 14 118 12 [1,3,0,8,0,5,0,6,10,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step51390 : Forces 14 118 12 [1,3,11,8,0,5,0,6,10,0,0,7,2] [] Required := by
  refine priced 10003 [(435,p 0x36d9aa48b520a9473111ca40c51862883142),(217,p 0x6d7294914a41324e61a3148),(870,p 0x6d7294914a4111ce61a2948),(435,p 0x365294447398314a)] ?_
  decide +kernel

theorem step51391 : Forces 14 118 12 [1,3,0,8,11,5,0,6,10,0,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step51392 : Forces 14 118 12 [1,3,0,8,0,5,11,6,10,0,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step51393 : Forces 14 118 12 [1,3,0,8,0,5,0,6,10,11,0,7,2] [] Required := by
  refine priced 10003 [(208,p 0x366ad435691ab41528e626414834618830c2),(313,p 0x366ad435691ab41528e622414834618830c2),(417,p 0x1b356a16b49324e61a314824418820c2),(208,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step90319 : Forces 14 118 13 [1,3,0,8,0,5,0,6,10,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90320 : Forces 14 118 13 [1,3,12,8,0,5,0,6,10,0,11,7,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step90321 : Forces 14 118 13 [1,3,0,8,12,5,0,6,10,0,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step90322 : Forces 14 118 13 [1,3,0,8,0,5,12,6,10,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step90323 : Forces 14 118 13 [1,3,0,8,0,5,0,6,10,12,11,7,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step51394 : Forces 14 118 12 [1,3,0,8,0,5,0,6,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step90319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90320⟩, True.intro⟩, step90321⟩, True.intro⟩, step90322⟩, True.intro⟩, True.intro⟩, step90323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27838 : Forces 14 118 11 [1,3,0,8,0,5,0,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step51389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51390⟩, True.intro⟩, step51391⟩, True.intro⟩, step51392⟩, True.intro⟩, True.intro⟩, step51393⟩, step51394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27839 : Forces 14 118 11 [1,3,0,8,0,5,0,6,0,10,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step51395 : Forces 14 118 12 [1,3,0,8,0,5,0,6,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step51396 : Forces 14 118 12 [1,3,11,8,0,5,0,6,0,0,10,7,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step51397 : Forces 14 118 12 [1,3,0,8,11,5,0,6,0,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step51398 : Forces 14 118 12 [1,3,0,8,0,5,11,6,0,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step51399 : Forces 14 118 12 [1,3,0,8,0,5,0,6,11,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step90324 : Forces 14 118 13 [1,3,0,8,0,5,0,6,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step90325 : Forces 14 118 13 [1,3,12,8,0,5,0,6,0,11,10,7,2] [] Required := by
  refine priced 10000 [(667,p 0x1529282641cc3c62902946),(666,p 0xa94941320e61e3148),(667,p 0xa9494111ce61a3148)] ?_
  decide +kernel

theorem step90326 : Forces 14 118 13 [1,3,0,8,12,5,0,6,0,11,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step90327 : Forces 14 118 13 [1,3,0,8,0,5,12,6,0,11,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step90328 : Forces 14 118 13 [1,3,0,8,0,5,0,6,12,11,10,7,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step51400 : Forces 14 118 12 [1,3,0,8,0,5,0,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step90324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90325⟩, True.intro⟩, step90326⟩, True.intro⟩, step90327⟩, True.intro⟩, step90328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27840 : Forces 14 118 11 [1,3,0,8,0,5,0,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step51395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51396⟩, True.intro⟩, step51397⟩, True.intro⟩, step51398⟩, True.intro⟩, step51399⟩, step51400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14683 : Forces 14 118 10 [1,3,0,8,0,5,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step27834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27835⟩, True.intro⟩, step27836⟩, True.intro⟩, step27837⟩, True.intro⟩, step27838⟩, step27839⟩, step27840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7062 : Forces 14 118 9 [1,3,0,8,0,5,0,6,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14683
  decide +kernel

theorem step27841 : Forces 14 118 11 [1,3,0,0,8,5,0,6,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step27842 : Forces 14 118 11 [1,3,10,0,8,5,0,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step27843 : Forces 14 118 11 [1,3,0,10,8,5,0,6,0,0,0,7,2] [] Required := by
  refine priced 87 [(1,p 0x6db6cc4a0a92730939441c834618830c2),(2,p 0x6db6cc4a0a92730839441c834618830c2),(1,p 0x6db6cb4a0a92730839441c834618830c2),(3,p 0x6db6cb4a0a92730839441c834518828c2),(1,p 0x6db5ca4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step27844 : Forces 14 118 11 [1,3,0,0,8,5,10,6,0,0,0,7,2] [] Required := by
  refine priced 9999 [(345,p 0x6db6cb4a0524e292612929134618830c2),(172,p 0x6db6ca4a0524e252612929134618830c2),(173,p 0xdb2a92940d24318818c2),(1034,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step27845 : Forces 14 118 11 [1,3,0,0,8,5,0,6,10,0,0,7,2] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612729134618830c2),(666,p 0x1b294a1073891c318818c2)] ?_
  decide +kernel

theorem step51401 : Forces 14 118 12 [1,3,0,0,8,5,0,6,0,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step90329 : Forces 14 118 13 [1,3,11,0,8,5,0,6,0,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step90330 : Forces 14 118 13 [1,3,11,12,8,5,0,6,0,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step90331 : Forces 14 118 13 [1,3,11,0,8,5,12,6,0,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step90332 : Forces 14 118 13 [1,3,11,0,8,5,0,6,12,10,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step181012 : Forces 14 118 17 [1,3,11,0,8,5,0,6,0,10,12,7,2] [16] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step181013 : Forces 14 118 17 [1,3,11,16,8,5,0,6,0,10,12,7,2] [] Required := by
  refine collision 0 4 9 13 31 ?_
  decide +kernel

theorem step181014 : Forces 14 118 17 [1,3,11,0,8,5,16,6,0,10,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step181015 : Forces 14 118 17 [1,3,11,0,8,5,0,6,16,10,12,7,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step174114 : Forces 14 118 16 [1,3,11,0,8,5,0,6,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step181012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181013⟩, True.intro⟩, True.intro⟩, step181014⟩, True.intro⟩, step181015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161592 : Forces 14 118 15 [1,3,11,0,8,5,0,6,0,10,12,7,2] [] Required := by
  refine advance 0 3 ?_ step174114
  decide +kernel

theorem step134657 : Forces 14 118 14 [1,3,11,0,8,5,0,6,0,10,12,7,2] [] Required := by
  refine advance 1 3 ?_ step161592
  decide +kernel

theorem step90333 : Forces 14 118 13 [1,3,11,0,8,5,0,6,0,10,12,7,2] [] Required := by
  refine advance 4 6 ?_ step134657
  decide +kernel

theorem step51402 : Forces 14 118 12 [1,3,11,0,8,5,0,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step90329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step90330⟩, True.intro⟩, True.intro⟩, step90331⟩, True.intro⟩, step90332⟩, True.intro⟩, step90333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51403 : Forces 14 118 12 [1,3,0,11,8,5,0,6,0,10,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step51404 : Forces 14 118 12 [1,3,0,0,8,5,11,6,0,10,0,7,2] [] Required := by
  refine priced 10006 [(556,p 0x366ad46cb4a0524e252612929134618830c2),(1111,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step51405 : Forces 14 118 12 [1,3,0,0,8,5,0,6,11,10,0,7,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step90334 : Forces 14 118 13 [1,3,0,0,8,5,0,6,0,10,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step161593 : Forces 14 118 15 [1,3,12,0,8,5,0,6,0,10,11,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step161594 : Forces 14 118 15 [1,3,12,14,8,5,0,6,0,10,11,7,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step161595 : Forces 14 118 15 [1,3,12,0,8,5,14,6,0,10,11,7,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step161596 : Forces 14 118 15 [1,3,12,0,8,5,0,6,14,10,11,7,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step134658 : Forces 14 118 14 [1,3,12,0,8,5,0,6,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step161593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161594⟩, True.intro⟩, True.intro⟩, step161595⟩, True.intro⟩, step161596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90335 : Forces 14 118 13 [1,3,12,0,8,5,0,6,0,10,11,7,2] [] Required := by
  refine advance 4 6 ?_ step134658
  decide +kernel

theorem step90336 : Forces 14 118 13 [1,3,0,12,8,5,0,6,0,10,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step90337 : Forces 14 118 13 [1,3,0,0,8,5,12,6,0,10,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step90338 : Forces 14 118 13 [1,3,0,0,8,5,0,6,12,10,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step51406 : Forces 14 118 12 [1,3,0,0,8,5,0,6,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step90334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90335⟩, step90336⟩, True.intro⟩, True.intro⟩, step90337⟩, True.intro⟩, step90338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27846 : Forces 14 118 11 [1,3,0,0,8,5,0,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step51401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51402⟩, step51403⟩, True.intro⟩, True.intro⟩, step51404⟩, True.intro⟩, step51405⟩, True.intro⟩, step51406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51407 : Forces 14 118 12 [1,3,0,0,8,5,0,6,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step51408 : Forces 14 118 12 [1,3,11,0,8,5,0,6,0,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step51409 : Forces 14 118 12 [1,3,0,11,8,5,0,6,0,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step51410 : Forces 14 118 12 [1,3,0,0,8,5,11,6,0,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step51411 : Forces 14 118 12 [1,3,0,0,8,5,0,6,11,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step90339 : Forces 14 118 13 [1,3,0,0,8,5,0,6,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step161597 : Forces 14 118 15 [1,3,12,0,8,5,0,6,0,11,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step161598 : Forces 14 118 15 [1,3,12,14,8,5,0,6,0,11,10,7,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step161599 : Forces 14 118 15 [1,3,12,0,8,5,14,6,0,11,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step161600 : Forces 14 118 15 [1,3,12,0,8,5,0,6,14,11,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step134659 : Forces 14 118 14 [1,3,12,0,8,5,0,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step161597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161598⟩, True.intro⟩, True.intro⟩, step161599⟩, True.intro⟩, step161600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90340 : Forces 14 118 13 [1,3,12,0,8,5,0,6,0,11,10,7,2] [] Required := by
  refine advance 4 6 ?_ step134659
  decide +kernel

theorem step90341 : Forces 14 118 13 [1,3,0,12,8,5,0,6,0,11,10,7,2] [] Required := by
  refine priced 10003 [(460,p 0x6cd4a0a94730939441c834618830c2),(115,p 0x6cb4a0990730839439c834618830c2),(517,p 0x2a525044839841ca24418820c2)] ?_
  decide +kernel

theorem step90342 : Forces 14 118 13 [1,3,0,0,8,5,12,6,0,11,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step90343 : Forces 14 118 13 [1,3,0,0,8,5,0,6,12,11,10,7,2] [] Required := by
  refine priced 10003 [(180,p 0x1728e614729134618830c2),(541,p 0x1524e612728f34618830c2),(450,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step51412 : Forces 14 118 12 [1,3,0,0,8,5,0,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step90339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90340⟩, step90341⟩, True.intro⟩, True.intro⟩, step90342⟩, True.intro⟩, step90343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27847 : Forces 14 118 11 [1,3,0,0,8,5,0,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step51407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51408⟩, step51409⟩, True.intro⟩, True.intro⟩, step51410⟩, True.intro⟩, step51411⟩, step51412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14684 : Forces 14 118 10 [1,3,0,0,8,5,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step27841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27842⟩, step27843⟩, True.intro⟩, True.intro⟩, step27844⟩, True.intro⟩, step27845⟩, step27846⟩, step27847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7063 : Forces 14 118 9 [1,3,0,0,8,5,0,6,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14684
  decide +kernel

theorem step7064 : Forces 14 118 9 [1,3,0,0,0,5,8,6,0,0,0,7,2] [] Required := by
  refine priced 9999 [(183,p 0xdb6b94940a49c524c44d24418820c2),(639,p 0xdb6a94940949c4a4c44d24418820c2),(228,p 0xdb2a94940949c4a4c44d24418820c2),(92,p 0x6d954a4a04a4e44d24418820c2),(456,p 0x6d954a4a04a4e3cd24418820c2),(91,p 0x36caa4a503cd1c318818c2),(137,p 0x1b5c94a479218c6)] ?_
  decide +kernel

end Pure14L118
