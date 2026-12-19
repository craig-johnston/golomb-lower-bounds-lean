import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7562 : Forces 14 118 9 [1,3,0,0,0,6,0,5,0,7,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b2d282a49cc44f34518828c2),(2,p 0x36d9ab51529282641cc3cd24418820c2),(2,p 0xd9ab59325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15602 : Forces 14 118 10 [1,3,8,0,0,6,0,5,0,7,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e62278c41852082902),(2,p 0x1b6cd5a8a94941320e61e68841842082102),(2,p 0x6cd5ac99294111ce61a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15603 : Forces 14 118 10 [1,3,8,9,0,6,0,5,0,7,0,0,2] [] Required := by
  refine priced 16 [(1,p 0xdb66ad46cb4a0a9273111ca40c51852882942),(1,p 0x1b6cd5a8a94941320e61e3148),(1,p 0x6b18)] ?_
  decide +kernel

theorem step15604 : Forces 14 118 10 [1,3,8,0,9,6,0,5,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xdb66ad45cb4a0992730839468c41852082902),(2,p 0xd96b5894a439ce)] ?_
  decide +kernel

theorem step15605 : Forces 14 118 10 [1,3,8,0,0,6,9,5,0,7,0,0,2] [] Required := by
  refine priced 10001 [(556,p 0x6db356a2a525025272268841842082102),(555,p 0x6db356a2a525025271e68841842082102),(556,p 0x6db2d6a2a525025271e58841842082102),(555,p 0x36b96b51525281e2108)] ?_
  decide +kernel

theorem step15606 : Forces 14 118 10 [1,3,8,0,0,6,0,5,9,7,0,0,2] [] Required := by
  refine priced 9998 [(508,p 0xdb66ad435691ab41728e62268c41862083102),(339,p 0xdb66ad42d6916b41528e62268c41852082902),(85,p 0x36d96b51324e61a48841842082102),(85,p 0xd9ab5911ce61a2108),(85,p 0xd96b5911ce61a2108),(1017,p 0x6b18)] ?_
  decide +kernel

theorem step15607 : Forces 14 118 10 [1,3,8,0,0,6,0,5,0,7,9,0,2] [] Required := by
  refine priced 9999 [(41,p 0xd9ac58d628d9a941728e62268c41862083102),(779,p 0xd9ac58d628b96941324e62268a41842082102),(532,p 0xd9ac58d628b94941120e61e68a41842082102),(164,p 0x1b358b2a4a504483986922106),(533,p 0xd630294a)] ?_
  decide +kernel

theorem step15608 : Forces 14 118 10 [1,3,8,0,0,6,0,5,0,7,0,9,2] [] Required := by
  refine collision 1 3 11 13 11 ?_
  decide +kernel

theorem step7563 : Forces 14 118 9 [1,3,8,0,0,6,0,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step15602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15603⟩, step15604⟩, True.intro⟩, step15605⟩, True.intro⟩, step15606⟩, True.intro⟩, step15607⟩, step15608⟩, True.intro⟩
  decide +kernel

theorem step7564 : Forces 14 118 9 [1,3,0,8,0,6,0,5,0,7,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x1b6cd5a8d9a941528e622414834618830c2),(833,p 0x1b6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step15609 : Forces 14 118 10 [1,3,0,0,8,6,0,5,0,7,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e610728f34518828c2),(2,p 0x1b6cd5a8a94941320e60e728d24418820c2),(2,p 0x366ad64c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15610 : Forces 14 118 10 [1,3,9,0,8,6,0,5,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xdb66ad45cb4a0992730839468c41852082902),(2,p 0xd96b5894a439ce)] ?_
  decide +kernel

theorem step15611 : Forces 14 118 10 [1,3,0,9,8,6,0,5,0,7,0,0,2] [] Required := by
  refine priced 82 [(1,p 0xdb66ad46cb4a0a92730839439c834618830c2),(6,p 0xdb66ad46cb4a0a92730839439c834518828c2),(1,p 0xdb66ad45ca4a0890730839439c834518828c2)] ?_
  decide +kernel

theorem step15612 : Forces 14 118 10 [1,3,0,0,8,6,9,5,0,7,0,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step15613 : Forces 14 118 10 [1,3,0,0,8,6,0,5,9,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step15614 : Forces 14 118 10 [1,3,0,0,8,6,0,5,0,7,9,0,2] [] Required := by
  refine priced 10005 [(385,p 0xd9ac58d628d9a941728e612729134618830c2),(769,p 0xd9ac58d628b94941120e610728d24418820c2),(256,p 0x6b181c318818c2)] ?_
  decide +kernel

theorem step29192 : Forces 14 118 11 [1,3,0,0,8,6,0,5,0,7,0,9,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step29193 : Forces 14 118 11 [1,3,10,0,8,6,0,5,0,7,0,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step29194 : Forces 14 118 11 [1,3,0,10,8,6,0,5,0,7,0,9,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad46cc4a0a92730839441c834518828c2),(527,p 0x366ad45cb4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step29195 : Forces 14 118 11 [1,3,0,0,8,6,10,5,0,7,0,9,2] [] Required := by
  refine priced 9997 [(190,p 0x366ad46cd4a06a4e2d2614929344818840c2),(858,p 0xd9ab515292812938d24418820c2),(381,p 0xd96b515252812938b1c318818c2),(95,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step29196 : Forces 14 118 11 [1,3,0,0,8,6,0,5,10,7,0,9,2] [] Required := by
  refine priced 5002 [(115,p 0x366ad435691ab41728e612729134618830c2),(230,p 0x366ad435691ab41524e612729134618830c2),(172,p 0xd5ac88e73091c318818c2),(115,p 0xc5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step29197 : Forces 14 118 11 [1,3,0,0,8,6,0,5,0,7,10,9,2] [] Required := by
  refine priced 10004 [(313,p 0xd9a941528e612728f34618830c2),(937,p 0xb94941120e610728d24418820c2),(156,p 0x54a4a0890730b1c318818c2),(156,p 0x18c6)] ?_
  decide +kernel

theorem step15615 : Forces 14 118 10 [1,3,0,0,8,6,0,5,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step29192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29193⟩, step29194⟩, True.intro⟩, True.intro⟩, step29195⟩, True.intro⟩, step29196⟩, True.intro⟩, step29197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7565 : Forces 14 118 9 [1,3,0,0,8,6,0,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step15609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15610⟩, step15611⟩, True.intro⟩, True.intro⟩, step15612⟩, True.intro⟩, step15613⟩, True.intro⟩, step15614⟩, step15615⟩, True.intro⟩
  decide +kernel

theorem step7566 : Forces 14 118 9 [1,3,0,0,0,6,8,5,0,7,0,0,2] [] Required := by
  refine priced 10001 [(351,p 0x1b6cd5a8b94940a49c4a4c44f2c418820c2),(351,p 0x1b6cd5a8a94940a49c4a4c44d24418820c2),(175,p 0xdb66ad454a4a04a4e44d24418820c2),(527,p 0xdb66ad454a4a04a4e3cd24418820c2),(175,p 0xdb66ad454a4a04a4e3cd24318818c2),(175,p 0x6cb5ac52523c91c318818c2)] ?_
  decide +kernel

theorem step7567 : Forces 14 118 9 [1,3,0,0,0,6,0,5,8,7,0,0,2] [] Required := by
  refine priced 10001 [(617,p 0x1b6cd5a86ad235682e51cc4cf34618830c2),(124,p 0x1b6cd5a86ad235682a51cc3cd34518828c2),(123,p 0x6db2d6a2a49cc34924418820c2)] ?_
  decide +kernel

theorem step7568 : Forces 14 118 9 [1,3,0,0,0,6,0,5,0,7,8,0,2] [] Required := by
  refine priced 10000 [(225,p 0x1b358b1ac51b35282e51cc4d134618830c2),(90,p 0x1b358b1ac51729282641cc44d2c418820c2),(226,p 0x1b358b1ac51729282641cc3cd2c418820c2),(180,p 0x1b358b1ac51729282241cc3cd2c418820c2),(315,p 0x1b358b1ac51729282241cc3cd24418820c2),(90,p 0x1b358b1ac51729282241cc3cd24318818c2),(45,p 0x1b358b1ac51729282241cc3cb24318818c2),(315,p 0x1b358b1ac51529282241cc3cb24318818c2),(46,p 0xd9ac59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step15616 : Forces 14 118 10 [1,3,0,0,0,6,0,5,0,7,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step53914 : Forces 14 118 12 [1,3,9,0,0,6,0,5,0,7,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step53915 : Forces 14 118 12 [1,3,9,11,0,6,0,5,0,7,0,8,2] [] Required := by
  refine priced 9996 [(370,p 0x366ad46cb4a0a9473111ca40c51862883142),(741,p 0x6cd5a8a94941320e61e3148),(370,p 0x6cc5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step162770 : Forces 14 118 15 [1,3,9,0,11,6,0,5,0,7,0,8,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step162771 : Forces 14 118 15 [1,3,9,14,11,6,0,5,0,7,0,8,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step174526 : Forces 14 118 16 [1,3,9,0,11,6,14,5,0,7,0,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174527 : Forces 14 118 16 [1,3,9,15,11,6,14,5,0,7,0,8,2] [] Required := by
  refine priced 10001 [(9,p 0xd9ab51b352816938a498524a),(53,p 0xd9ab51b312816938a498524a),(9,p 0x6cd5a8d98940a49c524c),(22,p 0x6cd5a8d96940a49c524c),(468,p 0x6cd5a8d96940a49c4a4c),(31,p 0x6cd5a8d94940a49c4a4c),(70,p 0x366ad45ca4a0524e),(237,p 0x366ad454a4a04a4e),(343,p 0x1b356a2a5250),(57,p 0x5252)] ?_
  decide +kernel

theorem step174528 : Forces 14 118 16 [1,3,9,0,11,6,14,5,15,7,0,8,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step174529 : Forces 14 118 16 [1,3,9,0,11,6,14,5,0,7,15,8,2] [] Required := by
  refine collision 5 8 10 13 25 ?_
  decide +kernel

theorem step162772 : Forces 14 118 15 [1,3,9,0,11,6,14,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step174526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174528⟩, True.intro⟩, step174529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162773 : Forces 14 118 15 [1,3,9,0,11,6,0,5,14,7,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step174530 : Forces 14 118 16 [1,3,9,0,11,6,0,5,0,7,14,8,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step174531 : Forces 14 118 16 [1,3,9,15,11,6,0,5,0,7,14,8,2] [] Required := by
  refine collision 2 4 10 13 24 ?_
  decide +kernel

theorem step174532 : Forces 14 118 16 [1,3,9,0,11,6,15,5,0,7,14,8,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step174533 : Forces 14 118 16 [1,3,9,0,11,6,0,5,15,7,14,8,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step162774 : Forces 14 118 15 [1,3,9,0,11,6,0,5,0,7,14,8,2] [] Required := by
  refine splitGap ?_ step174530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174531⟩, True.intro⟩, True.intro⟩, step174532⟩, True.intro⟩, step174533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136325 : Forces 14 118 14 [1,3,9,0,11,6,0,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step162770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162771⟩, True.intro⟩, True.intro⟩, step162772⟩, True.intro⟩, step162773⟩, True.intro⟩, step162774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93550 : Forces 14 118 13 [1,3,9,0,11,6,0,5,0,7,0,8,2] [] Required := by
  refine advance 0 3 ?_ step136325
  decide +kernel

theorem step53916 : Forces 14 118 12 [1,3,9,0,11,6,0,5,0,7,0,8,2] [] Required := by
  refine advance 1 3 ?_ step93550
  decide +kernel

theorem step53917 : Forces 14 118 12 [1,3,9,0,0,6,11,5,0,7,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step53918 : Forces 14 118 12 [1,3,9,0,0,6,0,5,11,7,0,8,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad435691ab41528e62268c41862083102),(667,p 0x366ad4316916b41528e62268a41852082902)] ?_
  decide +kernel

theorem step53919 : Forces 14 118 12 [1,3,9,0,0,6,0,5,0,7,11,8,2] [] Required := by
  refine priced 10002 [(1429,p 0xb94941120e61a68841842082102),(1428,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step29198 : Forces 14 118 11 [1,3,9,0,0,6,0,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step53914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53915⟩, step53916⟩, True.intro⟩, step53917⟩, True.intro⟩, step53918⟩, True.intro⟩, step53919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15617 : Forces 14 118 10 [1,3,9,0,0,6,0,5,0,7,0,8,2] [] Required := by
  refine advance 11 13 ?_ step29198
  decide +kernel

theorem step15618 : Forces 14 118 10 [1,3,0,9,0,6,0,5,0,7,0,8,2] [] Required := by
  refine priced 10003 [(159,p 0x6cd5a8d9a941728e626414834618830c2),(238,p 0x6cd5a8d9a941524e622414834618830c2),(793,p 0x6cd5a8a94941320e61e314824418820c2),(80,p 0x6cb5a8a94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step53920 : Forces 14 118 12 [1,3,0,0,9,6,0,5,0,7,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step53921 : Forces 14 118 12 [1,3,11,0,9,6,0,5,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step53922 : Forces 14 118 12 [1,3,0,11,9,6,0,5,0,7,0,8,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46cd4a0a94730939441c834618830c2),(192,p 0x366ad46cb4a0a92730839441c834618830c2),(385,p 0x1b356a2a525044839839ca24418820c2),(192,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step53923 : Forces 14 118 12 [1,3,0,0,9,6,11,5,0,7,0,8,2] [] Required := by
  refine priced 9999 [(231,p 0x366ad46cd4a05a4e292614929134618830c2),(1112,p 0xd9ab515292812938d24418820c2),(46,p 0xd96b515292812938b1c318818c2),(139,p 0x2d6b264a501c318818c2)] ?_
  decide +kernel

theorem step53924 : Forces 14 118 12 [1,3,0,0,9,6,0,5,11,7,0,8,2] [] Required := by
  refine priced 10004 [(753,p 0x366ad435691ab41528e612728f34618830c2),(215,p 0x6cb5a888e73091c318818c2),(107,p 0x2d6b1e39cc1c318818c2)] ?_
  decide +kernel

theorem step93551 : Forces 14 118 13 [1,3,0,0,9,6,0,5,0,7,11,8,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step93552 : Forces 14 118 13 [1,3,12,0,9,6,0,5,0,7,11,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step93553 : Forces 14 118 13 [1,3,0,12,9,6,0,5,0,7,11,8,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step93554 : Forces 14 118 13 [1,3,0,0,9,6,12,5,0,7,11,8,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step93555 : Forces 14 118 13 [1,3,0,0,9,6,0,5,12,7,11,8,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step53925 : Forces 14 118 12 [1,3,0,0,9,6,0,5,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step93551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93552⟩, step93553⟩, True.intro⟩, True.intro⟩, step93554⟩, True.intro⟩, step93555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29199 : Forces 14 118 11 [1,3,0,0,9,6,0,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step53920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53921⟩, step53922⟩, True.intro⟩, True.intro⟩, step53923⟩, True.intro⟩, step53924⟩, True.intro⟩, step53925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15619 : Forces 14 118 10 [1,3,0,0,9,6,0,5,0,7,0,8,2] [] Required := by
  refine advance 11 13 ?_ step29199
  decide +kernel

theorem step15620 : Forces 14 118 10 [1,3,0,0,0,6,9,5,0,7,0,8,2] [] Required := by
  refine priced 9998 [(385,p 0x6cd5a8b94940a49c4a4c44f2c418820c2),(384,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(769,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step15621 : Forces 14 118 10 [1,3,0,0,0,6,0,5,9,7,0,8,2] [] Required := by
  refine priced 9998 [(664,p 0x6cd5a86ad235682e51cc4cf34618830c2),(41,p 0x6cd5a86ad235682a51cc3cd34518828c2),(166,p 0x1b2d6a2649cc34924418820c2),(208,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step15622 : Forces 14 118 10 [1,3,0,0,0,6,0,5,0,7,9,8,2] [] Required := by
  refine priced 10000 [(1333,p 0x1729282241cc3cd24418820c2),(667,p 0x1729282241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step7569 : Forces 14 118 9 [1,3,0,0,0,6,0,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step15616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15617⟩, step15618⟩, step15619⟩, True.intro⟩, step15620⟩, True.intro⟩, step15621⟩, True.intro⟩, step15622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3243 : Forces 14 118 8 [1,3,0,0,0,6,0,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step7562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7563⟩, step7564⟩, step7565⟩, True.intro⟩, step7566⟩, True.intro⟩, step7567⟩, True.intro⟩, step7568⟩, step7569⟩, True.intro⟩
  decide +kernel

theorem step7570 : Forces 14 118 9 [1,3,0,0,0,6,0,5,0,0,7,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d282a49cc44f34518828c2),(2,p 0x366b166d529282641cc3cd24418820c2),(2,p 0x366b1655325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7571 : Forces 14 118 9 [1,3,8,0,0,6,0,5,0,0,7,0,2] [] Required := by
  refine priced 10003 [(106,p 0x1b358b36d9a941728e62678c41862083102),(320,p 0x1b358b36d96941324e62268c41862083102),(319,p 0x1b358b36b96941324e62268a41842082102),(106,p 0x1b358b36b94941320e61e68841842082102),(958,p 0x6cd62cba64a504473986922106)] ?_
  decide +kernel

theorem step15623 : Forces 14 118 10 [1,3,0,8,0,6,0,5,0,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e622394834518828c2),(2,p 0x1b358b36a94941320e61e314824418820c2),(2,p 0x6cd62caa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15624 : Forces 14 118 10 [1,3,9,8,0,6,0,5,0,0,7,0,2] [] Required := by
  refine priced 10000 [(593,p 0xd9ac59b6cb4a099273111ca40a51852882942),(85,p 0x366b166d72d282649cc3c62902946),(169,p 0x1b358b36b94941324e61e3148),(170,p 0x1b358b36b92941320e61e3148),(593,p 0x1b358b2e99294111ce61a2948),(85,p 0x6cd62c992940739c294a)] ?_
  decide +kernel

theorem step15625 : Forces 14 118 10 [1,3,0,8,9,6,0,5,0,0,7,0,2] [] Required := by
  refine priced 23 [(1,p 0xd9ac59b6cb4a0a92730939441c83c618830c2),(1,p 0xd9ac59b6cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step15626 : Forces 14 118 10 [1,3,0,8,0,6,9,5,0,0,7,0,2] [] Required := by
  refine priced 10000 [(886,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(380,p 0xd9ac59b5ca4a04a4e25261e314824418820c2),(126,p 0x6cd62cdaa525025271e314824418820c2),(127,p 0x6cd62cbaa4a5025271a294824418820c2)] ?_
  decide +kernel

theorem step15627 : Forces 14 118 10 [1,3,0,8,0,6,0,5,9,0,7,0,2] [] Required := by
  refine priced 10003 [(321,p 0xd9ac59b35491aa41728e626414834618830c2),(149,p 0xd9ac59b354916a41524e626414834618830c2),(43,p 0xd9ac5972d4914a41324e61e314824418820c2),(641,p 0xd9ac5972d4914a41320e61a314824418820c2),(43,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step15628 : Forces 14 118 10 [1,3,0,8,0,6,0,5,0,9,7,0,2] [] Required := by
  refine priced 10003 [(323,p 0xd9ac58d628d9a941728e626414834618830c2),(322,p 0xd9ac58d628b94941320e61e31482c418820c2),(323,p 0xd9ac58d628a94941320e61e314824418820c2),(322,p 0xd9ac58d628a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step29200 : Forces 14 118 11 [1,3,0,8,0,6,0,5,0,0,7,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step29201 : Forces 14 118 11 [1,3,10,8,0,6,0,5,0,0,7,9,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step29202 : Forces 14 118 11 [1,3,0,8,10,6,0,5,0,0,7,9,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step29203 : Forces 14 118 11 [1,3,0,8,0,6,10,5,0,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step93556 : Forces 14 118 13 [1,3,0,8,0,6,0,5,10,0,7,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93557 : Forces 14 118 13 [1,3,12,8,0,6,0,5,10,0,7,9,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step93558 : Forces 14 118 13 [1,3,0,8,12,6,0,5,10,0,7,9,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step93559 : Forces 14 118 13 [1,3,0,8,0,6,12,5,10,0,7,9,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step93560 : Forces 14 118 13 [1,3,0,8,0,6,0,5,10,12,7,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step53926 : Forces 14 118 12 [1,3,0,8,0,6,0,5,10,0,7,9,2] [] Required := by
  refine splitGap ?_ step93556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93557⟩, True.intro⟩, step93558⟩, True.intro⟩, step93559⟩, True.intro⟩, True.intro⟩, step93560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29204 : Forces 14 118 11 [1,3,0,8,0,6,0,5,10,0,7,9,2] [] Required := by
  refine advance 11 13 ?_ step53926
  decide +kernel

theorem step29205 : Forces 14 118 11 [1,3,0,8,0,6,0,5,0,10,7,9,2] [] Required := by
  refine priced 9997 [(61,p 0xd9a941728e622414834618830c2),(307,p 0xd9a941524e622414834618830c2),(61,p 0xd9a941524e62241482c418820c2),(859,p 0xa94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step15629 : Forces 14 118 10 [1,3,0,8,0,6,0,5,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step29200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29201⟩, True.intro⟩, step29202⟩, True.intro⟩, step29203⟩, True.intro⟩, step29204⟩, step29205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7572 : Forces 14 118 9 [1,3,0,8,0,6,0,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step15623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15624⟩, True.intro⟩, step15625⟩, True.intro⟩, step15626⟩, True.intro⟩, step15627⟩, step15628⟩, True.intro⟩, step15629⟩, True.intro⟩
  decide +kernel

theorem step15630 : Forces 14 118 10 [1,3,0,0,8,6,0,5,0,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e610728f34518828c2),(2,p 0x1b358b36a94941320e60e728d24418820c2),(2,p 0xd9ac5954c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15631 : Forces 14 118 10 [1,3,9,0,8,6,0,5,0,0,7,0,2] [] Required := by
  refine priced 10001 [(49,p 0xd9ac59b6cd4a0b94730939488c41862083102),(194,p 0xd9ac59b6cd4a0a92730939468c41862083102),(679,p 0xd9ac59b5cb4a0990730839468a41852082902),(437,p 0x6cd62cba64a504473982108),(437,p 0x6cd62caa64a504473982108)] ?_
  decide +kernel

theorem step15632 : Forces 14 118 10 [1,3,0,9,8,6,0,5,0,0,7,0,2] [] Required := by
  refine priced 23 [(1,p 0xd9ac59b6cb4a0a92730939441c83c618830c2),(1,p 0xd9ac59b6cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step15633 : Forces 14 118 10 [1,3,0,0,8,6,9,5,0,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step15634 : Forces 14 118 10 [1,3,0,0,8,6,0,5,9,0,7,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step15635 : Forces 14 118 10 [1,3,0,0,8,6,0,5,0,9,7,0,2] [] Required := by
  refine priced 7 [(1,p 0xd9ac58d628b96941320e610728d2c418820c2)] ?_
  decide +kernel

theorem step29206 : Forces 14 118 11 [1,3,0,0,8,6,0,5,0,0,7,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step29207 : Forces 14 118 11 [1,3,10,0,8,6,0,5,0,0,7,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step29208 : Forces 14 118 11 [1,3,0,10,8,6,0,5,0,0,7,9,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step29209 : Forces 14 118 11 [1,3,0,0,8,6,10,5,0,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step29210 : Forces 14 118 11 [1,3,0,0,8,6,0,5,10,0,7,9,2] [] Required := by
  refine priced 5002 [(115,p 0x1b35491aa41728e612729134618830c2),(230,p 0x1b35491aa41524e612729134618830c2),(172,p 0xa52888e73091c318818c2),(115,p 0xa52839ce1c318818c2)] ?_
  decide +kernel

theorem step93561 : Forces 14 118 13 [1,3,0,0,8,6,0,5,0,10,7,9,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step93562 : Forces 14 118 13 [1,3,12,0,8,6,0,5,0,10,7,9,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step93563 : Forces 14 118 13 [1,3,0,12,8,6,0,5,0,10,7,9,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step93564 : Forces 14 118 13 [1,3,0,0,8,6,12,5,0,10,7,9,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step93565 : Forces 14 118 13 [1,3,0,0,8,6,0,5,12,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step53927 : Forces 14 118 12 [1,3,0,0,8,6,0,5,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step93561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93562⟩, step93563⟩, True.intro⟩, True.intro⟩, step93564⟩, True.intro⟩, step93565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29211 : Forces 14 118 11 [1,3,0,0,8,6,0,5,0,10,7,9,2] [] Required := by
  refine advance 11 13 ?_ step53927
  decide +kernel

theorem step15636 : Forces 14 118 10 [1,3,0,0,8,6,0,5,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step29206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29207⟩, step29208⟩, True.intro⟩, True.intro⟩, step29209⟩, True.intro⟩, step29210⟩, step29211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7573 : Forces 14 118 9 [1,3,0,0,8,6,0,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step15630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15631⟩, step15632⟩, True.intro⟩, True.intro⟩, step15633⟩, True.intro⟩, step15634⟩, step15635⟩, True.intro⟩, step15636⟩, True.intro⟩
  decide +kernel

theorem step7574 : Forces 14 118 9 [1,3,0,0,0,6,8,5,0,0,7,0,2] [] Required := by
  refine priced 9999 [(76,p 0x1b358b36d9a940d49c5a4c55344818840c2),(229,p 0x1b358b36c96940a49c4a4c4512c418820c2),(39,p 0x1b358b36b94940949c4a4c4512c418820c2),(229,p 0x1b358b36b94940949c4a4c44f24418820c2),(648,p 0xd9ac59b54a4a04a4e3cd24418820c2),(497,p 0x6cd62caa64a503491c318818c2)] ?_
  decide +kernel

theorem step15637 : Forces 14 118 10 [1,3,0,0,0,6,0,5,8,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a49cc44f34518828c2),(2,p 0x1b358b36529229482641cc3cd24418820c2),(2,p 0x366b16294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15638 : Forces 14 118 10 [1,3,9,0,0,6,0,5,8,0,7,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step15639 : Forces 14 118 10 [1,3,0,9,0,6,0,5,8,0,7,0,2] [] Required := by
  refine priced 10003 [(321,p 0xd9ac59b35491aa41728e626414834618830c2),(149,p 0xd9ac59b354916a41524e626414834618830c2),(43,p 0xd9ac5972d4914a41324e61e314824418820c2),(641,p 0xd9ac5972d4914a41320e61a314824418820c2),(43,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step15640 : Forces 14 118 10 [1,3,0,0,9,6,0,5,8,0,7,0,2] [] Required := by
  refine priced 10002 [(43,p 0xd9ac59b35491aa41728e612729134618830c2),(433,p 0xd9ac59b35491aa41728e612728f34618830c2),(217,p 0xd9ac59b354916a41324e612728f34618830c2),(43,p 0xd9ac59b2d4914a41324e612728f34618830c2),(390,p 0xd9ac58a52888e73091c318818c2)] ?_
  decide +kernel

theorem step15641 : Forces 14 118 10 [1,3,0,0,0,6,9,5,8,0,7,0,2] [] Required := by
  refine priced 10000 [(247,p 0xd9ac59b35491aa40c51c5a8c5533c718838c2),(864,p 0x366b166ca52452903cd24418820c2),(370,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step15642 : Forces 14 118 10 [1,3,0,0,0,6,0,5,8,9,7,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a49cc44f34518828c2),(2,p 0x366b16358a2641cc3cd24418820c2),(2,p 0x1b358b2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step29212 : Forces 14 118 11 [1,3,0,0,0,6,0,5,8,0,7,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29213 : Forces 14 118 11 [1,3,10,0,0,6,0,5,8,0,7,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step93566 : Forces 14 118 13 [1,3,0,10,0,6,0,5,8,0,7,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93567 : Forces 14 118 13 [1,3,12,10,0,6,0,5,8,0,7,9,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step93568 : Forces 14 118 13 [1,3,0,10,12,6,0,5,8,0,7,9,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step93569 : Forces 14 118 13 [1,3,0,10,0,6,12,5,8,0,7,9,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step93570 : Forces 14 118 13 [1,3,0,10,0,6,0,5,8,12,7,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step53928 : Forces 14 118 12 [1,3,0,10,0,6,0,5,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step93566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93567⟩, True.intro⟩, step93568⟩, True.intro⟩, step93569⟩, True.intro⟩, True.intro⟩, step93570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29214 : Forces 14 118 11 [1,3,0,10,0,6,0,5,8,0,7,9,2] [] Required := by
  refine advance 11 13 ?_ step53928
  decide +kernel

theorem step29215 : Forces 14 118 11 [1,3,0,0,10,6,0,5,8,0,7,9,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step29216 : Forces 14 118 11 [1,3,0,0,0,6,10,5,8,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step29217 : Forces 14 118 11 [1,3,0,0,0,6,0,5,8,10,7,9,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step15643 : Forces 14 118 10 [1,3,0,0,0,6,0,5,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step29212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29213⟩, step29214⟩, step29215⟩, True.intro⟩, step29216⟩, True.intro⟩, True.intro⟩, step29217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7575 : Forces 14 118 9 [1,3,0,0,0,6,0,5,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step15637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15638⟩, step15639⟩, step15640⟩, True.intro⟩, step15641⟩, True.intro⟩, True.intro⟩, step15642⟩, True.intro⟩, step15643⟩, True.intro⟩
  decide +kernel

theorem step7576 : Forces 14 118 9 [1,3,0,0,0,6,0,5,0,8,7,0,2] [] Required := by
  refine priced 10000 [(225,p 0x1b358b1ac51b35282e51cc4d134618830c2),(90,p 0x1b358b1ac51729282641cc44d2c418820c2),(226,p 0x1b358b1ac51729282641cc3cd2c418820c2),(180,p 0x1b358b1ac51729282241cc3cd2c418820c2),(315,p 0x1b358b1ac51729282241cc3cd24418820c2),(90,p 0x1b358b1ac51729282241cc3cd24318818c2),(45,p 0x1b358b1ac51729282241cc3cb24318818c2),(315,p 0x1b358b1ac51529282241cc3cb24318818c2),(46,p 0xd9ac59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step15644 : Forces 14 118 10 [1,3,0,0,0,6,0,5,0,0,7,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step15645 : Forces 14 118 10 [1,3,9,0,0,6,0,5,0,0,7,8,2] [] Required := by
  refine priced 10001 [(370,p 0x36b94941120e61a68a41842082102),(463,p 0x36b94941120e61a68841842082102),(371,p 0x2e992941120e61a68841842082102),(1018,p 0x2e99294111ce61a2108),(371,p 0x2a99294111ce61a2108),(1018,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step53929 : Forces 14 118 12 [1,3,0,9,0,6,0,5,0,0,7,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step53930 : Forces 14 118 12 [1,3,11,9,0,6,0,5,0,0,7,8,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step53931 : Forces 14 118 12 [1,3,0,9,11,6,0,5,0,0,7,8,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step53932 : Forces 14 118 12 [1,3,0,9,0,6,11,5,0,0,7,8,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step93571 : Forces 14 118 13 [1,3,0,9,0,6,0,5,11,0,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93572 : Forces 14 118 13 [1,3,12,9,0,6,0,5,11,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step93573 : Forces 14 118 13 [1,3,0,9,12,6,0,5,11,0,7,8,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step93574 : Forces 14 118 13 [1,3,0,9,0,6,12,5,11,0,7,8,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step93575 : Forces 14 118 13 [1,3,0,9,0,6,0,5,11,12,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step53933 : Forces 14 118 12 [1,3,0,9,0,6,0,5,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step93571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93572⟩, True.intro⟩, step93573⟩, True.intro⟩, step93574⟩, True.intro⟩, True.intro⟩, step93575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53934 : Forces 14 118 12 [1,3,0,9,0,6,0,5,0,11,7,8,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step29218 : Forces 14 118 11 [1,3,0,9,0,6,0,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step53929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53930⟩, True.intro⟩, step53931⟩, True.intro⟩, step53932⟩, True.intro⟩, step53933⟩, step53934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15646 : Forces 14 118 10 [1,3,0,9,0,6,0,5,0,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step29218
  decide +kernel

theorem step15647 : Forces 14 118 10 [1,3,0,0,9,6,0,5,0,0,7,8,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step15648 : Forces 14 118 10 [1,3,0,0,0,6,9,5,0,0,7,8,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step53935 : Forces 14 118 12 [1,3,0,0,0,6,0,5,9,0,7,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step53936 : Forces 14 118 12 [1,3,11,0,0,6,0,5,9,0,7,8,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step93576 : Forces 14 118 13 [1,3,0,11,0,6,0,5,9,0,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93577 : Forces 14 118 13 [1,3,12,11,0,6,0,5,9,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step93578 : Forces 14 118 13 [1,3,0,11,12,6,0,5,9,0,7,8,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step93579 : Forces 14 118 13 [1,3,0,11,0,6,12,5,9,0,7,8,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step93580 : Forces 14 118 13 [1,3,0,11,0,6,0,5,9,12,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step53937 : Forces 14 118 12 [1,3,0,11,0,6,0,5,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step93576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93577⟩, True.intro⟩, step93578⟩, True.intro⟩, step93579⟩, True.intro⟩, True.intro⟩, step93580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53938 : Forces 14 118 12 [1,3,0,0,11,6,0,5,9,0,7,8,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step53939 : Forces 14 118 12 [1,3,0,0,0,6,11,5,9,0,7,8,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step53940 : Forces 14 118 12 [1,3,0,0,0,6,0,5,9,11,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29219 : Forces 14 118 11 [1,3,0,0,0,6,0,5,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step53935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53936⟩, step53937⟩, step53938⟩, True.intro⟩, step53939⟩, True.intro⟩, True.intro⟩, step53940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15649 : Forces 14 118 10 [1,3,0,0,0,6,0,5,9,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step29219
  decide +kernel

theorem step15650 : Forces 14 118 10 [1,3,0,0,0,6,0,5,0,9,7,8,2] [] Required := by
  refine priced 10000 [(1333,p 0x1729282241cc3cd24418820c2),(667,p 0x1729282241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step7577 : Forces 14 118 9 [1,3,0,0,0,6,0,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step15644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15645⟩, step15646⟩, step15647⟩, True.intro⟩, step15648⟩, True.intro⟩, step15649⟩, step15650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3244 : Forces 14 118 8 [1,3,0,0,0,6,0,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step7570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7571⟩, step7572⟩, step7573⟩, True.intro⟩, step7574⟩, True.intro⟩, step7575⟩, step7576⟩, True.intro⟩, step7577⟩, True.intro⟩
  decide +kernel

theorem step7578 : Forces 14 118 9 [1,3,0,0,0,6,0,5,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

end Pure14L118
