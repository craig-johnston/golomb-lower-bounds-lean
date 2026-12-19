import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5709 : Forces 14 118 9 [1,2,0,0,0,7,0,6,0,0,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5710 : Forces 14 118 9 [1,2,8,0,0,7,0,6,0,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xbaa4a521ce7162108)] ?_
  decide +kernel

theorem step23087 : Forces 14 118 11 [1,2,0,8,0,7,0,6,0,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23088 : Forces 14 118 11 [1,2,10,8,0,7,0,6,0,0,0,5,4] [] Required := by
  refine priced 10000 [(1667,p 0xdaaa9294111ce61a3148),(1666,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step23089 : Forces 14 118 11 [1,2,0,8,10,7,0,6,0,0,0,5,4] [] Required := by
  refine priced 12 [(1,p 0x6db6cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step23090 : Forces 14 118 11 [1,2,0,8,0,7,10,6,0,0,0,5,4] [] Required := by
  refine priced 10003 [(139,p 0x6db6cd4a05a4e292626494834618830c2),(417,p 0x6db5ca4a04a4e252622394824418820c2),(694,p 0x36daa525025271e314824418820c2),(278,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step23091 : Forces 14 118 11 [1,2,0,8,0,7,0,6,10,0,0,5,4] [] Required := by
  refine priced 10004 [(455,p 0x6db35491aa41528e626414834618830c2),(151,p 0x6db2d4914a41324e61e314824418820c2),(379,p 0x6d9294914a41320e61a314824418820c2),(227,p 0x36b94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step23092 : Forces 14 118 11 [1,2,0,8,0,7,0,6,0,10,0,5,4] [] Required := by
  refine priced 10003 [(179,p 0x6cd5a8d9a941528e622414834618830c2),(357,p 0x6cd5a8d96941524e62239482c518828c2),(178,p 0x6cd5a8a94941320e61e31482c518820c2),(536,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step43596 : Forces 14 118 12 [1,2,0,8,0,7,0,6,0,0,10,5,4] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step43597 : Forces 14 118 12 [1,2,11,8,0,7,0,6,0,0,10,5,4] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step43598 : Forces 14 118 12 [1,2,0,8,11,7,0,6,0,0,10,5,4] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step43599 : Forces 14 118 12 [1,2,0,8,0,7,11,6,0,0,10,5,4] [] Required := by
  refine priced 10003 [(278,p 0x1b6cd4a05a4e292626414834618830c2),(278,p 0x1b5ca4a04a4e252622314824418820c2),(277,p 0xdaa525025271e314824418820c2),(556,p 0xcaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step82676 : Forces 14 118 13 [1,2,0,8,0,7,0,6,11,0,10,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82677 : Forces 14 118 13 [1,2,12,8,0,7,0,6,11,0,10,5,4] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step82678 : Forces 14 118 13 [1,2,0,8,12,7,0,6,11,0,10,5,4] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step82679 : Forces 14 118 13 [1,2,0,8,0,7,12,6,11,0,10,5,4] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82680 : Forces 14 118 13 [1,2,0,8,0,7,0,6,11,12,10,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step43600 : Forces 14 118 12 [1,2,0,8,0,7,0,6,11,0,10,5,4] [] Required := by
  refine splitGap ?_ step82676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82677⟩, True.intro⟩, step82678⟩, True.intro⟩, step82679⟩, True.intro⟩, True.intro⟩, step82680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43601 : Forces 14 118 12 [1,2,0,8,0,7,0,6,0,11,10,5,4] [] Required := by
  refine priced 9996 [(180,p 0xd9a941728e626414834618830c2),(90,p 0xd9a941524e622414834618830c2),(45,p 0xd9a941524e622394834618830c2),(90,p 0xd96941524e622394834618830c2),(856,p 0xa94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step23093 : Forces 14 118 11 [1,2,0,8,0,7,0,6,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step43596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43597⟩, True.intro⟩, step43598⟩, True.intro⟩, step43599⟩, True.intro⟩, step43600⟩, step43601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12448 : Forces 14 118 10 [1,2,0,8,0,7,0,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step23087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23088⟩, True.intro⟩, step23089⟩, True.intro⟩, step23090⟩, True.intro⟩, step23091⟩, step23092⟩, step23093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5711 : Forces 14 118 9 [1,2,0,8,0,7,0,6,0,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12448
  decide +kernel

theorem step23094 : Forces 14 118 11 [1,2,0,0,8,7,0,6,0,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step23095 : Forces 14 118 11 [1,2,10,0,8,7,0,6,0,0,0,5,4] [] Required := by
  refine priced 80 [(1,p 0x6db6cb4a0a92730939478c41862083102),(2,p 0x6db6cb4a0a92730839478c41862083102),(1,p 0x6db5ca4a0a92730839478c41862083102),(1,p 0x6db5ca4a0990730839468c41852082902),(18,p 0x32a92948739c2108),(14,p 0x5494a439ce)] ?_
  decide +kernel

theorem step23096 : Forces 14 118 11 [1,2,0,10,8,7,0,6,0,0,0,5,4] [] Required := by
  refine priced 12 [(1,p 0x6db6cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step23097 : Forces 14 118 11 [1,2,0,0,8,7,10,6,0,0,0,5,4] [] Required := by
  refine priced 9996 [(370,p 0x6db6cc4a0524e292614929134618830c2),(741,p 0x1b6d5292812938d24418820c2),(370,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step23098 : Forces 14 118 11 [1,2,0,0,8,7,0,6,10,0,0,5,4] [] Required := by
  refine priced 10003 [(235,p 0x6db35491aa41528e612729134618830c2),(236,p 0x6db354918a41528e612729134618830c2),(235,p 0x6db354918a41524e612728d34618830c2),(78,p 0x36c94a48a52088e730b1c318818c2),(432,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step43602 : Forces 14 118 12 [1,2,0,0,8,7,0,6,0,10,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step43603 : Forces 14 118 12 [1,2,11,0,8,7,0,6,0,10,0,5,4] [] Required := by
  refine priced 10004 [(323,p 0x366ad46cc4a0a92730939478c41862083102),(645,p 0x366ad45ca4a0990730839468a41852082902),(1935,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step43604 : Forces 14 118 12 [1,2,0,11,8,7,0,6,0,10,0,5,4] [] Required := by
  refine priced 9996 [(180,p 0x366ad46cd4a0b94730939441c834618830c2),(90,p 0x366ad46cd4a0a92730839441c834618830c2),(45,p 0x366ad46cd4a0a92730839439c834618830c2),(90,p 0x366ad46cb4a0a92730839439c834618830c2),(856,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step43605 : Forces 14 118 12 [1,2,0,0,8,7,11,6,0,10,0,5,4] [] Required := by
  refine priced 10003 [(351,p 0x366ad46cc4a0524e292612928f34618830c2),(877,p 0xd9ab515292812938d24418820c2),(176,p 0x6cc5a8a9494091c318818c2)] ?_
  decide +kernel

theorem step43606 : Forces 14 118 12 [1,2,0,0,8,7,0,6,11,10,0,5,4] [] Required := by
  refine priced 10003 [(556,p 0x366ad435691ab41528e612728f34618830c2),(555,p 0xd9ab51320e60e728b24418820c2)] ?_
  decide +kernel

theorem step82681 : Forces 14 118 13 [1,2,0,0,8,7,0,6,0,10,11,5,4] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step82682 : Forces 14 118 13 [1,2,12,0,8,7,0,6,0,10,11,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step82683 : Forces 14 118 13 [1,2,0,12,8,7,0,6,0,10,11,5,4] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step82684 : Forces 14 118 13 [1,2,0,0,8,7,12,6,0,10,11,5,4] [] Required := by
  refine priced 9999 [(296,p 0x366a50292712930f2c518828c2),(1111,p 0x15292812938d24418820c2),(149,p 0xa92940b1c318818c2),(74,p 0x99294091c318818c2)] ?_
  decide +kernel

theorem step82685 : Forces 14 118 13 [1,2,0,0,8,7,0,6,12,10,11,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step43607 : Forces 14 118 12 [1,2,0,0,8,7,0,6,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step82681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82682⟩, step82683⟩, True.intro⟩, True.intro⟩, step82684⟩, True.intro⟩, step82685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23099 : Forces 14 118 11 [1,2,0,0,8,7,0,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step43602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43603⟩, step43604⟩, True.intro⟩, True.intro⟩, step43605⟩, True.intro⟩, step43606⟩, True.intro⟩, step43607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23100 : Forces 14 118 11 [1,2,0,0,8,7,0,6,0,0,10,5,4] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step12449 : Forces 14 118 10 [1,2,0,0,8,7,0,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step23094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23095⟩, step23096⟩, True.intro⟩, True.intro⟩, step23097⟩, True.intro⟩, step23098⟩, step23099⟩, step23100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5712 : Forces 14 118 9 [1,2,0,0,8,7,0,6,0,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12449
  decide +kernel

theorem step5713 : Forces 14 118 9 [1,2,0,0,0,7,8,6,0,0,0,5,4] [] Required := by
  refine priced 25 [(1,p 0xdb6d96940a49c524c4d134518828c2),(2,p 0x6db54a4a04a4e3cd24418820c2),(1,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step23101 : Forces 14 118 11 [1,2,0,0,0,7,0,6,8,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step23102 : Forces 14 118 11 [1,2,10,0,0,7,0,6,8,0,0,5,4] [] Required := by
  refine priced 10002 [(497,p 0x6db354918a41528e62678c41862083102),(186,p 0x6d9294914a41324e61e58841842082102),(62,p 0x6d9294914a41120e61a58841842082102),(187,p 0x6d7294914a41120e61a58841842082102),(186,p 0x32a94a4911ce61a2108),(994,p 0x3252941ce7162108),(186,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step23103 : Forces 14 118 11 [1,2,0,10,0,7,0,6,8,0,0,5,4] [] Required := by
  refine priced 10004 [(455,p 0x6db35491aa41528e626414834618830c2),(151,p 0x6db2d4914a41324e61e314824418820c2),(379,p 0x6d9294914a41320e61a314824418820c2),(227,p 0x36b94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step23104 : Forces 14 118 11 [1,2,0,0,10,7,0,6,8,0,0,5,4] [] Required := by
  refine priced 10003 [(235,p 0x6db35491aa41528e612729134618830c2),(236,p 0x6db354918a41528e612729134618830c2),(235,p 0x6db354918a41524e612728d34618830c2),(78,p 0x36c94a48a52088e730b1c318818c2),(432,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step23105 : Forces 14 118 11 [1,2,0,0,0,7,10,6,8,0,0,5,4] [] Required := by
  refine priced 10000 [(247,p 0x6db35491aa40c51c5a8c5533c718838c2),(864,p 0x1b6ca52452903cd24418820c2),(370,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step23106 : Forces 14 118 11 [1,2,0,0,0,7,0,6,8,10,0,5,4] [] Required := by
  refine priced 10001 [(455,p 0x6cd5a86ad235682a51cc4cf34618828c2),(454,p 0x6cd5a86ad22d682a51cc44d2c518828c2)] ?_
  decide +kernel

theorem step43608 : Forces 14 118 12 [1,2,0,0,0,7,0,6,8,0,10,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step43609 : Forces 14 118 12 [1,2,11,0,0,7,0,6,8,0,10,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step82686 : Forces 14 118 13 [1,2,0,11,0,7,0,6,8,0,10,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82687 : Forces 14 118 13 [1,2,12,11,0,7,0,6,8,0,10,5,4] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step82688 : Forces 14 118 13 [1,2,0,11,12,7,0,6,8,0,10,5,4] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step82689 : Forces 14 118 13 [1,2,0,11,0,7,12,6,8,0,10,5,4] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82690 : Forces 14 118 13 [1,2,0,11,0,7,0,6,8,12,10,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step43610 : Forces 14 118 12 [1,2,0,11,0,7,0,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step82686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82687⟩, True.intro⟩, step82688⟩, True.intro⟩, step82689⟩, True.intro⟩, True.intro⟩, step82690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43611 : Forces 14 118 12 [1,2,0,0,11,7,0,6,8,0,10,5,4] [] Required := by
  refine priced 10000 [(370,p 0x1b35491aa41728e612729134618830c2),(124,p 0x1b35491aa41524e612729134618830c2),(62,p 0x1b354918a41524e612729134618830c2),(123,p 0x1b354918a41524e612728f34618830c2),(617,p 0xa52878e73091c318818c2)] ?_
  decide +kernel

theorem step43612 : Forces 14 118 12 [1,2,0,0,0,7,11,6,8,0,10,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cc524529044d24418820c2),(1,p 0x52943491c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step43613 : Forces 14 118 12 [1,2,0,0,0,7,0,6,8,11,10,5,4] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step23107 : Forces 14 118 11 [1,2,0,0,0,7,0,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step43608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43609⟩, step43610⟩, step43611⟩, True.intro⟩, step43612⟩, True.intro⟩, True.intro⟩, step43613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12450 : Forces 14 118 10 [1,2,0,0,0,7,0,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step23101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23102⟩, step23103⟩, step23104⟩, True.intro⟩, step23105⟩, True.intro⟩, True.intro⟩, step23106⟩, step23107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5714 : Forces 14 118 9 [1,2,0,0,0,7,0,6,8,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12450
  decide +kernel

theorem step23108 : Forces 14 118 11 [1,2,0,0,0,7,0,6,0,8,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step43614 : Forces 14 118 12 [1,2,10,0,0,7,0,6,0,8,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step43615 : Forces 14 118 12 [1,2,10,11,0,7,0,6,0,8,0,5,4] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94941120e61e3148),(834,p 0x6cd5a8a9494111ce61a2948),(3333,p 0x12948739c294a)] ?_
  decide +kernel

theorem step159639 : Forces 14 118 15 [1,2,10,0,11,7,0,6,0,8,0,5,4] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step159640 : Forces 14 118 15 [1,2,10,14,11,7,0,6,0,8,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step173261 : Forces 14 118 16 [1,2,10,0,11,7,14,6,0,8,0,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173262 : Forces 14 118 16 [1,2,10,15,11,7,14,6,0,8,0,5,4] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step173263 : Forces 14 118 16 [1,2,10,0,11,7,14,6,15,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step173264 : Forces 14 118 16 [1,2,10,0,11,7,14,6,0,8,15,5,4] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step159641 : Forces 14 118 15 [1,2,10,0,11,7,14,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step173261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173263⟩, True.intro⟩, step173264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159642 : Forces 14 118 15 [1,2,10,0,11,7,0,6,14,8,0,5,4] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step159643 : Forces 14 118 15 [1,2,10,0,11,7,0,6,0,8,14,5,4] [] Required := by
  refine priced 5000 [(769,p 0x54a4a0890730739468841842082102),(385,p 0x2a4a504473982108),(769,p 0x4a52)] ?_
  decide +kernel

theorem step130825 : Forces 14 118 14 [1,2,10,0,11,7,0,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step159639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159640⟩, True.intro⟩, True.intro⟩, step159641⟩, True.intro⟩, step159642⟩, True.intro⟩, step159643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82691 : Forces 14 118 13 [1,2,10,0,11,7,0,6,0,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step130825
  decide +kernel

theorem step43616 : Forces 14 118 12 [1,2,10,0,11,7,0,6,0,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step82691
  decide +kernel

theorem step43617 : Forces 14 118 12 [1,2,10,0,0,7,11,6,0,8,0,5,4] [] Required := by
  refine priced 9998 [(385,p 0x366ad45ca4a0524e25262268a41852082102),(384,p 0x366ad45ca4a0524e25262268841842082102),(769,p 0x1b356a2a525025272268841842082102)] ?_
  decide +kernel

theorem step43618 : Forces 14 118 12 [1,2,10,0,0,7,0,6,11,8,0,5,4] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e62678c41862083102),(555,p 0xd9ab51320e61e58841842082102)] ?_
  decide +kernel

theorem step43619 : Forces 14 118 12 [1,2,10,0,0,7,0,6,0,8,11,5,4] [] Required := by
  refine priced 10001 [(833,p 0xa94941120e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x4a521ce7162108),(2500,p 0x12948739c294a)] ?_
  decide +kernel

theorem step23109 : Forces 14 118 11 [1,2,10,0,0,7,0,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step43614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step43615⟩, step43616⟩, True.intro⟩, step43617⟩, True.intro⟩, step43618⟩, True.intro⟩, step43619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23110 : Forces 14 118 11 [1,2,0,10,0,7,0,6,0,8,0,5,4] [] Required := by
  refine priced 10003 [(179,p 0x6cd5a8d9a941528e622414834618830c2),(357,p 0x6cd5a8d96941524e62239482c518828c2),(178,p 0x6cd5a8a94941320e61e31482c518820c2),(536,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step43620 : Forces 14 118 12 [1,2,0,0,10,7,0,6,0,8,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step82692 : Forces 14 118 13 [1,2,11,0,10,7,0,6,0,8,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step82693 : Forces 14 118 13 [1,2,11,12,10,7,0,6,0,8,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step82694 : Forces 14 118 13 [1,2,11,0,10,7,12,6,0,8,0,5,4] [] Required := by
  refine priced 10002 [(323,p 0x1b356a366250292714930949478c41862083102),(967,p 0x6cd5a8a94940949c68841842082102),(645,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step82695 : Forces 14 118 13 [1,2,11,0,10,7,0,6,12,8,0,5,4] [] Required := by
  refine priced 80 [(2,p 0x1b356a1ab48d5a0a94730939478c41862083102),(3,p 0x1b356a1ab48c5a0a94730939478c41862083102),(1,p 0x1b356a1ab48c5a0a92730939478c41862082902),(3,p 0x365ad44473982108)] ?_
  decide +kernel

theorem step82696 : Forces 14 118 13 [1,2,11,0,10,7,0,6,0,8,12,5,4] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step43621 : Forces 14 118 12 [1,2,11,0,10,7,0,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step82692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82693⟩, True.intro⟩, True.intro⟩, step82694⟩, True.intro⟩, step82695⟩, True.intro⟩, step82696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43622 : Forces 14 118 12 [1,2,0,11,10,7,0,6,0,8,0,5,4] [] Required := by
  refine priced 9996 [(180,p 0x366ad46cd4a0b94730939441c834618830c2),(90,p 0x366ad46cd4a0a92730839441c834618830c2),(45,p 0x366ad46cd4a0a92730839439c834618830c2),(90,p 0x366ad46cb4a0a92730839439c834618830c2),(856,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step43623 : Forces 14 118 12 [1,2,0,0,10,7,11,6,0,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step43624 : Forces 14 118 12 [1,2,0,0,10,7,0,6,11,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step43625 : Forces 14 118 12 [1,2,0,0,10,7,0,6,0,8,11,5,4] [] Required := by
  refine priced 9999 [(360,p 0xd9a941528e612729134618830c2),(541,p 0xa94941120e60e728d24418820c2),(90,p 0xa92941120e60e728d1c318818c2),(721,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23111 : Forces 14 118 11 [1,2,0,0,10,7,0,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step43620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43621⟩, step43622⟩, True.intro⟩, True.intro⟩, step43623⟩, True.intro⟩, step43624⟩, True.intro⟩, step43625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23112 : Forces 14 118 11 [1,2,0,0,0,7,10,6,0,8,0,5,4] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step23113 : Forces 14 118 11 [1,2,0,0,0,7,0,6,10,8,0,5,4] [] Required := by
  refine priced 10001 [(455,p 0x6cd5a86ad235682a51cc4cf34618828c2),(454,p 0x6cd5a86ad22d682a51cc44d2c518828c2)] ?_
  decide +kernel

theorem step23114 : Forces 14 118 11 [1,2,0,0,0,7,0,6,0,8,10,5,4] [] Required := by
  refine priced 10002 [(119,p 0x1b35282e51cc4d134618830c2),(357,p 0x1929282641cc3cd24418820c2),(238,p 0x1729282641cc3cd24418820c2),(357,p 0x1529282641cc3cd24418820c2),(239,p 0x1529282241cc3cd24418820c2),(119,p 0x1529282241cc34d24418820c2),(238,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step12451 : Forces 14 118 10 [1,2,0,0,0,7,0,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step23108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23109⟩, step23110⟩, step23111⟩, True.intro⟩, step23112⟩, True.intro⟩, step23113⟩, True.intro⟩, step23114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5715 : Forces 14 118 9 [1,2,0,0,0,7,0,6,0,8,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12451
  decide +kernel

theorem step23115 : Forces 14 118 11 [1,2,0,0,0,7,0,6,0,0,8,5,4] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step23116 : Forces 14 118 11 [1,2,10,0,0,7,0,6,0,0,8,5,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step43626 : Forces 14 118 12 [1,2,0,10,0,7,0,6,0,0,8,5,4] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step43627 : Forces 14 118 12 [1,2,11,10,0,7,0,6,0,0,8,5,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step43628 : Forces 14 118 12 [1,2,0,10,11,7,0,6,0,0,8,5,4] [] Required := by
  refine priced 10004 [(556,p 0x1b6cd4a0a92730939441c834618830c2),(555,p 0xdaa4a504c839839ca24418820c2)] ?_
  decide +kernel

theorem step43629 : Forces 14 118 12 [1,2,0,10,0,7,11,6,0,0,8,5,4] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step43630 : Forces 14 118 12 [1,2,0,10,0,7,0,6,11,0,8,5,4] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step43631 : Forces 14 118 12 [1,2,0,10,0,7,0,6,0,11,8,5,4] [] Required := by
  refine priced 10002 [(213,p 0xd9a941524e62239482c518828c2),(213,p 0xb94941320e61e314824418820c2),(851,p 0xa94941320e61e314824418820c2),(212,p 0xa94941120e61a314824418818c2),(213,p 0xa9494111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23117 : Forces 14 118 11 [1,2,0,10,0,7,0,6,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step43626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43627⟩, True.intro⟩, step43628⟩, True.intro⟩, step43629⟩, True.intro⟩, step43630⟩, step43631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23118 : Forces 14 118 11 [1,2,0,0,10,7,0,6,0,0,8,5,4] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step23119 : Forces 14 118 11 [1,2,0,0,0,7,10,6,0,0,8,5,4] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step43632 : Forces 14 118 12 [1,2,0,0,0,7,0,6,10,0,8,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step43633 : Forces 14 118 12 [1,2,11,0,0,7,0,6,10,0,8,5,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step82697 : Forces 14 118 13 [1,2,0,11,0,7,0,6,10,0,8,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82698 : Forces 14 118 13 [1,2,12,11,0,7,0,6,10,0,8,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step82699 : Forces 14 118 13 [1,2,0,11,12,7,0,6,10,0,8,5,4] [] Required := by
  refine priced 10003 [(351,p 0xd9aa48d520a94730939441c834618830c2),(351,p 0xd9aa48d520a92730939439c834618830c2),(526,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step82700 : Forces 14 118 13 [1,2,0,11,0,7,12,6,10,0,8,5,4] [] Required := by
  refine priced 8 [(1,p 0x365a92294822314824418820c2),(1,p 0x529418a50e18c4)] ?_
  decide +kernel

theorem step82701 : Forces 14 118 13 [1,2,0,11,0,7,0,6,10,12,8,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step43634 : Forces 14 118 12 [1,2,0,11,0,7,0,6,10,0,8,5,4] [] Required := by
  refine splitGap ?_ step82697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82698⟩, True.intro⟩, step82699⟩, True.intro⟩, step82700⟩, True.intro⟩, True.intro⟩, step82701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43635 : Forces 14 118 12 [1,2,0,0,11,7,0,6,10,0,8,5,4] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa41524e612729134618830c2),(333,p 0x5ca52488e73091c318818c2),(333,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step43636 : Forces 14 118 12 [1,2,0,0,0,7,11,6,10,0,8,5,4] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step43637 : Forces 14 118 12 [1,2,0,0,0,7,0,6,10,11,8,5,4] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step23120 : Forces 14 118 11 [1,2,0,0,0,7,0,6,10,0,8,5,4] [] Required := by
  refine splitGap ?_ step43632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43633⟩, step43634⟩, step43635⟩, True.intro⟩, step43636⟩, True.intro⟩, True.intro⟩, step43637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23121 : Forces 14 118 11 [1,2,0,0,0,7,0,6,0,10,8,5,4] [] Required := by
  refine priced 10002 [(119,p 0x1b35282e51cc4d134618830c2),(357,p 0x1929282641cc3cd24418820c2),(238,p 0x1729282641cc3cd24418820c2),(357,p 0x1529282641cc3cd24418820c2),(239,p 0x1529282241cc3cd24418820c2),(119,p 0x1529282241cc34d24418820c2),(238,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step12452 : Forces 14 118 10 [1,2,0,0,0,7,0,6,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step23115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23116⟩, step23117⟩, step23118⟩, True.intro⟩, step23119⟩, True.intro⟩, step23120⟩, step23121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5716 : Forces 14 118 9 [1,2,0,0,0,7,0,6,0,0,8,5,4] [] Required := by
  refine advance 11 13 ?_ step12452
  decide +kernel

theorem step2426 : Forces 14 118 8 [1,2,0,0,0,7,0,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step5709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5710⟩, step5711⟩, step5712⟩, True.intro⟩, step5713⟩, True.intro⟩, step5714⟩, step5715⟩, step5716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5717 : Forces 14 118 9 [1,2,0,0,0,0,7,6,0,0,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step5718 : Forces 14 118 9 [1,2,8,0,0,0,7,6,0,0,0,5,4] [] Required := by
  refine priced 40 [(2,p 0xdb6a94940a49c9a268a41852082902),(3,p 0xdb6a94940949c89e68841842082102),(1,p 0x6554c94a07962108),(3,p 0x6554c94a06962108),(1,p 0x5d525291a294a),(1,p 0x175494a4294a),(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step23122 : Forces 14 118 11 [1,2,0,8,0,0,7,6,0,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step23123 : Forces 14 118 11 [1,2,10,8,0,0,7,6,0,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step23124 : Forces 14 118 11 [1,2,0,8,10,0,7,6,0,0,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6db64a4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step23125 : Forces 14 118 11 [1,2,0,8,0,10,7,6,0,0,0,5,4] [] Required := by
  refine priced 10003 [(139,p 0x6db6cd4a05a4e292626494834618830c2),(417,p 0x6db5ca4a04a4e252622394824418820c2),(694,p 0x36daa525025271e314824418820c2),(278,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step23126 : Forces 14 118 11 [1,2,0,8,0,0,7,6,10,0,0,5,4] [] Required := by
  refine priced 9999 [(417,p 0x6db354916a40a51c9a241482c518828c2),(416,p 0x6db314916a40a51c9a239482c518828c2),(417,p 0x1b5ca52489a294824418820c2),(417,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23127 : Forces 14 118 11 [1,2,0,8,0,0,7,6,0,10,0,5,4] [] Required := by
  refine priced 10003 [(179,p 0x6cd5a8d9a940a49caa2414834618830c2),(357,p 0x6cd5a8d96940a49c9a239482c518828c2),(178,p 0x6cd5a8a94940949c89e31482c518820c2),(536,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step43638 : Forces 14 118 12 [1,2,0,8,0,0,7,6,0,0,10,5,4] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step43639 : Forces 14 118 12 [1,2,11,8,0,0,7,6,0,0,10,5,4] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step43640 : Forces 14 118 12 [1,2,0,8,11,0,7,6,0,0,10,5,4] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step43641 : Forces 14 118 12 [1,2,0,8,0,11,7,6,0,0,10,5,4] [] Required := by
  refine priced 10000 [(263,p 0x1b5ca4a0524e25262239482c518820c2),(526,p 0x1b5ca4a04a4e252622394824418820c2),(527,p 0x1b54a4a04a4e25261e314824418820c2),(263,p 0xcaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step43642 : Forces 14 118 12 [1,2,0,8,0,0,7,6,11,0,10,5,4] [] Required := by
  refine priced 9999 [(769,p 0x1b354916a40a51c9a241482c518828c2),(513,p 0x5ca52489a294824418820c2)] ?_
  decide +kernel

theorem step43643 : Forces 14 118 12 [1,2,0,8,0,0,7,6,0,11,10,5,4] [] Required := by
  refine priced 33 [(1,p 0xd98940b49c9a239482c518828c2),(4,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step23128 : Forces 14 118 11 [1,2,0,8,0,0,7,6,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step43638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43639⟩, True.intro⟩, step43640⟩, step43641⟩, True.intro⟩, True.intro⟩, step43642⟩, step43643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12453 : Forces 14 118 10 [1,2,0,8,0,0,7,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step23122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23123⟩, True.intro⟩, step23124⟩, step23125⟩, True.intro⟩, True.intro⟩, step23126⟩, step23127⟩, step23128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5719 : Forces 14 118 9 [1,2,0,8,0,0,7,6,0,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12453
  decide +kernel

theorem step23129 : Forces 14 118 11 [1,2,0,0,8,0,7,6,0,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step23130 : Forces 14 118 11 [1,2,10,0,8,0,7,6,0,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step23131 : Forces 14 118 11 [1,2,0,10,8,0,7,6,0,0,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6db64a4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step23132 : Forces 14 118 11 [1,2,0,0,8,10,7,6,0,0,0,5,4] [] Required := by
  refine priced 10003 [(556,p 0x6db5ca4a0524e252612928f2c518828c2),(555,p 0x1b6d5292812938d24418820c2),(556,p 0x1b655252812938b1c318818c2)] ?_
  decide +kernel

theorem step23133 : Forces 14 118 11 [1,2,0,0,8,0,7,6,10,0,0,5,4] [] Required := by
  refine priced 9999 [(476,p 0x6db354916a40a51c992628f2c518828c2),(476,p 0x6db314914a40a51c990628d2c518828c2),(477,p 0x6ca52878c628b1c318818c2)] ?_
  decide +kernel

theorem step23134 : Forces 14 118 11 [1,2,0,0,8,0,7,6,0,10,0,5,4] [] Required := by
  refine priced 10000 [(444,p 0x6cd5a8d96940a49c990628f2c518828c2),(223,p 0x6cd5a8b94940a49c990628f2c518828c2),(666,p 0x6cd5a8a94940949c890628b24418820c2)] ?_
  decide +kernel

theorem step43644 : Forces 14 118 12 [1,2,0,0,8,0,7,6,0,0,10,5,4] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step43645 : Forces 14 118 12 [1,2,11,0,8,0,7,6,0,0,10,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step43646 : Forces 14 118 12 [1,2,0,11,8,0,7,6,0,0,10,5,4] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step43647 : Forces 14 118 12 [1,2,0,0,8,11,7,6,0,0,10,5,4] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step43648 : Forces 14 118 12 [1,2,0,0,8,0,7,6,11,0,10,5,4] [] Required := by
  refine priced 9999 [(417,p 0x1b354918a40a51c992628f2c518828c2),(416,p 0x1b314916a40a51c990628f2c518828c2),(625,p 0xa52878c628b1c318818c2),(209,p 0x294a0c630b1c318818c2)] ?_
  decide +kernel

theorem step43649 : Forces 14 118 12 [1,2,0,0,8,0,7,6,0,11,10,5,4] [] Required := by
  refine priced 10002 [(476,p 0xd96940a49c990628f2c518828c2),(476,p 0xa94940949c890628d24418820c2),(477,p 0xa94940949c88e628b24418820c2)] ?_
  decide +kernel

theorem step23135 : Forces 14 118 11 [1,2,0,0,8,0,7,6,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step43644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43645⟩, step43646⟩, True.intro⟩, step43647⟩, True.intro⟩, True.intro⟩, step43648⟩, step43649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12454 : Forces 14 118 10 [1,2,0,0,8,0,7,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step23129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23130⟩, step23131⟩, True.intro⟩, step23132⟩, True.intro⟩, True.intro⟩, step23133⟩, step23134⟩, step23135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5720 : Forces 14 118 9 [1,2,0,0,8,0,7,6,0,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12454
  decide +kernel

theorem step5721 : Forces 14 118 9 [1,2,0,0,0,8,7,6,0,0,0,5,4] [] Required := by
  refine priced 25 [(1,p 0xdb6d96940a49c524c4d134518828c2),(2,p 0x6db54a4a04a4e3cd24418820c2),(1,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step5722 : Forces 14 118 9 [1,2,0,0,0,0,7,6,8,0,0,5,4] [] Required := by
  refine priced 9999 [(64,p 0xdb66a92354818a3954d12c518828c2),(128,p 0xdb66a922d4814a3934d12c518828c2),(64,p 0xdb66a922d4814a3934cf2c518828c2),(513,p 0xdb662922d4814a39344f2c518828c2),(257,p 0x6d7294914a4133cb24418820c2),(192,p 0x36a94a48f2cb1c318818c2),(128,p 0xd94a50f2cb1c318818c2),(192,p 0xd94a50f2c91c318818c2)] ?_
  decide +kernel

theorem step5723 : Forces 14 118 9 [1,2,0,0,0,0,7,6,0,8,0,5,4] [] Required := by
  refine priced 10002 [(476,p 0xd9ab519292814939344f2c518828c2),(476,p 0xd9ab517292814939144d24418820c2),(477,p 0xd9ab51529281293913cb24418820c2),(476,p 0x294a)] ?_
  decide +kernel

theorem step5724 : Forces 14 118 9 [1,2,0,0,0,0,7,6,0,0,8,5,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step2427 : Forces 14 118 8 [1,2,0,0,0,0,7,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step5717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5718⟩, step5719⟩, step5720⟩, step5721⟩, True.intro⟩, True.intro⟩, step5722⟩, step5723⟩, step5724⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
