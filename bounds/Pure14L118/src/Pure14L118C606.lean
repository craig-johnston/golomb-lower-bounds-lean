import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34558 : Forces 14 118 11 [1,4,0,0,0,3,0,0,9,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step65960 : Forces 14 118 12 [1,4,10,0,0,3,0,0,9,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step65961 : Forces 14 118 12 [1,4,10,11,0,3,0,0,9,7,0,6,2] [] Required := by
  refine priced 10000 [(519,p 0x366ad435692ea9473111ca40c51862883142),(130,p 0x6cd5a86ad255324e61e3148),(390,p 0x6cd5a85ad255324e61e3148),(130,p 0x6cd5a85ad255120e61e3148)] ?_
  decide +kernel

theorem step65962 : Forces 14 118 12 [1,4,10,0,11,3,0,0,9,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step65963 : Forces 14 118 12 [1,4,10,0,0,3,11,0,9,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step65964 : Forces 14 118 12 [1,4,10,0,0,3,0,11,9,7,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e62678c41862083102),(527,p 0x1b356a16b49324e61e68841842082102)] ?_
  decide +kernel

theorem step65965 : Forces 14 118 12 [1,4,10,0,0,3,0,0,9,7,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e62278c41852082902),(2,p 0x55320e61e68841842082102),(2,p 0x4d11ce61a2108)] ?_
  decide +kernel

theorem step34559 : Forces 14 118 11 [1,4,10,0,0,3,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step65960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65961⟩, step65962⟩, True.intro⟩, step65963⟩, step65964⟩, True.intro⟩, True.intro⟩, step65965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34560 : Forces 14 118 11 [1,4,0,10,0,3,0,0,9,7,0,6,2] [] Required := by
  refine priced 204 [(1,p 0x6cd5a86ad26d528e626414834618830c2),(9,p 0x6cd5a86ad25d528e622394834618830c2),(2,p 0x6cd5a86ad255324e61e394824418820c2),(4,p 0x6cd5a85ad255324e61e314824418820c2),(8,p 0x6cd5a85ad255320e61e314824418820c2)] ?_
  decide +kernel

theorem step34561 : Forces 14 118 11 [1,4,0,0,10,3,0,0,9,7,0,6,2] [] Required := by
  refine priced 10004 [(345,p 0x6cd5a86ad26d528e612728f34618830c2),(345,p 0x6cd5a86ad25d528e612728f34618830c2),(115,p 0x6cd5a86ad255320e60e728d24418820c2),(344,p 0x365ad444f1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step65966 : Forces 14 118 12 [1,4,0,0,0,3,10,0,9,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step65967 : Forces 14 118 12 [1,4,11,0,0,3,10,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step65968 : Forces 14 118 12 [1,4,0,11,0,3,10,0,9,7,0,6,2] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692e520e290622394834618830c2),(233,p 0x366ad435692a4a0e25061e39482c418820c2),(465,p 0x366ad42d692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step112688 : Forces 14 118 13 [1,4,0,0,11,3,10,0,9,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step112689 : Forces 14 118 13 [1,4,12,0,11,3,10,0,9,7,0,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step112690 : Forces 14 118 13 [1,4,0,12,11,3,10,0,9,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step112691 : Forces 14 118 13 [1,4,0,0,11,3,10,12,9,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step112692 : Forces 14 118 13 [1,4,0,0,11,3,10,0,9,7,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step65969 : Forces 14 118 12 [1,4,0,0,11,3,10,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step112688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112689⟩, step112690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112691⟩, True.intro⟩, True.intro⟩, step112692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65970 : Forces 14 118 12 [1,4,0,0,0,3,10,11,9,7,0,6,2] [] Required := by
  refine priced 9997 [(714,p 0xd9ab50d5a45ad044f34518828c2),(357,p 0x6cd5a862d244d24418820c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step65971 : Forces 14 118 12 [1,4,0,0,0,3,10,0,9,7,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step34562 : Forces 14 118 11 [1,4,0,0,0,3,10,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step65966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65967⟩, step65968⟩, step65969⟩, True.intro⟩, True.intro⟩, step65970⟩, True.intro⟩, True.intro⟩, step65971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34563 : Forces 14 118 11 [1,4,0,0,0,3,0,10,9,7,0,6,2] [] Required := by
  refine priced 9998 [(567,p 0x6cd5a86ad235682a51cc4cf34618830c2),(103,p 0x6cd5a86ad22d682a49cc3cd24418820c2),(206,p 0x366ad42d692a49cc3cd24418820c2),(103,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step34564 : Forces 14 118 11 [1,4,0,0,0,3,0,0,9,7,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step18361 : Forces 14 118 10 [1,4,0,0,0,3,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step34558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34559⟩, step34560⟩, step34561⟩, True.intro⟩, step34562⟩, step34563⟩, True.intro⟩, True.intro⟩, step34564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18362 : Forces 14 118 10 [1,4,0,0,0,3,0,0,0,7,9,6,2] [] Required := by
  refine priced 10001 [(308,p 0x36ba641cc3cd24418820c2),(77,p 0x36ba241cc3cd24418820c2),(307,p 0x2eaa241cc3cd24418820c2),(154,p 0x2e9a241cc3cd24418820c2),(846,p 0x2e9a241cc3cd24318818c2),(77,p 0x2e9a241cc34d24318818c2),(154,p 0x2a9a241cc34d24318818c2),(154,p 0x2a89e39cc34d24318818c2)] ?_
  decide +kernel

theorem step18363 : Forces 14 118 10 [1,4,0,0,0,3,0,0,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa49cc44f34518828c2),(2,p 0xdaaaa641cc3cd24418820c2),(2,p 0xaa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step18364 : Forces 14 118 10 [1,4,9,0,0,3,0,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step34565 : Forces 14 118 11 [1,4,0,9,0,3,0,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step34566 : Forces 14 118 11 [1,4,10,9,0,3,0,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step34567 : Forces 14 118 11 [1,4,0,9,10,3,0,0,0,0,7,6,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step34568 : Forces 14 118 11 [1,4,0,9,0,3,10,0,0,0,7,6,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step65972 : Forces 14 118 12 [1,4,0,9,0,3,0,10,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step65973 : Forces 14 118 12 [1,4,11,9,0,3,0,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step65974 : Forces 14 118 12 [1,4,0,9,11,3,0,10,0,0,7,6,2] [] Required := by
  refine priced 10004 [(286,p 0x1b6cd4a0a94730939441c834618830c2),(500,p 0x1b6cb4a0992730839441c834618830c2),(143,p 0xdaa4a5044839839ca24318818c2),(285,p 0x1525291e39cc)] ?_
  decide +kernel

theorem step65975 : Forces 14 118 12 [1,4,0,9,0,3,11,10,0,0,7,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1b5ca4a04a4e252622394824418820c2),(834,p 0x1b5494a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step112693 : Forces 14 118 13 [1,4,0,9,0,3,0,10,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112694 : Forces 14 118 13 [1,4,12,9,0,3,0,10,11,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step112695 : Forces 14 118 13 [1,4,0,9,12,3,0,10,11,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step112696 : Forces 14 118 13 [1,4,0,9,0,3,12,10,11,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112697 : Forces 14 118 13 [1,4,0,9,0,3,0,10,11,12,7,6,2] [] Required := by
  refine priced 4999 [(139,p 0x1528e626414834618830c2),(46,p 0x1324e622394834618830c2),(463,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step65976 : Forces 14 118 12 [1,4,0,9,0,3,0,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step112693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112694⟩, True.intro⟩, step112695⟩, True.intro⟩, step112696⟩, True.intro⟩, True.intro⟩, step112697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65977 : Forces 14 118 12 [1,4,0,9,0,3,0,10,0,11,7,6,2] [] Required := by
  refine priced 10002 [(238,p 0xd9a941528e626414834618830c2),(238,p 0xb94941324e622394824418820c2),(953,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step34569 : Forces 14 118 11 [1,4,0,9,0,3,0,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step65972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65973⟩, True.intro⟩, step65974⟩, True.intro⟩, step65975⟩, True.intro⟩, step65976⟩, step65977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65978 : Forces 14 118 12 [1,4,0,9,0,3,0,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step65979 : Forces 14 118 12 [1,4,11,9,0,3,0,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step65980 : Forces 14 118 12 [1,4,0,9,11,3,0,0,10,0,7,6,2] [] Required := by
  refine priced 9999 [(278,p 0x1b354936a94730939441c834618830c2),(139,p 0x1b35492e992730939441c834618830c2),(416,p 0x1b35492e992730839439c834618830c2),(556,p 0xa52889e39cc)] ?_
  decide +kernel

theorem step65981 : Forces 14 118 12 [1,4,0,9,0,3,11,0,10,0,7,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1b2d49264a0e25061e314824418820c2),(834,p 0x1b2d49264a0e21061e314824418820c2),(833,p 0x8420314a)] ?_
  decide +kernel

theorem step112698 : Forces 14 118 13 [1,4,0,9,0,3,0,11,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112699 : Forces 14 118 13 [1,4,12,9,0,3,0,11,10,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step112700 : Forces 14 118 13 [1,4,0,9,12,3,0,11,10,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step112701 : Forces 14 118 13 [1,4,0,9,0,3,12,11,10,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112702 : Forces 14 118 13 [1,4,0,9,0,3,0,11,10,12,7,6,2] [] Required := by
  refine priced 4999 [(139,p 0x1528e626414834618830c2),(46,p 0x1324e622394834618830c2),(463,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step65982 : Forces 14 118 12 [1,4,0,9,0,3,0,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step112698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112699⟩, True.intro⟩, step112700⟩, True.intro⟩, step112701⟩, True.intro⟩, True.intro⟩, step112702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65983 : Forces 14 118 12 [1,4,0,9,0,3,0,0,10,11,7,6,2] [] Required := by
  refine priced 10001 [(113,p 0x6d528e62a394834618830c2),(440,p 0x5d524e622394834518828c2),(11,p 0x55320e622314824418820c2),(599,p 0x55320e61e314824418820c2),(11,p 0x55120e61e294824318818c2),(130,p 0x113c7398314a1c318818c2),(50,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step34570 : Forces 14 118 11 [1,4,0,9,0,3,0,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step65978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65979⟩, True.intro⟩, step65980⟩, True.intro⟩, step65981⟩, step65982⟩, True.intro⟩, step65983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34571 : Forces 14 118 11 [1,4,0,9,0,3,0,0,0,10,7,6,2] [] Required := by
  refine priced 9996 [(222,p 0x1b6d528e622414834618830c2),(222,p 0x1b5d324e622394824418820c2),(334,p 0x1755120e61e394824418820c2),(333,p 0x1755120e61e314824418820c2),(333,p 0x174d120e61e314824418820c2)] ?_
  decide +kernel

theorem step18365 : Forces 14 118 10 [1,4,0,9,0,3,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step34565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34566⟩, True.intro⟩, step34567⟩, True.intro⟩, step34568⟩, step34569⟩, step34570⟩, step34571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18366 : Forces 14 118 10 [1,4,0,0,9,3,0,0,0,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x154d11ce71218c6)] ?_
  decide +kernel

theorem step18367 : Forces 14 118 10 [1,4,0,0,0,3,9,0,0,0,7,6,2] [] Required := by
  refine priced 10000 [(1081,p 0x6d74c941c4a0c3cf24418820c2),(270,p 0x6d74c841c420c3cd24418820c2),(541,p 0x5d54c841c420c3c91c318818c2),(270,p 0x154c842069218c6),(541,p 0x4a52)] ?_
  decide +kernel

theorem step34572 : Forces 14 118 11 [1,4,0,0,0,3,0,9,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step34573 : Forces 14 118 11 [1,4,10,0,0,3,0,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step65984 : Forces 14 118 12 [1,4,0,10,0,3,0,9,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step65985 : Forces 14 118 12 [1,4,11,10,0,3,0,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step112703 : Forces 14 118 13 [1,4,0,10,11,3,0,9,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step112704 : Forces 14 118 13 [1,4,12,10,11,3,0,9,0,0,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c8),(2,p 0xdaa52504c839839ca),(2,p 0x55325282239cc)] ?_
  decide +kernel

theorem step112705 : Forces 14 118 13 [1,4,0,10,11,3,12,9,0,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112706 : Forces 14 118 13 [1,4,0,10,11,3,0,9,12,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step112707 : Forces 14 118 13 [1,4,0,10,11,3,0,9,0,12,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd4a0a92730839441c834618830c2),(1,p 0x2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step65986 : Forces 14 118 12 [1,4,0,10,11,3,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step112703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112705⟩, True.intro⟩, step112706⟩, step112707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65987 : Forces 14 118 12 [1,4,0,10,0,3,11,9,0,0,7,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1b5ca4a04a4e252622394824418820c2),(834,p 0x1b5494a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step112708 : Forces 14 118 13 [1,4,0,10,0,3,0,9,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112709 : Forces 14 118 13 [1,4,12,10,0,3,0,9,11,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b2d4914a41320e61a3148),(2,p 0x52943c7398314a),(1,p 0x14a50739c314a)] ?_
  decide +kernel

theorem step112710 : Forces 14 118 13 [1,4,0,10,12,3,0,9,11,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step112711 : Forces 14 118 13 [1,4,0,10,0,3,12,9,11,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112712 : Forces 14 118 13 [1,4,0,10,0,3,0,9,11,12,7,6,2] [] Required := by
  refine priced 4999 [(139,p 0x1528e626414834618830c2),(46,p 0x1324e622394834618830c2),(463,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step65988 : Forces 14 118 12 [1,4,0,10,0,3,0,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step112708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112709⟩, True.intro⟩, step112710⟩, True.intro⟩, step112711⟩, True.intro⟩, True.intro⟩, step112712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65989 : Forces 14 118 12 [1,4,0,10,0,3,0,9,0,11,7,6,2] [] Required := by
  refine priced 10002 [(238,p 0xd9a941528e626414834618830c2),(238,p 0xb94941324e622394824418820c2),(953,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step34574 : Forces 14 118 11 [1,4,0,10,0,3,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step65984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65985⟩, True.intro⟩, step65986⟩, True.intro⟩, step65987⟩, True.intro⟩, step65988⟩, step65989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34575 : Forces 14 118 11 [1,4,0,0,10,3,0,9,0,0,7,6,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step34576 : Forces 14 118 11 [1,4,0,0,0,3,10,9,0,0,7,6,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step65990 : Forces 14 118 12 [1,4,0,0,0,3,0,9,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step65991 : Forces 14 118 12 [1,4,11,0,0,3,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step112713 : Forces 14 118 13 [1,4,0,11,0,3,0,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112714 : Forces 14 118 13 [1,4,12,11,0,3,0,9,10,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b2d4914a41320e61a3148),(2,p 0x52943c7398314a),(1,p 0x14a50739c314a)] ?_
  decide +kernel

theorem step112715 : Forces 14 118 13 [1,4,0,11,12,3,0,9,10,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step112716 : Forces 14 118 13 [1,4,0,11,0,3,12,9,10,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112717 : Forces 14 118 13 [1,4,0,11,0,3,0,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step65992 : Forces 14 118 12 [1,4,0,11,0,3,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step112713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112714⟩, True.intro⟩, step112715⟩, True.intro⟩, step112716⟩, True.intro⟩, True.intro⟩, step112717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112718 : Forces 14 118 13 [1,4,0,0,11,3,0,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step112719 : Forces 14 118 13 [1,4,12,0,11,3,0,9,10,0,7,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x5a944473982908),(1111,p 0x16a50739c2908),(2222,p 0x16a50739c2108),(1112,p 0x14a50739c2108),(2222,p 0x739c2108)] ?_
  decide +kernel

theorem step183222 : Forces 14 118 17 [1,4,0,12,11,3,0,9,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step183223 : Forces 14 118 17 [1,4,16,12,11,3,0,9,10,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0xd9aa48b520992730839439c8),(1,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step183224 : Forces 14 118 17 [1,4,0,12,11,3,16,9,10,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step183225 : Forces 14 118 17 [1,4,0,12,11,3,0,9,10,16,7,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step177596 : Forces 14 118 16 [1,4,0,12,11,3,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step183222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183224⟩, True.intro⟩, True.intro⟩, step183225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168063 : Forces 14 118 15 [1,4,0,12,11,3,0,9,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177596
  decide +kernel

theorem step150307 : Forces 14 118 14 [1,4,0,12,11,3,0,9,10,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step168063
  decide +kernel

theorem step112720 : Forces 14 118 13 [1,4,0,12,11,3,0,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step150307
  decide +kernel

theorem step112721 : Forces 14 118 13 [1,4,0,0,11,3,12,9,10,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112722 : Forces 14 118 13 [1,4,0,0,11,3,0,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step65993 : Forces 14 118 12 [1,4,0,0,11,3,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step112718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112719⟩, step112720⟩, True.intro⟩, True.intro⟩, step112721⟩, True.intro⟩, True.intro⟩, step112722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65994 : Forces 14 118 12 [1,4,0,0,0,3,11,9,10,0,7,6,2] [] Required := by
  refine priced 9999 [(1000,p 0x6cb524529044f24418820c2),(333,p 0x6cb52452903cd24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step65995 : Forces 14 118 12 [1,4,0,0,0,3,0,9,10,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step34577 : Forces 14 118 11 [1,4,0,0,0,3,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step65990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65991⟩, step65992⟩, step65993⟩, True.intro⟩, step65994⟩, True.intro⟩, True.intro⟩, step65995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34578 : Forces 14 118 11 [1,4,0,0,0,3,0,9,0,10,7,6,2] [] Required := by
  refine priced 9999 [(789,p 0x1729282241cc3cd24418820c2),(790,p 0x1729282241cc3cd24318818c2),(263,p 0x1729282241cc34d24318818c2),(263,p 0x1525282241cc34d24318818c2)] ?_
  decide +kernel

theorem step18368 : Forces 14 118 10 [1,4,0,0,0,3,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step34572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34573⟩, step34574⟩, step34575⟩, True.intro⟩, step34576⟩, True.intro⟩, step34577⟩, step34578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34579 : Forces 14 118 11 [1,4,0,0,0,3,0,0,9,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step34580 : Forces 14 118 11 [1,4,10,0,0,3,0,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step65996 : Forces 14 118 12 [1,4,0,10,0,3,0,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step65997 : Forces 14 118 12 [1,4,11,10,0,3,0,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step65998 : Forces 14 118 12 [1,4,0,10,11,3,0,0,9,0,7,6,2] [] Required := by
  refine priced 9998 [(417,p 0x1b35492e992730939441c834618830c2),(416,p 0x1b35492e992730839439c834618830c2),(1667,p 0x294a2239ce)] ?_
  decide +kernel

theorem step65999 : Forces 14 118 12 [1,4,0,10,0,3,11,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b2d49264a0e25061e314824418820c2),(1428,p 0x294a10840629418c6)] ?_
  decide +kernel

theorem step112723 : Forces 14 118 13 [1,4,0,10,0,3,0,11,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112724 : Forces 14 118 13 [1,4,12,10,0,3,0,11,9,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b2d4914a41320e61a3148),(2,p 0x52943c7398314a),(1,p 0x14a50739c314a)] ?_
  decide +kernel

theorem step112725 : Forces 14 118 13 [1,4,0,10,12,3,0,11,9,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step112726 : Forces 14 118 13 [1,4,0,10,0,3,12,11,9,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112727 : Forces 14 118 13 [1,4,0,10,0,3,0,11,9,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step66000 : Forces 14 118 12 [1,4,0,10,0,3,0,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step112723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112724⟩, True.intro⟩, step112725⟩, True.intro⟩, step112726⟩, True.intro⟩, True.intro⟩, step112727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66001 : Forces 14 118 12 [1,4,0,10,0,3,0,0,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step34581 : Forces 14 118 11 [1,4,0,10,0,3,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step65996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65997⟩, True.intro⟩, step65998⟩, True.intro⟩, step65999⟩, step66000⟩, True.intro⟩, step66001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34582 : Forces 14 118 11 [1,4,0,0,10,3,0,0,9,0,7,6,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step34583 : Forces 14 118 11 [1,4,0,0,0,3,10,0,9,0,7,6,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step66002 : Forces 14 118 12 [1,4,0,0,0,3,0,10,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step66003 : Forces 14 118 12 [1,4,11,0,0,3,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step112728 : Forces 14 118 13 [1,4,0,11,0,3,0,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112729 : Forces 14 118 13 [1,4,12,11,0,3,0,10,9,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b2d4914a41320e61a3148),(2,p 0x52943c7398314a),(1,p 0x14a50739c314a)] ?_
  decide +kernel

theorem step112730 : Forces 14 118 13 [1,4,0,11,12,3,0,10,9,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step112731 : Forces 14 118 13 [1,4,0,11,0,3,12,10,9,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112732 : Forces 14 118 13 [1,4,0,11,0,3,0,10,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step66004 : Forces 14 118 12 [1,4,0,11,0,3,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step112728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112729⟩, True.intro⟩, step112730⟩, True.intro⟩, step112731⟩, True.intro⟩, True.intro⟩, step112732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112733 : Forces 14 118 13 [1,4,0,0,11,3,0,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step112734 : Forces 14 118 13 [1,4,12,0,11,3,0,10,9,0,7,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x5a944473982908),(1111,p 0x16a50739c2908),(2222,p 0x16a50739c2108),(1112,p 0x14a50739c2108),(2222,p 0x739c2108)] ?_
  decide +kernel

theorem step183226 : Forces 14 118 17 [1,4,0,12,11,3,0,10,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step183227 : Forces 14 118 17 [1,4,16,12,11,3,0,10,9,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0xd9aa48b520992730839439c8),(1,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step183228 : Forces 14 118 17 [1,4,0,12,11,3,16,10,9,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step183229 : Forces 14 118 17 [1,4,0,12,11,3,0,10,9,16,7,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step177597 : Forces 14 118 16 [1,4,0,12,11,3,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step183226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183228⟩, True.intro⟩, True.intro⟩, step183229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168064 : Forces 14 118 15 [1,4,0,12,11,3,0,10,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177597
  decide +kernel

theorem step150308 : Forces 14 118 14 [1,4,0,12,11,3,0,10,9,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step168064
  decide +kernel

theorem step112735 : Forces 14 118 13 [1,4,0,12,11,3,0,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step150308
  decide +kernel

theorem step112736 : Forces 14 118 13 [1,4,0,0,11,3,12,10,9,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112737 : Forces 14 118 13 [1,4,0,0,11,3,0,10,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step66005 : Forces 14 118 12 [1,4,0,0,11,3,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step112733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112734⟩, step112735⟩, True.intro⟩, True.intro⟩, step112736⟩, True.intro⟩, True.intro⟩, step112737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66006 : Forces 14 118 12 [1,4,0,0,0,3,11,10,9,0,7,6,2] [] Required := by
  refine priced 9999 [(1000,p 0x6cb524529044f24418820c2),(333,p 0x6cb52452903cd24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step66007 : Forces 14 118 12 [1,4,0,0,0,3,0,10,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step34584 : Forces 14 118 11 [1,4,0,0,0,3,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step66002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66003⟩, step66004⟩, step66005⟩, True.intro⟩, step66006⟩, True.intro⟩, True.intro⟩, step66007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34585 : Forces 14 118 11 [1,4,0,0,0,3,0,0,9,10,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step18369 : Forces 14 118 10 [1,4,0,0,0,3,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step34579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34580⟩, step34581⟩, step34582⟩, True.intro⟩, step34583⟩, step34584⟩, True.intro⟩, step34585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18370 : Forces 14 118 10 [1,4,0,0,0,3,0,0,0,9,7,6,2] [] Required := by
  refine priced 10001 [(308,p 0x36ba641cc3cd24418820c2),(77,p 0x36ba241cc3cd24418820c2),(307,p 0x2eaa241cc3cd24418820c2),(154,p 0x2e9a241cc3cd24418820c2),(846,p 0x2e9a241cc3cd24318818c2),(77,p 0x2e9a241cc34d24318818c2),(154,p 0x2a9a241cc34d24318818c2),(154,p 0x2a89e39cc34d24318818c2)] ?_
  decide +kernel

theorem step9138 : Forces 14 118 9 [1,4,0,0,0,3,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18364⟩, step18365⟩, step18366⟩, True.intro⟩, step18367⟩, step18368⟩, step18369⟩, step18370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3813 : Forces 14 118 8 [1,4,0,0,0,3,0,0,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step9138
  decide +kernel

end Pure14L118
