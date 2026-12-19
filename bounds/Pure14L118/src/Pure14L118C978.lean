import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22233 : Forces 14 118 10 [3,1,0,0,0,7,0,5,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step22234 : Forces 14 118 10 [3,1,9,0,0,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xbaa4a521ce7162108)] ?_
  decide +kernel

theorem step41596 : Forces 14 118 11 [3,1,0,9,0,7,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step41597 : Forces 14 118 11 [3,1,10,9,0,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(1333,p 0xdb6a94941320e61e3148),(667,p 0xdaaa9294111ce61a3148),(667,p 0x5494a4294a)] ?_
  decide +kernel

theorem step41598 : Forces 14 118 11 [3,1,0,9,10,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x6db6cc4a0a92730939441c834618830c2),(555,p 0x36daa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step41599 : Forces 14 118 11 [3,1,0,9,0,7,10,5,0,0,0,6,2] [] Required := by
  refine priced 10003 [(278,p 0x6db6cd4a05a4e292626494834618830c2),(833,p 0x36daa525025271e314824418820c2),(278,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step41600 : Forces 14 118 11 [3,1,0,9,0,7,0,5,10,0,0,6,2] [] Required := by
  refine priced 9997 [(476,p 0x6db35491aa41528e626414834618830c2),(595,p 0x6d9294914a41320e61a314824418820c2),(119,p 0x36b94a49320e61a314824418820c2),(239,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step41601 : Forces 14 118 11 [3,1,0,9,0,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618828c2),(416,p 0x6cd5a8a94941320e61e31482c418820c2),(417,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step79723 : Forces 14 118 12 [3,1,0,9,0,7,0,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step79724 : Forces 14 118 12 [3,1,11,9,0,7,0,5,0,0,10,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x32a9294111ce61a3148),(1666,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step79725 : Forces 14 118 12 [3,1,0,9,11,7,0,5,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step79726 : Forces 14 118 12 [3,1,0,9,0,7,11,5,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step79727 : Forces 14 118 12 [3,1,0,9,0,7,0,5,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step79728 : Forces 14 118 12 [3,1,0,9,0,7,0,5,0,11,10,6,2] [] Required := by
  refine priced 10003 [(278,p 0xd9a941728e626414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step41602 : Forces 14 118 11 [3,1,0,9,0,7,0,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step79723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79724⟩, True.intro⟩, step79725⟩, True.intro⟩, step79726⟩, True.intro⟩, step79727⟩, step79728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22235 : Forces 14 118 10 [3,1,0,9,0,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step41596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41597⟩, True.intro⟩, step41598⟩, True.intro⟩, step41599⟩, True.intro⟩, step41600⟩, step41601⟩, step41602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41603 : Forces 14 118 11 [3,1,0,0,9,7,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step41604 : Forces 14 118 11 [3,1,10,0,9,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 9998 [(238,p 0x6db6cd4a0a94730939478c41862083102),(714,p 0x6db5ca4a0990730839468a41852082902),(477,p 0xcaa992940839c2108),(1190,p 0x175494a439ce)] ?_
  decide +kernel

theorem step41605 : Forces 14 118 11 [3,1,0,10,9,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x6db6cc4a0a92730939441c834618830c2),(555,p 0x36daa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step41606 : Forces 14 118 11 [3,1,0,0,9,7,10,5,0,0,0,6,2] [] Required := by
  refine priced 10003 [(435,p 0x6db6cb4a0524e292612929134618830c2),(435,p 0x1b6d5292812938d24418818c2),(434,p 0xdaea92940b1c318818c2),(435,p 0xdaa992940b1c318818c2)] ?_
  decide +kernel

theorem step41607 : Forces 14 118 11 [3,1,0,0,9,7,0,5,10,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41524e612729134618830c2),(666,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step79729 : Forces 14 118 12 [3,1,0,0,9,7,0,5,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step158223 : Forces 14 118 14 [3,1,11,0,9,7,0,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158224 : Forces 14 118 14 [3,1,11,13,9,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step158225 : Forces 14 118 14 [3,1,11,0,9,7,13,5,0,10,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8a94940949c68841842082102),(1428,p 0x5ad64c94a02108)] ?_
  decide +kernel

theorem step158226 : Forces 14 118 14 [3,1,11,0,9,7,0,5,13,10,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108)] ?_
  decide +kernel

theorem step172415 : Forces 14 118 15 [3,1,11,0,9,7,0,5,0,10,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step172416 : Forces 14 118 15 [3,1,11,14,9,7,0,5,0,10,13,6,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step172417 : Forces 14 118 15 [3,1,11,0,9,7,14,5,0,10,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step172418 : Forces 14 118 15 [3,1,11,0,9,7,0,5,14,10,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step158227 : Forces 14 118 14 [3,1,11,0,9,7,0,5,0,10,13,6,2] [] Required := by
  refine splitGap ?_ step172415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172416⟩, True.intro⟩, True.intro⟩, step172417⟩, True.intro⟩, step172418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127856 : Forces 14 118 13 [3,1,11,0,9,7,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step158223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158224⟩, True.intro⟩, True.intro⟩, step158225⟩, True.intro⟩, step158226⟩, True.intro⟩, step158227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79730 : Forces 14 118 12 [3,1,11,0,9,7,0,5,0,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step127856
  decide +kernel

theorem step79731 : Forces 14 118 12 [3,1,0,11,9,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(222,p 0x1b356a2e52504c839841ca2c518828c2)] ?_
  decide +kernel

theorem step79732 : Forces 14 118 12 [3,1,0,0,9,7,11,5,0,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step79733 : Forces 14 118 12 [3,1,0,0,9,7,0,5,11,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step127857 : Forces 14 118 13 [3,1,0,0,9,7,0,5,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step127858 : Forces 14 118 13 [3,1,12,0,9,7,0,5,0,10,11,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step127859 : Forces 14 118 13 [3,1,0,12,9,7,0,5,0,10,11,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step127860 : Forces 14 118 13 [3,1,0,0,9,7,12,5,0,10,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step127861 : Forces 14 118 13 [3,1,0,0,9,7,0,5,12,10,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step79734 : Forces 14 118 12 [3,1,0,0,9,7,0,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step127857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127858⟩, step127859⟩, True.intro⟩, True.intro⟩, step127860⟩, True.intro⟩, step127861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41608 : Forces 14 118 11 [3,1,0,0,9,7,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step79729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79730⟩, step79731⟩, True.intro⟩, True.intro⟩, step79732⟩, True.intro⟩, step79733⟩, True.intro⟩, step79734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41609 : Forces 14 118 11 [3,1,0,0,9,7,0,5,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step22236 : Forces 14 118 10 [3,1,0,0,9,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step41603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41604⟩, step41605⟩, True.intro⟩, True.intro⟩, step41606⟩, True.intro⟩, step41607⟩, step41608⟩, step41609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22237 : Forces 14 118 10 [3,1,0,0,0,7,9,5,0,0,0,6,2] [] Required := by
  refine priced 10002 [(91,p 0xdb6d9a940a49c524c4d12c418820c2),(457,p 0xdb6a94940a49c4a4c44f2c418820c2),(457,p 0xdb6a94940949c4a4c44d24418820c2),(411,p 0x6db54a4a04a4e3cd24418820c2),(319,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step41610 : Forces 14 118 11 [3,1,0,0,0,7,0,5,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step41611 : Forces 14 118 11 [3,1,10,0,0,7,0,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step41612 : Forces 14 118 11 [3,1,0,10,0,7,0,5,9,0,0,6,2] [] Required := by
  refine priced 9997 [(476,p 0x6db35491aa41528e626414834618830c2),(595,p 0x6d9294914a41320e61a314824418820c2),(119,p 0x36b94a49320e61a314824418820c2),(239,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step41613 : Forces 14 118 11 [3,1,0,0,10,7,0,5,9,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41524e612729134618830c2),(666,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step41614 : Forces 14 118 11 [3,1,0,0,0,7,10,5,9,0,0,6,2] [] Required := by
  refine priced 9999 [(148,p 0x6db354916a40a51c528c4cf34618830c2),(74,p 0x36d96a48a520528e44f24418820c2),(148,p 0x1b6cb524529044f24418820c2),(74,p 0x1b6cb524529044d24418820c2),(889,p 0x1b6ca52452903cd24418820c2),(371,p 0xdaa52923cb1c318818c2)] ?_
  decide +kernel

theorem step41615 : Forces 14 118 11 [3,1,0,0,0,7,0,5,9,10,0,6,2] [] Required := by
  refine priced 10002 [(309,p 0x6cd5a86ad235682e51cc4cf34618830c2),(103,p 0x6cd5a86ad235682a51cc4cf34618828c2),(103,p 0x6cd5a86ad235682a51cc44d34618828c2),(104,p 0x6cd5a86ad22d682a51cc44d34618828c2),(412,p 0x1b356a2641cc3cd24418820c2),(206,p 0x1ce70e18c4)] ?_
  decide +kernel

theorem step79735 : Forces 14 118 12 [3,1,0,0,0,7,0,5,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step79736 : Forces 14 118 12 [3,1,11,0,0,7,0,5,9,0,10,6,2] [] Required := by
  refine priced 10000 [(588,p 0x1b2d4914a41320e61a58841842082102),(2353,p 0x14a5111ce61a2108),(3530,p 0x294a162108)] ?_
  decide +kernel

theorem step127862 : Forces 14 118 13 [3,1,0,11,0,7,0,5,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127863 : Forces 14 118 13 [3,1,12,11,0,7,0,5,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step127864 : Forces 14 118 13 [3,1,0,11,12,7,0,5,9,0,10,6,2] [] Required := by
  refine priced 42 [(3,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x1729492641cc24418820c2)] ?_
  decide +kernel

theorem step127865 : Forces 14 118 13 [3,1,0,11,0,7,12,5,9,0,10,6,2] [] Required := by
  refine priced 8 [(1,p 0x365a92294822314824418820c2),(1,p 0x529418a50e18c4)] ?_
  decide +kernel

theorem step127866 : Forces 14 118 13 [3,1,0,11,0,7,0,5,9,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step79737 : Forces 14 118 12 [3,1,0,11,0,7,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step127862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127863⟩, True.intro⟩, step127864⟩, True.intro⟩, step127865⟩, True.intro⟩, True.intro⟩, step127866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79738 : Forces 14 118 12 [3,1,0,0,11,7,0,5,9,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step79739 : Forces 14 118 12 [3,1,0,0,0,7,11,5,9,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step79740 : Forces 14 118 12 [3,1,0,0,0,7,0,5,9,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step41616 : Forces 14 118 11 [3,1,0,0,0,7,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step79735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79736⟩, step79737⟩, step79738⟩, True.intro⟩, step79739⟩, True.intro⟩, True.intro⟩, step79740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22238 : Forces 14 118 10 [3,1,0,0,0,7,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step41610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41611⟩, step41612⟩, step41613⟩, True.intro⟩, step41614⟩, True.intro⟩, True.intro⟩, step41615⟩, step41616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41617 : Forces 14 118 11 [3,1,0,0,0,7,0,5,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step127867 : Forces 14 118 13 [3,1,10,0,0,7,0,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step127868 : Forces 14 118 13 [3,1,10,12,0,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x6cc5a8a94941120e61a3148),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step158228 : Forces 14 118 14 [3,1,10,0,12,7,0,5,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158229 : Forces 14 118 14 [3,1,10,13,12,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step158230 : Forces 14 118 14 [3,1,10,0,12,7,13,5,0,9,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c68841842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step158231 : Forces 14 118 14 [3,1,10,0,12,7,0,5,13,9,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1b356a1ab48d5a0a94730939478c41862083102),(555,p 0x6cd5a8990730739458841842082102)] ?_
  decide +kernel

theorem step158232 : Forces 14 118 14 [3,1,10,0,12,7,0,5,0,9,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step127869 : Forces 14 118 13 [3,1,10,0,12,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step158228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158229⟩, True.intro⟩, True.intro⟩, step158230⟩, True.intro⟩, step158231⟩, True.intro⟩, step158232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127870 : Forces 14 118 13 [3,1,10,0,0,7,12,5,0,9,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a2a525025271e68841842082102),(1428,p 0x16b59325281a2108)] ?_
  decide +kernel

theorem step127871 : Forces 14 118 13 [3,1,10,0,0,7,0,5,12,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x366ad435691ab41528e62678c41862083102),(1,p 0x6cb5a8890730d24420c2104)] ?_
  decide +kernel

theorem step127872 : Forces 14 118 13 [3,1,10,0,0,7,0,5,0,9,12,6,2] [] Required := by
  refine priced 11 [(2,p 0xa94941120e61a58841842082102),(1,p 0x99294111ce61a2108),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step79741 : Forces 14 118 12 [3,1,10,0,0,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step127867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127868⟩, step127869⟩, True.intro⟩, step127870⟩, True.intro⟩, step127871⟩, True.intro⟩, step127872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41618 : Forces 14 118 11 [3,1,10,0,0,7,0,5,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step79741
  decide +kernel

theorem step41619 : Forces 14 118 11 [3,1,0,10,0,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618828c2),(416,p 0x6cd5a8a94941320e61e31482c418820c2),(417,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step79742 : Forces 14 118 12 [3,1,0,0,10,7,0,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step158233 : Forces 14 118 14 [3,1,11,0,10,7,0,5,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158234 : Forces 14 118 14 [3,1,11,13,10,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step158235 : Forces 14 118 14 [3,1,11,0,10,7,13,5,0,9,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8a94940949c68841842082102),(1428,p 0x5ad64c94a02108)] ?_
  decide +kernel

theorem step158236 : Forces 14 118 14 [3,1,11,0,10,7,0,5,13,9,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1b356a1ab48d5a0a94730939478c41862083102),(555,p 0x6cd5a8990730739458841842082102)] ?_
  decide +kernel

theorem step172419 : Forces 14 118 15 [3,1,11,0,10,7,0,5,0,9,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step172420 : Forces 14 118 15 [3,1,11,14,10,7,0,5,0,9,13,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c8),(2,p 0x2a52504c839839ca),(2,p 0x1325282239cc)] ?_
  decide +kernel

theorem step172421 : Forces 14 118 15 [3,1,11,0,10,7,14,5,0,9,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step172422 : Forces 14 118 15 [3,1,11,0,10,7,0,5,14,9,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step158237 : Forces 14 118 14 [3,1,11,0,10,7,0,5,0,9,13,6,2] [] Required := by
  refine splitGap ?_ step172419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172420⟩, True.intro⟩, True.intro⟩, step172421⟩, True.intro⟩, step172422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127873 : Forces 14 118 13 [3,1,11,0,10,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step158233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158234⟩, True.intro⟩, True.intro⟩, step158235⟩, True.intro⟩, step158236⟩, True.intro⟩, step158237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79743 : Forces 14 118 12 [3,1,11,0,10,7,0,5,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step127873
  decide +kernel

theorem step79744 : Forces 14 118 12 [3,1,0,11,10,7,0,5,0,9,0,6,2] [] Required := by
  refine priced 51 [(3,p 0x366ad46cc4a0a94730839441c834618830c2),(1,p 0x1b356a2a525044839839ca2c418820c2),(2,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step79745 : Forces 14 118 12 [3,1,0,0,10,7,11,5,0,9,0,6,2] [] Required := by
  refine priced 10000 [(177,p 0x366ad46cd4a05a4e292614929134618830c2),(265,p 0x1b356a2e5250292712930d2c518828c2),(620,p 0xd9ab515292812938d24418820c2),(354,p 0xd9ab515292812938b24418818c2)] ?_
  decide +kernel

theorem step79746 : Forces 14 118 12 [3,1,0,0,10,7,0,5,11,9,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41524e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step79747 : Forces 14 118 12 [3,1,0,0,10,7,0,5,0,9,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step41620 : Forces 14 118 11 [3,1,0,0,10,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step79742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79743⟩, step79744⟩, True.intro⟩, True.intro⟩, step79745⟩, True.intro⟩, step79746⟩, True.intro⟩, step79747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41621 : Forces 14 118 11 [3,1,0,0,0,7,10,5,0,9,0,6,2] [] Required := by
  refine priced 9996 [(123,p 0x6cd5a8d96940a49c524c4d134618830c2),(494,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(618,p 0x366ad454a4a04a4e44d24418820c2),(246,p 0x366ad454a4a04a4e3cd24418820c2),(124,p 0xb5ac4a523491c318818c2)] ?_
  decide +kernel

theorem step41622 : Forces 14 118 11 [3,1,0,0,0,7,0,5,10,9,0,6,2] [] Required := by
  refine priced 10002 [(309,p 0x6cd5a86ad235682e51cc4cf34618830c2),(103,p 0x6cd5a86ad235682a51cc4cf34618828c2),(103,p 0x6cd5a86ad235682a51cc44d34618828c2),(104,p 0x6cd5a86ad22d682a51cc44d34618828c2),(412,p 0x1b356a2641cc3cd24418820c2),(206,p 0x1ce70e18c4)] ?_
  decide +kernel

theorem step41623 : Forces 14 118 11 [3,1,0,0,0,7,0,5,0,9,10,6,2] [] Required := by
  refine priced 10000 [(909,p 0x1729282641cc3cd24418820c2),(455,p 0x1729282641cc3cd24418818c2),(454,p 0x1529282241cc34d24418818c2)] ?_
  decide +kernel

theorem step22239 : Forces 14 118 10 [3,1,0,0,0,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step41617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41618⟩, step41619⟩, step41620⟩, True.intro⟩, step41621⟩, True.intro⟩, step41622⟩, True.intro⟩, step41623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41624 : Forces 14 118 11 [3,1,0,0,0,7,0,5,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step41625 : Forces 14 118 11 [3,1,10,0,0,7,0,5,0,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x36a94941320e61e68841842082102),(1,p 0x2e99294111ce61a2108),(1,p 0x55325281a2108)] ?_
  decide +kernel

theorem step79748 : Forces 14 118 12 [3,1,0,10,0,7,0,5,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step79749 : Forces 14 118 12 [3,1,11,10,0,7,0,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step79750 : Forces 14 118 12 [3,1,0,10,11,7,0,5,0,0,9,6,2] [] Required := by
  refine priced 9999 [(444,p 0x1b6cd4a0a92730939441c834618830c2),(223,p 0x1b5ca4a0992730839439c82c518828c2),(444,p 0xdaa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step79751 : Forces 14 118 12 [3,1,0,10,0,7,11,5,0,0,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step127874 : Forces 14 118 13 [3,1,0,10,0,7,0,5,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127875 : Forces 14 118 13 [3,1,12,10,0,7,0,5,11,0,9,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step127876 : Forces 14 118 13 [3,1,0,10,12,7,0,5,11,0,9,6,2] [] Required := by
  refine priced 42 [(3,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x1729492641cc24418820c2)] ?_
  decide +kernel

theorem step127877 : Forces 14 118 13 [3,1,0,10,0,7,12,5,11,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step127878 : Forces 14 118 13 [3,1,0,10,0,7,0,5,11,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step79752 : Forces 14 118 12 [3,1,0,10,0,7,0,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step127874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127875⟩, True.intro⟩, step127876⟩, True.intro⟩, step127877⟩, True.intro⟩, True.intro⟩, step127878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79753 : Forces 14 118 12 [3,1,0,10,0,7,0,5,0,11,9,6,2] [] Required := by
  refine priced 10003 [(278,p 0xd9a941728e626414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step41626 : Forces 14 118 11 [3,1,0,10,0,7,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step79748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79749⟩, True.intro⟩, step79750⟩, True.intro⟩, step79751⟩, True.intro⟩, step79752⟩, step79753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41627 : Forces 14 118 11 [3,1,0,0,10,7,0,5,0,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step41628 : Forces 14 118 11 [3,1,0,0,0,7,10,5,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step41629 : Forces 14 118 11 [3,1,0,0,0,7,0,5,10,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step41630 : Forces 14 118 11 [3,1,0,0,0,7,0,5,0,10,9,6,2] [] Required := by
  refine priced 10000 [(909,p 0x1729282641cc3cd24418820c2),(455,p 0x1729282641cc3cd24418818c2),(454,p 0x1529282241cc34d24418818c2)] ?_
  decide +kernel

theorem step22240 : Forces 14 118 10 [3,1,0,0,0,7,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step41624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41625⟩, step41626⟩, step41627⟩, True.intro⟩, step41628⟩, True.intro⟩, step41629⟩, step41630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12036 : Forces 14 118 9 [3,1,0,0,0,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step22233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22234⟩, step22235⟩, step22236⟩, True.intro⟩, step22237⟩, True.intro⟩, step22238⟩, step22239⟩, step22240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5168 : Forces 14 118 8 [3,1,0,0,0,7,0,5,0,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step12036
  decide +kernel

end Pure14L118
