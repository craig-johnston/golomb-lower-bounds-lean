import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12696 : Forces 14 118 10 [1,5,0,0,0,8,0,2,0,0,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step23817 : Forces 14 118 11 [1,5,9,0,0,8,0,2,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step23818 : Forces 14 118 11 [1,5,9,10,0,8,0,2,0,0,0,4,3] [] Required := by
  refine priced 10000 [(1333,p 0x1b6d529282641cc3462902946),(667,p 0x1b55529282641cc3462902946)] ?_
  decide +kernel

theorem step44520 : Forces 14 118 12 [1,5,9,0,10,8,0,2,0,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step44521 : Forces 14 118 12 [1,5,9,11,10,8,0,2,0,0,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step44522 : Forces 14 118 12 [1,5,9,0,10,8,11,2,0,0,0,4,3] [] Required := by
  refine priced 33 [(3,p 0x1b6d5292814938949868a41852082902),(5,p 0x6d54c94a02108),(1,p 0x154c94a02108)] ?_
  decide +kernel

theorem step44523 : Forces 14 118 12 [1,5,9,0,10,8,0,2,11,0,0,4,3] [] Required := by
  refine priced 9999 [(714,p 0x36d9aa48d520a92730939478c41862083102),(357,p 0x3652944473982108),(358,p 0x2e52944473982108)] ?_
  decide +kernel

theorem step83290 : Forces 14 118 13 [1,5,9,0,10,8,0,2,0,11,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83291 : Forces 14 118 13 [1,5,9,12,10,8,0,2,0,11,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83292 : Forces 14 118 13 [1,5,9,0,10,8,12,2,0,11,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step83293 : Forces 14 118 13 [1,5,9,0,10,8,0,2,12,11,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step83294 : Forces 14 118 13 [1,5,9,0,10,8,0,2,0,11,12,4,3] [] Required := by
  refine priced 10001 [(1667,p 0x2a525044839858841842082102),(1666,p 0x992940839c2108)] ?_
  decide +kernel

theorem step44524 : Forces 14 118 12 [1,5,9,0,10,8,0,2,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step83290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83291⟩, True.intro⟩, True.intro⟩, step83292⟩, True.intro⟩, step83293⟩, True.intro⟩, step83294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44525 : Forces 14 118 12 [1,5,9,0,10,8,0,2,0,0,11,4,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step23819 : Forces 14 118 11 [1,5,9,0,10,8,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step44520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44521⟩, True.intro⟩, True.intro⟩, step44522⟩, True.intro⟩, step44523⟩, step44524⟩, step44525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23820 : Forces 14 118 11 [1,5,9,0,0,8,10,2,0,0,0,4,3] [] Required := by
  refine priced 10000 [(351,p 0x6db54a4a0524e25262268a41852082902),(877,p 0x36daa525025271e68841842082102),(877,p 0x1b55325281a2108),(702,p 0x5532528162108)] ?_
  decide +kernel

theorem step23821 : Forces 14 118 11 [1,5,9,0,0,8,0,2,10,0,0,4,3] [] Required := by
  refine priced 10001 [(448,p 0x6db35491aa41528e62688c41862083102),(149,p 0x6db35491aa41524e62268c41852082902),(224,p 0x6d5294914a41320e61a58841842082102),(522,p 0x36529420e7162108),(75,p 0x2e529420e7162108),(522,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step44526 : Forces 14 118 12 [1,5,9,0,0,8,0,2,0,10,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step44527 : Forces 14 118 12 [1,5,9,11,0,8,0,2,0,10,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step83295 : Forces 14 118 13 [1,5,9,0,11,8,0,2,0,10,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83296 : Forces 14 118 13 [1,5,9,12,11,8,0,2,0,10,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83297 : Forces 14 118 13 [1,5,9,0,11,8,12,2,0,10,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step83298 : Forces 14 118 13 [1,5,9,0,11,8,0,2,12,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step83299 : Forces 14 118 13 [1,5,9,0,11,8,0,2,0,10,12,4,3] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step44528 : Forces 14 118 12 [1,5,9,0,11,8,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step83295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83296⟩, True.intro⟩, True.intro⟩, step83297⟩, True.intro⟩, step83298⟩, True.intro⟩, step83299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44529 : Forces 14 118 12 [1,5,9,0,0,8,11,2,0,10,0,4,3] [] Required := by
  refine priced 10002 [(571,p 0x366ad454a4a04a4e25262268a41842082102),(858,p 0x1b356a2a525025271e68841842082102),(285,p 0x1ab59525281a2108),(286,p 0x16b59525281a2108),(286,p 0x16b59325281a2108)] ?_
  decide +kernel

theorem step44530 : Forces 14 118 12 [1,5,9,0,0,8,0,2,11,10,0,4,3] [] Required := by
  refine priced 102 [(5,p 0x366ad435691ab41528e62678c41862083102),(3,p 0x1b356a16b49324e61e68841842082102),(3,p 0xd9ab51320e61e68841842082102),(1,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step44531 : Forces 14 118 12 [1,5,9,0,0,8,0,2,0,10,11,4,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step23822 : Forces 14 118 11 [1,5,9,0,0,8,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step44526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44527⟩, step44528⟩, True.intro⟩, step44529⟩, True.intro⟩, step44530⟩, True.intro⟩, step44531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23823 : Forces 14 118 11 [1,5,9,0,0,8,0,2,0,0,10,4,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step12697 : Forces 14 118 10 [1,5,9,0,0,8,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23818⟩, step23819⟩, True.intro⟩, step23820⟩, True.intro⟩, step23821⟩, step23822⟩, step23823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23824 : Forces 14 118 11 [1,5,0,9,0,8,0,2,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23825 : Forces 14 118 11 [1,5,10,9,0,8,0,2,0,0,0,4,3] [] Required := by
  refine priced 10000 [(1333,p 0x1b6d529282641cc3462902946),(667,p 0x1b55529282641cc3462902946)] ?_
  decide +kernel

theorem step23826 : Forces 14 118 11 [1,5,0,9,10,8,0,2,0,0,0,4,3] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(527,p 0x36daa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step23827 : Forces 14 118 11 [1,5,0,9,0,8,10,2,0,0,0,4,3] [] Required := by
  refine priced 10000 [(174,p 0x6db6cd4a05a4e292626494834618830c2),(87,p 0x6db54a4a04a4e25262239482c418820c2),(435,p 0x6db54a4a04a4e252622314824418820c2),(347,p 0x36daa525025271e314824418820c2),(435,p 0x36caa525025271e314824418820c2)] ?_
  decide +kernel

theorem step23828 : Forces 14 118 11 [1,5,0,9,0,8,0,2,10,0,0,4,3] [] Required := by
  refine priced 10005 [(556,p 0x6db35491aa41528e626414834618830c2),(555,p 0x6d7294914a41320e61a294824418820c2)] ?_
  decide +kernel

theorem step23829 : Forces 14 118 11 [1,5,0,9,0,8,0,2,0,10,0,4,3] [] Required := by
  refine priced 9996 [(74,p 0x6cd5a8d9a941928e626494834618830c2),(333,p 0x6cd5a8d9a941524e622414834618830c2),(37,p 0x6cd5a8a94941524e622314824418820c2),(741,p 0x6cd5a8a94941320e61e314824418820c2),(74,p 0x6cb5a8a94941320e61a294824418820c2)] ?_
  decide +kernel

theorem step44532 : Forces 14 118 12 [1,5,0,9,0,8,0,2,0,0,10,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step44533 : Forces 14 118 12 [1,5,11,9,0,8,0,2,0,0,10,4,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step44534 : Forces 14 118 12 [1,5,0,9,11,8,0,2,0,0,10,4,3] [] Required := by
  refine priced 10001 [(526,p 0x1b6cd4a0a92730939441c834618830c2),(527,p 0xdaa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step44535 : Forces 14 118 12 [1,5,0,9,0,8,11,2,0,0,10,4,3] [] Required := by
  refine priced 6 [(1,p 0x1b54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step83300 : Forces 14 118 13 [1,5,0,9,0,8,0,2,11,0,10,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83301 : Forces 14 118 13 [1,5,12,9,0,8,0,2,11,0,10,4,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step83302 : Forces 14 118 13 [1,5,0,9,12,8,0,2,11,0,10,4,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83303 : Forces 14 118 13 [1,5,0,9,0,8,12,2,11,0,10,4,3] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step83304 : Forces 14 118 13 [1,5,0,9,0,8,0,2,11,12,10,4,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step44536 : Forces 14 118 12 [1,5,0,9,0,8,0,2,11,0,10,4,3] [] Required := by
  refine splitGap ?_ step83300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83301⟩, True.intro⟩, step83302⟩, True.intro⟩, step83303⟩, True.intro⟩, True.intro⟩, step83304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44537 : Forces 14 118 12 [1,5,0,9,0,8,0,2,0,11,10,4,3] [] Required := by
  refine priced 50 [(2,p 0xd9a941524e622414834518828c2),(4,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step23830 : Forces 14 118 11 [1,5,0,9,0,8,0,2,0,0,10,4,3] [] Required := by
  refine splitGap ?_ step44532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44533⟩, True.intro⟩, step44534⟩, True.intro⟩, step44535⟩, True.intro⟩, step44536⟩, step44537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12698 : Forces 14 118 10 [1,5,0,9,0,8,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23825⟩, True.intro⟩, step23826⟩, True.intro⟩, step23827⟩, True.intro⟩, step23828⟩, step23829⟩, step23830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23831 : Forces 14 118 11 [1,5,0,0,9,8,0,2,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step44538 : Forces 14 118 12 [1,5,10,0,9,8,0,2,0,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step44539 : Forces 14 118 12 [1,5,10,11,9,8,0,2,0,0,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step44540 : Forces 14 118 12 [1,5,10,0,9,8,11,2,0,0,0,4,3] [] Required := by
  refine priced 33 [(3,p 0x1b6d5292814938949868a41852082902),(5,p 0x6d54c94a02108),(1,p 0x154c94a02108)] ?_
  decide +kernel

theorem step44541 : Forces 14 118 12 [1,5,10,0,9,8,0,2,11,0,0,4,3] [] Required := by
  refine priced 9999 [(714,p 0x36d9aa48d520a92730939478c41862083102),(357,p 0x3652944473982108),(358,p 0x2e52944473982108)] ?_
  decide +kernel

theorem step83305 : Forces 14 118 13 [1,5,10,0,9,8,0,2,0,11,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83306 : Forces 14 118 13 [1,5,10,12,9,8,0,2,0,11,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83307 : Forces 14 118 13 [1,5,10,0,9,8,12,2,0,11,0,4,3] [] Required := by
  refine priced 10003 [(233,p 0x1b356a366a502d2714930949488c41862083102),(465,p 0x6cd5a8a94940a49c68a41842082102),(697,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step83308 : Forces 14 118 13 [1,5,10,0,9,8,0,2,12,11,0,4,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83309 : Forces 14 118 13 [1,5,10,0,9,8,0,2,0,11,12,4,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step44542 : Forces 14 118 12 [1,5,10,0,9,8,0,2,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step83305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83306⟩, True.intro⟩, True.intro⟩, step83307⟩, True.intro⟩, step83308⟩, True.intro⟩, step83309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44543 : Forces 14 118 12 [1,5,10,0,9,8,0,2,0,0,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23832 : Forces 14 118 11 [1,5,10,0,9,8,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step44538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44539⟩, True.intro⟩, True.intro⟩, step44540⟩, True.intro⟩, step44541⟩, step44542⟩, step44543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23833 : Forces 14 118 11 [1,5,0,10,9,8,0,2,0,0,0,4,3] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(527,p 0x36daa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step23834 : Forces 14 118 11 [1,5,0,0,9,8,10,2,0,0,0,4,3] [] Required := by
  refine priced 9996 [(370,p 0x6db6cc4a0524e292614929134618830c2),(741,p 0x1b6d5292812938d24418820c2),(370,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step23835 : Forces 14 118 11 [1,5,0,0,9,8,0,2,10,0,0,4,3] [] Required := by
  refine priced 10004 [(556,p 0x6db35491aa41524e612729134618830c2),(185,p 0x6db35491aa41524e612728d34518828c2),(370,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step44544 : Forces 14 118 12 [1,5,0,0,9,8,0,2,0,10,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step44545 : Forces 14 118 12 [1,5,11,0,9,8,0,2,0,10,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step44546 : Forces 14 118 12 [1,5,0,11,9,8,0,2,0,10,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44547 : Forces 14 118 12 [1,5,0,0,9,8,11,2,0,10,0,4,3] [] Required := by
  refine priced 10000 [(345,p 0x366ad46cc4a0524e292612929134618830c2),(1034,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step44548 : Forces 14 118 12 [1,5,0,0,9,8,0,2,11,10,0,4,3] [] Required := by
  refine priced 10000 [(345,p 0x366ad435691ab41728e614728f34618830c2),(172,p 0x366ad435691ab41524e612728f34518828c2),(173,p 0x366ad4356916b41524e610728f34518828c2),(172,p 0x366ad4356916b41524e610728d34518828c2)] ?_
  decide +kernel

theorem step44549 : Forces 14 118 12 [1,5,0,0,9,8,0,2,0,10,11,4,3] [] Required := by
  refine priced 4 [(1,p 0x54a4a0890730d24318818c2)] ?_
  decide +kernel

theorem step23836 : Forces 14 118 11 [1,5,0,0,9,8,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step44544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44545⟩, step44546⟩, True.intro⟩, True.intro⟩, step44547⟩, True.intro⟩, step44548⟩, True.intro⟩, step44549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23837 : Forces 14 118 11 [1,5,0,0,9,8,0,2,0,0,10,4,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step12699 : Forces 14 118 10 [1,5,0,0,9,8,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23832⟩, step23833⟩, True.intro⟩, True.intro⟩, step23834⟩, True.intro⟩, step23835⟩, step23836⟩, step23837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12700 : Forces 14 118 10 [1,5,0,0,0,8,9,2,0,0,0,4,3] [] Required := by
  refine priced 10001 [(188,p 0xdb6d9a940d49c5a4c55344818840c2),(76,p 0xdb6d9a940c49c524c4d12c518828c2),(809,p 0x6db54a4a04a4e3cd24418820c2),(358,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step12701 : Forces 14 118 10 [1,5,0,0,0,8,0,2,9,0,0,4,3] [] Required := by
  refine priced 10004 [(556,p 0xdb66a9235482a51cc4d134618830c2),(277,p 0xdb6529229482649cc34d24418820c2),(556,p 0x6ca52841ce2c91c318818c2)] ?_
  decide +kernel

theorem step23838 : Forces 14 118 11 [1,5,0,0,0,8,0,2,0,9,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step44550 : Forces 14 118 12 [1,5,10,0,0,8,0,2,0,9,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step44551 : Forces 14 118 12 [1,5,10,11,0,8,0,2,0,9,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step83310 : Forces 14 118 13 [1,5,10,0,11,8,0,2,0,9,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83311 : Forces 14 118 13 [1,5,10,12,11,8,0,2,0,9,0,4,3] [] Required := by
  refine priced 10000 [(769,p 0x366ad46cb4a0a92730839439c8),(385,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step83312 : Forces 14 118 13 [1,5,10,0,11,8,12,2,0,9,0,4,3] [] Required := by
  refine priced 10003 [(233,p 0x1b356a366a502d2714930949488c41862083102),(465,p 0x6cd5a8a94940a49c68a41842082102),(697,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step83313 : Forces 14 118 13 [1,5,10,0,11,8,0,2,12,9,0,4,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83314 : Forces 14 118 13 [1,5,10,0,11,8,0,2,0,9,12,4,3] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step44552 : Forces 14 118 12 [1,5,10,0,11,8,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step83310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83311⟩, True.intro⟩, True.intro⟩, step83312⟩, True.intro⟩, step83313⟩, True.intro⟩, step83314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44553 : Forces 14 118 12 [1,5,10,0,0,8,11,2,0,9,0,4,3] [] Required := by
  refine priced 10002 [(571,p 0x366ad454a4a04a4e25262268a41842082102),(858,p 0x1b356a2a525025271e68841842082102),(285,p 0x1ab59525281a2108),(286,p 0x16b59525281a2108),(286,p 0x16b59325281a2108)] ?_
  decide +kernel

theorem step44554 : Forces 14 118 12 [1,5,10,0,0,8,0,2,11,9,0,4,3] [] Required := by
  refine priced 102 [(5,p 0x366ad435691ab41528e62678c41862083102),(3,p 0x1b356a16b49324e61e68841842082102),(3,p 0xd9ab51320e61e68841842082102),(1,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step44555 : Forces 14 118 12 [1,5,10,0,0,8,0,2,0,9,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23839 : Forces 14 118 11 [1,5,10,0,0,8,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step44550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44551⟩, step44552⟩, True.intro⟩, step44553⟩, True.intro⟩, step44554⟩, True.intro⟩, step44555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23840 : Forces 14 118 11 [1,5,0,10,0,8,0,2,0,9,0,4,3] [] Required := by
  refine priced 9996 [(74,p 0x6cd5a8d9a941928e626494834618830c2),(333,p 0x6cd5a8d9a941524e622414834618830c2),(37,p 0x6cd5a8a94941524e622314824418820c2),(741,p 0x6cd5a8a94941320e61e314824418820c2),(74,p 0x6cb5a8a94941320e61a294824418820c2)] ?_
  decide +kernel

theorem step44556 : Forces 14 118 12 [1,5,0,0,10,8,0,2,0,9,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step83315 : Forces 14 118 13 [1,5,11,0,10,8,0,2,0,9,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83316 : Forces 14 118 13 [1,5,11,12,10,8,0,2,0,9,0,4,3] [] Required := by
  refine priced 10000 [(769,p 0x366ad46cb4a0a92730839439c8),(385,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step83317 : Forces 14 118 13 [1,5,11,0,10,8,12,2,0,9,0,4,3] [] Required := by
  refine priced 10003 [(233,p 0x1b356a366a502d2714930949488c41862083102),(465,p 0x6cd5a8a94940a49c68a41842082102),(697,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step83318 : Forces 14 118 13 [1,5,11,0,10,8,0,2,12,9,0,4,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83319 : Forces 14 118 13 [1,5,11,0,10,8,0,2,0,9,12,4,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step44557 : Forces 14 118 12 [1,5,11,0,10,8,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step83315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83316⟩, True.intro⟩, True.intro⟩, step83317⟩, True.intro⟩, step83318⟩, True.intro⟩, step83319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44558 : Forces 14 118 12 [1,5,0,11,10,8,0,2,0,9,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44559 : Forces 14 118 12 [1,5,0,0,10,8,11,2,0,9,0,4,3] [] Required := by
  refine priced 10003 [(351,p 0x366ad46cc4a0524e292612928f34618830c2),(877,p 0xd9ab515292812938d24418820c2),(176,p 0x6cc5a8a9494091c318818c2)] ?_
  decide +kernel

theorem step44560 : Forces 14 118 12 [1,5,0,0,10,8,0,2,11,9,0,4,3] [] Required := by
  refine priced 10000 [(345,p 0x366ad435691ab41728e614728f34618830c2),(172,p 0x366ad435691ab41524e612728f34518828c2),(173,p 0x366ad4356916b41524e610728f34518828c2),(172,p 0x366ad4356916b41524e610728d34518828c2)] ?_
  decide +kernel

theorem step44561 : Forces 14 118 12 [1,5,0,0,10,8,0,2,0,9,11,4,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step23841 : Forces 14 118 11 [1,5,0,0,10,8,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step44556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44557⟩, step44558⟩, True.intro⟩, True.intro⟩, step44559⟩, True.intro⟩, step44560⟩, True.intro⟩, step44561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23842 : Forces 14 118 11 [1,5,0,0,0,8,10,2,0,9,0,4,3] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c44d2c418820c2),(1,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step23843 : Forces 14 118 11 [1,5,0,0,0,8,0,2,10,9,0,4,3] [] Required := by
  refine priced 40 [(2,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad22d682649cc3cd24418820c2),(1,p 0x1b356a2649cc3cd24418820c2)] ?_
  decide +kernel

theorem step23844 : Forces 14 118 11 [1,5,0,0,0,8,0,2,0,9,10,4,3] [] Required := by
  refine priced 10001 [(21,p 0x1b35283251cc4d134518828c2),(271,p 0x1b35282a49cc44d34518828c2),(21,p 0x1b35282a49cc44d2c518828c2),(42,p 0x1529282641cc44d24418820c2),(1086,p 0x1529282641cc3cd24418820c2),(41,p 0x1529282641cc3cb1c318818c2)] ?_
  decide +kernel

theorem step12702 : Forces 14 118 10 [1,5,0,0,0,8,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step23838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23839⟩, step23840⟩, step23841⟩, True.intro⟩, step23842⟩, True.intro⟩, step23843⟩, True.intro⟩, step23844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23845 : Forces 14 118 11 [1,5,0,0,0,8,0,2,0,0,9,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step23846 : Forces 14 118 11 [1,5,10,0,0,8,0,2,0,0,9,4,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step44562 : Forces 14 118 12 [1,5,0,10,0,8,0,2,0,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step44563 : Forces 14 118 12 [1,5,11,10,0,8,0,2,0,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step44564 : Forces 14 118 12 [1,5,0,10,11,8,0,2,0,0,9,4,3] [] Required := by
  refine priced 10001 [(526,p 0x1b6cd4a0a92730939441c834618830c2),(527,p 0xdaa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step44565 : Forces 14 118 12 [1,5,0,10,0,8,11,2,0,0,9,4,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step44566 : Forces 14 118 12 [1,5,0,10,0,8,0,2,11,0,9,4,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step44567 : Forces 14 118 12 [1,5,0,10,0,8,0,2,0,11,9,4,3] [] Required := by
  refine priced 50 [(2,p 0xd9a941524e622414834518828c2),(4,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step23847 : Forces 14 118 11 [1,5,0,10,0,8,0,2,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step44562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44563⟩, True.intro⟩, step44564⟩, True.intro⟩, step44565⟩, True.intro⟩, step44566⟩, step44567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44568 : Forces 14 118 12 [1,5,0,0,10,8,0,2,0,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step44569 : Forces 14 118 12 [1,5,11,0,10,8,0,2,0,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step44570 : Forces 14 118 12 [1,5,0,11,10,8,0,2,0,0,9,4,3] [] Required := by
  refine priced 10001 [(526,p 0x1b6cd4a0a92730939441c834618830c2),(527,p 0xdaa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step44571 : Forces 14 118 12 [1,5,0,0,10,8,11,2,0,0,9,4,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step44572 : Forces 14 118 12 [1,5,0,0,10,8,0,2,11,0,9,4,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step44573 : Forces 14 118 12 [1,5,0,0,10,8,0,2,0,11,9,4,3] [] Required := by
  refine priced 4 [(1,p 0x54a4a0890730d24318818c2)] ?_
  decide +kernel

theorem step23848 : Forces 14 118 11 [1,5,0,0,10,8,0,2,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step44568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44569⟩, step44570⟩, True.intro⟩, True.intro⟩, step44571⟩, True.intro⟩, step44572⟩, step44573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23849 : Forces 14 118 11 [1,5,0,0,0,8,10,2,0,0,9,4,3] [] Required := by
  refine priced 9 [(1,p 0x1b54a4a04a4e3cd24418820c2),(1,p 0xba64a503491c318818c2),(1,p 0x55325281a2108)] ?_
  decide +kernel

theorem step23850 : Forces 14 118 11 [1,5,0,0,0,8,0,2,10,0,9,4,3] [] Required := by
  refine priced 10000 [(323,p 0x366a9235482a49cc4d134518828c2),(322,p 0x366a9235482a49cc44d34518828c2),(968,p 0xa52841ce3491c318818c2),(645,p 0x14a50839c59218c6)] ?_
  decide +kernel

theorem step23851 : Forces 14 118 11 [1,5,0,0,0,8,0,2,0,10,9,4,3] [] Required := by
  refine priced 10001 [(21,p 0x1b35283251cc4d134518828c2),(271,p 0x1b35282a49cc44d34518828c2),(21,p 0x1b35282a49cc44d2c518828c2),(42,p 0x1529282641cc44d24418820c2),(1086,p 0x1529282641cc3cd24418820c2),(41,p 0x1529282641cc3cb1c318818c2)] ?_
  decide +kernel

theorem step12703 : Forces 14 118 10 [1,5,0,0,0,8,0,2,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step23845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23846⟩, step23847⟩, step23848⟩, True.intro⟩, step23849⟩, True.intro⟩, step23850⟩, step23851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6015 : Forces 14 118 9 [1,5,0,0,0,8,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step12696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12697⟩, step12698⟩, step12699⟩, True.intro⟩, step12700⟩, True.intro⟩, step12701⟩, step12702⟩, step12703⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
