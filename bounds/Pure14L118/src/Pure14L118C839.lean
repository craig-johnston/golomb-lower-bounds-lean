import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38806 : Forces 14 118 11 [1,7,0,0,9,4,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step73877 : Forces 14 118 12 [1,7,10,0,9,4,0,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step73878 : Forces 14 118 12 [1,7,10,11,9,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step73879 : Forces 14 118 12 [1,7,10,0,9,4,11,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step73880 : Forces 14 118 12 [1,7,10,0,9,4,0,6,11,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step121303 : Forces 14 118 13 [1,7,10,0,9,4,0,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step121304 : Forces 14 118 13 [1,7,10,12,9,4,0,6,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step121305 : Forces 14 118 13 [1,7,10,0,9,4,12,6,0,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step121306 : Forces 14 118 13 [1,7,10,0,9,4,0,6,12,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step121307 : Forces 14 118 13 [1,7,10,0,9,4,0,6,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73881 : Forces 14 118 12 [1,7,10,0,9,4,0,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step121303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121304⟩, True.intro⟩, True.intro⟩, step121305⟩, True.intro⟩, step121306⟩, True.intro⟩, step121307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73882 : Forces 14 118 12 [1,7,10,0,9,4,0,6,0,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step38807 : Forces 14 118 11 [1,7,10,0,9,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73878⟩, True.intro⟩, True.intro⟩, step73879⟩, True.intro⟩, step73880⟩, step73881⟩, step73882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38808 : Forces 14 118 11 [1,7,0,10,9,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 68 [(4,p 0x6db6cc4a0a92730939441c834618830c2),(1,p 0x6db6cb4a0992730839441c834618830c2),(2,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step38809 : Forces 14 118 11 [1,7,0,0,9,4,10,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x36daa5250252712930d2c418820c2),(556,p 0x36daa5250252712930d24318818c2)] ?_
  decide +kernel

theorem step38810 : Forces 14 118 11 [1,7,0,0,9,4,0,6,10,0,0,3,2] [] Required := by
  refine priced 10004 [(180,p 0x6db35491aa41528e612729134618830c2),(361,p 0x6db35491aa41524e612729134618830c2),(180,p 0x6db35491aa41524e612728f34518828c2),(450,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step73883 : Forces 14 118 12 [1,7,0,0,9,4,0,6,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step121308 : Forces 14 118 13 [1,7,11,0,9,4,0,6,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step121309 : Forces 14 118 13 [1,7,11,12,9,4,0,6,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step121310 : Forces 14 118 13 [1,7,11,0,9,4,12,6,0,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step121311 : Forces 14 118 13 [1,7,11,0,9,4,0,6,12,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step121312 : Forces 14 118 13 [1,7,11,0,9,4,0,6,0,10,12,3,2] [] Required := by
  refine priced 10000 [(133,p 0x6cd4a0a94730939478c41862083102),(267,p 0x6cd4a0992730839478c41862083102),(1200,p 0x1529282241cc1ce51a2106)] ?_
  decide +kernel

theorem step73884 : Forces 14 118 12 [1,7,11,0,9,4,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step121308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121309⟩, True.intro⟩, True.intro⟩, step121310⟩, True.intro⟩, step121311⟩, True.intro⟩, step121312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73885 : Forces 14 118 12 [1,7,0,11,9,4,0,6,0,10,0,3,2] [] Required := by
  refine priced 102 [(2,p 0x366ad46cd4a0a94730939441c83c618830c2),(3,p 0x366ad46cd4a0a94730939441c834618830c2),(6,p 0x1b356a2a525044839839ca24418820c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step73886 : Forces 14 118 12 [1,7,0,0,9,4,11,6,0,10,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492913c618830c2),(139,p 0xd9ab515292812938d2c418820c2),(972,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step73887 : Forces 14 118 12 [1,7,0,0,9,4,0,6,11,10,0,3,2] [] Required := by
  refine priced 10004 [(278,p 0x366ad435691ab41528e61272913c618830c2),(278,p 0x366ad435691ab41528e612728f34618830c2),(555,p 0xd9ab51120e60e728d24318818c2)] ?_
  decide +kernel

theorem step73888 : Forces 14 118 12 [1,7,0,0,9,4,0,6,0,10,11,3,2] [] Required := by
  refine priced 5 [(1,p 0xa94941120e60e728d24318818c2),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step38811 : Forces 14 118 11 [1,7,0,0,9,4,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step73883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73884⟩, step73885⟩, True.intro⟩, True.intro⟩, step73886⟩, True.intro⟩, step73887⟩, True.intro⟩, step73888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38812 : Forces 14 118 11 [1,7,0,0,9,4,0,6,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step20888 : Forces 14 118 10 [1,7,0,0,9,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38807⟩, step38808⟩, True.intro⟩, True.intro⟩, step38809⟩, True.intro⟩, step38810⟩, step38811⟩, step38812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20889 : Forces 14 118 10 [1,7,0,0,0,4,9,6,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step38813 : Forces 14 118 11 [1,7,0,0,0,4,0,6,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step73889 : Forces 14 118 12 [1,7,10,0,0,4,0,6,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step121313 : Forces 14 118 13 [1,7,10,11,0,4,0,6,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step121314 : Forces 14 118 13 [1,7,10,11,12,4,0,6,9,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520a92730839439c8),(217,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step121315 : Forces 14 118 13 [1,7,10,11,0,4,12,6,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step121316 : Forces 14 118 13 [1,7,10,11,0,4,0,6,9,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step121317 : Forces 14 118 13 [1,7,10,11,0,4,0,6,9,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73890 : Forces 14 118 12 [1,7,10,11,0,4,0,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step121313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121314⟩, True.intro⟩, step121315⟩, True.intro⟩, True.intro⟩, step121316⟩, step121317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73891 : Forces 14 118 12 [1,7,10,0,11,4,0,6,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step73892 : Forces 14 118 12 [1,7,10,0,0,4,11,6,9,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step73893 : Forces 14 118 12 [1,7,10,0,0,4,0,6,9,11,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e62678c41862083102),(527,p 0x1b356a16b49324e61e68841842082102)] ?_
  decide +kernel

theorem step121318 : Forces 14 118 13 [1,7,10,0,0,4,0,6,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e62278c41852082902),(2,p 0x1b294914a41320e61e68841842082102),(2,p 0x14a5111ce61a2108)] ?_
  decide +kernel

theorem step154787 : Forces 14 118 14 [1,7,10,12,0,4,0,6,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step154788 : Forces 14 118 14 [1,7,10,12,13,4,0,6,9,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step154789 : Forces 14 118 14 [1,7,10,12,0,4,13,6,9,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step154790 : Forces 14 118 14 [1,7,10,12,0,4,0,6,9,13,11,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step121319 : Forces 14 118 13 [1,7,10,12,0,4,0,6,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step154787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154788⟩, True.intro⟩, step154789⟩, True.intro⟩, True.intro⟩, step154790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121320 : Forces 14 118 13 [1,7,10,0,12,4,0,6,9,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step121321 : Forces 14 118 13 [1,7,10,0,0,4,12,6,9,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121322 : Forces 14 118 13 [1,7,10,0,0,4,0,6,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step73894 : Forces 14 118 12 [1,7,10,0,0,4,0,6,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step121318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121319⟩, step121320⟩, True.intro⟩, step121321⟩, True.intro⟩, True.intro⟩, step121322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38814 : Forces 14 118 11 [1,7,10,0,0,4,0,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step73889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73890⟩, step73891⟩, True.intro⟩, step73892⟩, True.intro⟩, True.intro⟩, step73893⟩, step73894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73895 : Forces 14 118 12 [1,7,0,10,0,4,0,6,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step121323 : Forces 14 118 13 [1,7,11,10,0,4,0,6,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step121324 : Forces 14 118 13 [1,7,11,10,12,4,0,6,9,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520a92730839439c8),(217,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step121325 : Forces 14 118 13 [1,7,11,10,0,4,12,6,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step121326 : Forces 14 118 13 [1,7,11,10,0,4,0,6,9,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step121327 : Forces 14 118 13 [1,7,11,10,0,4,0,6,9,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step73896 : Forces 14 118 12 [1,7,11,10,0,4,0,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step121323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121324⟩, True.intro⟩, step121325⟩, True.intro⟩, True.intro⟩, step121326⟩, step121327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73897 : Forces 14 118 12 [1,7,0,10,11,4,0,6,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step73898 : Forces 14 118 12 [1,7,0,10,0,4,11,6,9,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step73899 : Forces 14 118 12 [1,7,0,10,0,4,0,6,9,11,0,3,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad435691ab41528e622414834618830c2),(333,p 0xd9ab51324e61e314824418820c2),(334,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step121328 : Forces 14 118 13 [1,7,0,10,0,4,0,6,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step154791 : Forces 14 118 14 [1,7,12,10,0,4,0,6,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step154792 : Forces 14 118 14 [1,7,12,10,13,4,0,6,9,0,11,3,2] [] Required := by
  refine priced 9997 [(833,p 0xd9aa48d520992730939441c8),(834,p 0x39ce)] ?_
  decide +kernel

theorem step154793 : Forces 14 118 14 [1,7,12,10,0,4,13,6,9,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step154794 : Forces 14 118 14 [1,7,12,10,0,4,0,6,9,13,11,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step121329 : Forces 14 118 13 [1,7,12,10,0,4,0,6,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step154791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154792⟩, True.intro⟩, step154793⟩, True.intro⟩, True.intro⟩, step154794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121330 : Forces 14 118 13 [1,7,0,10,12,4,0,6,9,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step121331 : Forces 14 118 13 [1,7,0,10,0,4,12,6,9,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121332 : Forces 14 118 13 [1,7,0,10,0,4,0,6,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73900 : Forces 14 118 12 [1,7,0,10,0,4,0,6,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step121328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121329⟩, True.intro⟩, step121330⟩, True.intro⟩, step121331⟩, True.intro⟩, True.intro⟩, step121332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38815 : Forces 14 118 11 [1,7,0,10,0,4,0,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step73895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73896⟩, True.intro⟩, step73897⟩, True.intro⟩, step73898⟩, True.intro⟩, True.intro⟩, step73899⟩, step73900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38816 : Forces 14 118 11 [1,7,0,0,10,4,0,6,9,0,0,3,2] [] Required := by
  refine priced 10004 [(180,p 0x6db35491aa41528e612729134618830c2),(361,p 0x6db35491aa41524e612729134618830c2),(180,p 0x6db35491aa41524e612728f34518828c2),(450,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step38817 : Forces 14 118 11 [1,7,0,0,0,4,10,6,9,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1b6ca524529044d24418820c2),(1,p 0x1b6ca52452903cd24418820c2),(1,p 0x1b5ca52452903cd24318818c2)] ?_
  decide +kernel

theorem step38818 : Forces 14 118 11 [1,7,0,0,0,4,0,6,9,10,0,3,2] [] Required := by
  refine priced 9996 [(516,p 0x6cd5a86ad235682a51cc4cf34618830c2),(94,p 0x6cd5a86ad235682a51cc44d34418820c2),(47,p 0x366ad431692a51cc44d2c418820c2),(94,p 0x366ad431692a49cc44d2c418820c2),(258,p 0x1b356a2649cc34d24418820c2)] ?_
  decide +kernel

theorem step38819 : Forces 14 118 11 [1,7,0,0,0,4,0,6,9,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step20890 : Forces 14 118 10 [1,7,0,0,0,4,0,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step38813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38814⟩, step38815⟩, step38816⟩, True.intro⟩, step38817⟩, True.intro⟩, True.intro⟩, step38818⟩, step38819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38820 : Forces 14 118 11 [1,7,0,0,0,4,0,6,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step73901 : Forces 14 118 12 [1,7,10,0,0,4,0,6,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step121333 : Forces 14 118 13 [1,7,10,11,0,4,0,6,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step121334 : Forces 14 118 13 [1,7,10,11,12,4,0,6,0,9,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step121335 : Forces 14 118 13 [1,7,10,11,0,4,12,6,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step121336 : Forces 14 118 13 [1,7,10,11,0,4,0,6,12,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step121337 : Forces 14 118 13 [1,7,10,11,0,4,0,6,0,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73902 : Forces 14 118 12 [1,7,10,11,0,4,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step121333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121334⟩, True.intro⟩, step121335⟩, True.intro⟩, step121336⟩, True.intro⟩, step121337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121338 : Forces 14 118 13 [1,7,10,0,11,4,0,6,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step121339 : Forces 14 118 13 [1,7,10,12,11,4,0,6,0,9,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step121340 : Forces 14 118 13 [1,7,10,0,11,4,12,6,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step121341 : Forces 14 118 13 [1,7,10,0,11,4,0,6,12,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step121342 : Forces 14 118 13 [1,7,10,0,11,4,0,6,0,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73903 : Forces 14 118 12 [1,7,10,0,11,4,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step121338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121339⟩, True.intro⟩, True.intro⟩, step121340⟩, True.intro⟩, step121341⟩, True.intro⟩, step121342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73904 : Forces 14 118 12 [1,7,10,0,0,4,11,6,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step73905 : Forces 14 118 12 [1,7,10,0,0,4,0,6,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step73906 : Forces 14 118 12 [1,7,10,0,0,4,0,6,0,9,11,3,2] [] Required := by
  refine priced 9 [(1,p 0xa94941320e61e68841842082102),(1,p 0x2a52504473986962106)] ?_
  decide +kernel

theorem step38821 : Forces 14 118 11 [1,7,10,0,0,4,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step73901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73902⟩, step73903⟩, True.intro⟩, step73904⟩, True.intro⟩, step73905⟩, True.intro⟩, step73906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38822 : Forces 14 118 11 [1,7,0,10,0,4,0,6,0,9,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step73907 : Forces 14 118 12 [1,7,0,0,10,4,0,6,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step121343 : Forces 14 118 13 [1,7,11,0,10,4,0,6,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step121344 : Forces 14 118 13 [1,7,11,12,10,4,0,6,0,9,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step121345 : Forces 14 118 13 [1,7,11,0,10,4,12,6,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step121346 : Forces 14 118 13 [1,7,11,0,10,4,0,6,12,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step121347 : Forces 14 118 13 [1,7,11,0,10,4,0,6,0,9,12,3,2] [] Required := by
  refine priced 10000 [(133,p 0x6cd4a0a94730939478c41862083102),(267,p 0x6cd4a0992730839478c41862083102),(1200,p 0x1529282241cc1ce51a2106)] ?_
  decide +kernel

theorem step73908 : Forces 14 118 12 [1,7,11,0,10,4,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step121343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121344⟩, True.intro⟩, True.intro⟩, step121345⟩, True.intro⟩, step121346⟩, True.intro⟩, step121347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73909 : Forces 14 118 12 [1,7,0,11,10,4,0,6,0,9,0,3,2] [] Required := by
  refine priced 102 [(2,p 0x366ad46cd4a0a94730939441c83c618830c2),(3,p 0x366ad46cd4a0a94730939441c834618830c2),(6,p 0x1b356a2a525044839839ca24418820c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step73910 : Forces 14 118 12 [1,7,0,0,10,4,11,6,0,9,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492913c618830c2),(139,p 0xd9ab515292812938d2c418820c2),(972,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step73911 : Forces 14 118 12 [1,7,0,0,10,4,0,6,11,9,0,3,2] [] Required := by
  refine priced 10004 [(278,p 0x366ad435691ab41528e61272913c618830c2),(278,p 0x366ad435691ab41528e612728f34618830c2),(555,p 0xd9ab51120e60e728d24318818c2)] ?_
  decide +kernel

theorem step73912 : Forces 14 118 12 [1,7,0,0,10,4,0,6,0,9,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38823 : Forces 14 118 11 [1,7,0,0,10,4,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step73907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73908⟩, step73909⟩, True.intro⟩, True.intro⟩, step73910⟩, True.intro⟩, step73911⟩, True.intro⟩, step73912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38824 : Forces 14 118 11 [1,7,0,0,0,4,10,6,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step38825 : Forces 14 118 11 [1,7,0,0,0,4,0,6,10,9,0,3,2] [] Required := by
  refine priced 9996 [(516,p 0x6cd5a86ad235682a51cc4cf34618830c2),(94,p 0x6cd5a86ad235682a51cc44d34418820c2),(47,p 0x366ad431692a51cc44d2c418820c2),(94,p 0x366ad431692a49cc44d2c418820c2),(258,p 0x1b356a2649cc34d24418820c2)] ?_
  decide +kernel

theorem step38826 : Forces 14 118 11 [1,7,0,0,0,4,0,6,0,9,10,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1729282641cc3cd24418820c2),(555,p 0x1729282241cc3cd24318818c2),(556,p 0x1529282241cc3cd24318818c2),(555,p 0x1525281e39cc34b24318818c2)] ?_
  decide +kernel

theorem step20891 : Forces 14 118 10 [1,7,0,0,0,4,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step38820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38821⟩, step38822⟩, step38823⟩, True.intro⟩, step38824⟩, True.intro⟩, step38825⟩, True.intro⟩, step38826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38827 : Forces 14 118 11 [1,7,0,0,0,4,0,6,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step38828 : Forces 14 118 11 [1,7,10,0,0,4,0,6,0,0,9,3,2] [] Required := by
  refine priced 10001 [(417,p 0x36a94941120e61a68841842082102),(416,p 0x36a92941120e61a68841842082102),(417,p 0x36a92941120e61a58841842082102),(417,p 0x2e992940f1ce61a2108),(1666,p 0x2a992940f1ce61a2108),(417,p 0xaa64a501ce71a2108),(417,p 0xaa64a501ce7162108)] ?_
  decide +kernel

theorem step73913 : Forces 14 118 12 [1,7,0,10,0,4,0,6,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step73914 : Forces 14 118 12 [1,7,11,10,0,4,0,6,0,0,9,3,2] [] Required := by
  refine priced 10000 [(1818,p 0x36a92941120e61a3148),(909,p 0xaa64a50447398314a),(909,p 0x94a4294a),(1819,p 0x4a52)] ?_
  decide +kernel

theorem step154795 : Forces 14 118 14 [1,7,0,10,11,4,0,6,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step154796 : Forces 14 118 14 [1,7,13,10,11,4,0,6,0,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step154797 : Forces 14 118 14 [1,7,0,10,11,4,13,6,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step154798 : Forces 14 118 14 [1,7,0,10,11,4,0,6,13,0,9,3,2] [] Required := by
  refine priced 9997 [(833,p 0xd9aa48d520992730939441c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step154799 : Forces 14 118 14 [1,7,0,10,11,4,0,6,0,13,9,3,2] [] Required := by
  refine collision 3 6 9 12 25 ?_
  decide +kernel

theorem step121348 : Forces 14 118 13 [1,7,0,10,11,4,0,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step154795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154797⟩, True.intro⟩, step154798⟩, step154799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73915 : Forces 14 118 12 [1,7,0,10,11,4,0,6,0,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step121348
  decide +kernel

theorem step73916 : Forces 14 118 12 [1,7,0,10,0,4,11,6,0,0,9,3,2] [] Required := by
  refine priced 10002 [(952,p 0x1b5ca4a04a4e252622394824418820c2),(477,p 0xdaa525025271e314824418820c2),(476,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step154800 : Forces 14 118 14 [1,7,0,10,0,4,0,6,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step179271 : Forces 14 118 16 [1,7,13,10,0,4,0,6,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step184131 : Forces 14 118 17 [1,7,13,10,15,4,0,6,11,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step184132 : Forces 14 118 17 [1,7,13,10,15,4,16,6,11,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step184133 : Forces 14 118 17 [1,7,13,10,15,4,0,6,11,16,9,3,2] [] Required := by
  refine collision 1 4 9 13 30 ?_
  decide +kernel

theorem step179272 : Forces 14 118 16 [1,7,13,10,15,4,0,6,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step184131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184132⟩, True.intro⟩, True.intro⟩, step184133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179273 : Forces 14 118 16 [1,7,13,10,0,4,15,6,11,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step179274 : Forces 14 118 16 [1,7,13,10,0,4,0,6,11,15,9,3,2] [] Required := by
  refine priced 5 [(1,p 0x1120e61a3148),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step170722 : Forces 14 118 15 [1,7,13,10,0,4,0,6,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step179271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179272⟩, True.intro⟩, step179273⟩, True.intro⟩, True.intro⟩, step179274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154801 : Forces 14 118 14 [1,7,13,10,0,4,0,6,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170722
  decide +kernel

theorem step154802 : Forces 14 118 14 [1,7,0,10,13,4,0,6,11,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step154803 : Forces 14 118 14 [1,7,0,10,0,4,13,6,11,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step154804 : Forces 14 118 14 [1,7,0,10,0,4,0,6,11,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step121349 : Forces 14 118 13 [1,7,0,10,0,4,0,6,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step154800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154801⟩, True.intro⟩, step154802⟩, True.intro⟩, step154803⟩, True.intro⟩, True.intro⟩, step154804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73917 : Forces 14 118 12 [1,7,0,10,0,4,0,6,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step121349
  decide +kernel

theorem step73918 : Forces 14 118 12 [1,7,0,10,0,4,0,6,0,11,9,3,2] [] Required := by
  refine priced 10001 [(185,p 0xd9a941528e626414834618830c2),(371,p 0xd94941320e61e314824418820c2),(185,p 0xb94941120e61e314824418820c2),(1111,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step38829 : Forces 14 118 11 [1,7,0,10,0,4,0,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step73913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73914⟩, True.intro⟩, step73915⟩, True.intro⟩, step73916⟩, True.intro⟩, step73917⟩, step73918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38830 : Forces 14 118 11 [1,7,0,0,10,4,0,6,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step38831 : Forces 14 118 11 [1,7,0,0,0,4,10,6,0,0,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step73919 : Forces 14 118 12 [1,7,0,0,0,4,0,6,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step73920 : Forces 14 118 12 [1,7,11,0,0,4,0,6,10,0,9,3,2] [] Required := by
  refine priced 16 [(2,p 0x1b294914a41320e61a68841842082102),(1,p 0x14a5111ce61a2108),(3,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step154805 : Forces 14 118 14 [1,7,0,11,0,4,0,6,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step179275 : Forces 14 118 16 [1,7,13,11,0,4,0,6,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step186061 : Forces 14 118 18 [1,7,13,11,15,4,0,6,10,0,9,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step186062 : Forces 14 118 18 [1,7,13,11,15,4,17,6,10,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step186063 : Forces 14 118 18 [1,7,13,11,15,4,0,6,10,17,9,3,2] [] Required := by
  refine collision 1 4 9 13 31 ?_
  decide +kernel

theorem step184134 : Forces 14 118 17 [1,7,13,11,15,4,0,6,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step186061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186062⟩, True.intro⟩, True.intro⟩, step186063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179276 : Forces 14 118 16 [1,7,13,11,15,4,0,6,10,0,9,3,2] [] Required := by
  refine advance 7 9 ?_ step184134
  decide +kernel

theorem step179277 : Forces 14 118 16 [1,7,13,11,0,4,15,6,10,0,9,3,2] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step179278 : Forces 14 118 16 [1,7,13,11,0,4,0,6,10,15,9,3,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step170723 : Forces 14 118 15 [1,7,13,11,0,4,0,6,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step179275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179276⟩, True.intro⟩, step179277⟩, True.intro⟩, True.intro⟩, step179278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154806 : Forces 14 118 14 [1,7,13,11,0,4,0,6,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170723
  decide +kernel

theorem step154807 : Forces 14 118 14 [1,7,0,11,13,4,0,6,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step154808 : Forces 14 118 14 [1,7,0,11,0,4,13,6,10,0,9,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x36529229481e314824418820c2),(1428,p 0x14a50629418c6)] ?_
  decide +kernel

theorem step154809 : Forces 14 118 14 [1,7,0,11,0,4,0,6,10,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step121350 : Forces 14 118 13 [1,7,0,11,0,4,0,6,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step154805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154806⟩, True.intro⟩, step154807⟩, True.intro⟩, step154808⟩, True.intro⟩, True.intro⟩, step154809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73921 : Forces 14 118 12 [1,7,0,11,0,4,0,6,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step121350
  decide +kernel

theorem step73922 : Forces 14 118 12 [1,7,0,0,11,4,0,6,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce71218c6)] ?_
  decide +kernel

theorem step73923 : Forces 14 118 12 [1,7,0,0,0,4,11,6,10,0,9,3,2] [] Required := by
  refine priced 10000 [(909,p 0x6cd524529044f24418820c2),(1364,p 0x52943491c318818c2),(454,p 0xa52869218c6)] ?_
  decide +kernel

theorem step73924 : Forces 14 118 12 [1,7,0,0,0,4,0,6,10,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step38832 : Forces 14 118 11 [1,7,0,0,0,4,0,6,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step73919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73920⟩, step73921⟩, step73922⟩, True.intro⟩, step73923⟩, True.intro⟩, True.intro⟩, step73924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38833 : Forces 14 118 11 [1,7,0,0,0,4,0,6,0,10,9,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1729282641cc3cd24418820c2),(555,p 0x1729282241cc3cd24318818c2),(556,p 0x1529282241cc3cd24318818c2),(555,p 0x1525281e39cc34b24318818c2)] ?_
  decide +kernel

theorem step20892 : Forces 14 118 10 [1,7,0,0,0,4,0,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step38827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38828⟩, step38829⟩, step38830⟩, True.intro⟩, step38831⟩, True.intro⟩, step38832⟩, step38833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
