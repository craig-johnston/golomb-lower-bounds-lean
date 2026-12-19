import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22342 : Forces 14 118 10 [3,1,0,0,0,0,0,7,0,5,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step22343 : Forces 14 118 10 [3,1,9,0,0,0,0,7,0,5,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0xd9ab51729282689e68a41852082102),(769,p 0xd9ab51529282689a58841842082102),(1539,p 0x94a479a294a),(769,p 0x1a294a)] ?_
  decide +kernel

theorem step22344 : Forces 14 118 10 [3,1,0,9,0,0,0,7,0,5,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a9a2394834518828c2),(1,p 0xd9ab51529282689e314824418820c2)] ?_
  decide +kernel

theorem step41876 : Forces 14 118 11 [3,1,0,0,9,0,0,7,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step41877 : Forces 14 118 11 [3,1,10,0,9,0,0,7,0,5,0,6,2] [] Required := by
  refine priced 10000 [(435,p 0x6cd5a8d9694154c831468a41852082902),(435,p 0x6cd5a8b94941544831468a41852082902),(217,p 0x6cd5a8a94941344731468841842082102),(217,p 0x366ad454a4a09a2398a2c420c2104),(1087,p 0x318c)] ?_
  decide +kernel

theorem step41878 : Forces 14 118 11 [3,1,0,10,9,0,0,7,0,5,0,6,2] [] Required := by
  refine priced 10003 [(78,p 0x6cd5a8d9694154c8314418834618830c2),(155,p 0x6cd5a8d9694154c8314418834518828c2),(542,p 0x6cd5a8d9694154c8314398834518828c2),(155,p 0x6cd5a8b94941544831439882c518828c2),(78,p 0x6cd5a8a94941344831439882c518828c2)] ?_
  decide +kernel

theorem step80096 : Forces 14 118 12 [3,1,0,0,9,10,0,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step80097 : Forces 14 118 12 [3,1,11,0,9,10,0,7,0,5,0,6,2] [] Required := by
  refine priced 10004 [(426,p 0x366ad46cb4a0a92730839468a41852082902),(638,p 0x366ad45ca4a0a90730839468a41852082102),(213,p 0x366ad454a4a0890730739458841842082102)] ?_
  decide +kernel

theorem step80098 : Forces 14 118 12 [3,1,0,11,9,10,0,7,0,5,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(222,p 0x1b356a2e52504c839841ca2c518828c2)] ?_
  decide +kernel

theorem step128131 : Forces 14 118 13 [3,1,0,0,9,10,11,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128132 : Forces 14 118 13 [3,1,12,0,9,10,11,7,0,5,0,6,2] [] Required := by
  refine priced 9998 [(370,p 0xd9ab51b2d2814938949868a41852082902),(741,p 0x6cd5a8b94940a49c68a41852082102),(185,p 0x1b356a2a52502c420c2104)] ?_
  decide +kernel

theorem step128133 : Forces 14 118 13 [3,1,0,12,9,10,11,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step128134 : Forces 14 118 13 [3,1,0,0,9,10,11,7,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step128135 : Forces 14 118 13 [3,1,0,0,9,10,11,7,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step80099 : Forces 14 118 12 [3,1,0,0,9,10,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step128131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128132⟩, step128133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128134⟩, True.intro⟩, step128135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80100 : Forces 14 118 12 [3,1,0,0,9,10,0,7,11,5,0,6,2] [] Required := by
  refine priced 10006 [(234,p 0x366ad435691ab41528e614728f34518828c2),(79,p 0x366ad435691ab41524e610728f34518828c2),(546,p 0x366ad4356916b41524e610728f34518828c2),(79,p 0x366ad4356916b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step80101 : Forces 14 118 12 [3,1,0,0,9,10,0,7,0,5,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step41879 : Forces 14 118 11 [3,1,0,0,9,10,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80097⟩, step80098⟩, True.intro⟩, True.intro⟩, step80099⟩, True.intro⟩, step80100⟩, True.intro⟩, step80101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41880 : Forces 14 118 11 [3,1,0,0,9,0,10,7,0,5,0,6,2] [] Required := by
  refine priced 10003 [(714,p 0x6cd5a8b94940a49c890628d2c518820c2),(715,p 0x6cd5a8b94940a49c890628d24418820c2)] ?_
  decide +kernel

theorem step41881 : Forces 14 118 11 [3,1,0,0,9,0,0,7,10,5,0,6,2] [] Required := by
  refine priced 9998 [(294,p 0x6cd5a86ad235682ea94629134618830c2),(235,p 0x6cd5a86ad235682a990628f34518828c2),(59,p 0x6cd5a86ad22d682a990628f34518828c2),(236,p 0x6cd5a86ad22d682a990628d2c518828c2),(58,p 0x366ad42d692a990628d2c518828c2)] ?_
  decide +kernel

theorem step41882 : Forces 14 118 11 [3,1,0,0,9,0,0,7,0,5,10,6,2] [] Required := by
  refine priced 10000 [(172,p 0x1b35282a990629134618828c2),(173,p 0x1b31282a990628f2c518828c2),(517,p 0x17292826890628d2c518820c2),(172,p 0x17292826890628d24418818c2),(518,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22345 : Forces 14 118 10 [3,1,0,0,9,0,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step41876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41877⟩, step41878⟩, True.intro⟩, step41879⟩, step41880⟩, True.intro⟩, step41881⟩, True.intro⟩, step41882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41883 : Forces 14 118 11 [3,1,0,0,0,9,0,7,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step41884 : Forces 14 118 11 [3,1,10,0,0,9,0,7,0,5,0,6,2] [] Required := by
  refine priced 10003 [(299,p 0x6cd5a8d9a941528e62278c41862083102),(149,p 0x6cd5a8b94941320e61e68841842082102),(746,p 0x6cd5a8a94941320e61e68841842082102),(149,p 0x6cd5a8a94941120e61e58841842082102),(597,p 0x12948739c294a),(448,p 0x294a)] ?_
  decide +kernel

theorem step41885 : Forces 14 118 11 [3,1,0,10,0,9,0,7,0,5,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618828c2),(416,p 0x6cd5a8a94941320e61e31482c418820c2),(417,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step80102 : Forces 14 118 12 [3,1,0,0,10,9,0,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step158323 : Forces 14 118 14 [3,1,11,0,10,9,0,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158324 : Forces 14 118 14 [3,1,11,13,10,9,0,7,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step172531 : Forces 14 118 15 [3,1,11,0,10,9,13,7,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172532 : Forces 14 118 15 [3,1,11,14,10,9,13,7,0,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step172533 : Forces 14 118 15 [3,1,11,0,10,9,13,7,14,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step172534 : Forces 14 118 15 [3,1,11,0,10,9,13,7,0,5,14,6,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step158325 : Forces 14 118 14 [3,1,11,0,10,9,13,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step172531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172533⟩, True.intro⟩, step172534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158326 : Forces 14 118 14 [3,1,11,0,10,9,0,7,13,5,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1b356a1ab48d5a0a94730939478c41862083102),(555,p 0x6cd5a8990730739458841842082102)] ?_
  decide +kernel

theorem step158327 : Forces 14 118 14 [3,1,11,0,10,9,0,7,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step128136 : Forces 14 118 13 [3,1,11,0,10,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step158323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158324⟩, True.intro⟩, True.intro⟩, step158325⟩, True.intro⟩, step158326⟩, True.intro⟩, step158327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80103 : Forces 14 118 12 [3,1,11,0,10,9,0,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step128136
  decide +kernel

theorem step80104 : Forces 14 118 12 [3,1,0,11,10,9,0,7,0,5,0,6,2] [] Required := by
  refine priced 10003 [(167,p 0x366ad46cd4a0a94730839441c834618830c2),(333,p 0x366ad46cd4a0a94730839441c834518828c2),(333,p 0x1b356a2a52504c839841ca2c418820c2),(334,p 0x1b356a2a525044839839ca2c418820c2)] ?_
  decide +kernel

theorem step128137 : Forces 14 118 13 [3,1,0,0,10,9,11,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172535 : Forces 14 118 15 [3,1,12,0,10,9,11,7,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172536 : Forces 14 118 15 [3,1,12,14,10,9,11,7,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step172537 : Forces 14 118 15 [3,1,12,0,10,9,11,7,14,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step172538 : Forces 14 118 15 [3,1,12,0,10,9,11,7,0,5,14,6,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step158328 : Forces 14 118 14 [3,1,12,0,10,9,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step172535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172537⟩, True.intro⟩, step172538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128138 : Forces 14 118 13 [3,1,12,0,10,9,11,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step158328
  decide +kernel

theorem step128139 : Forces 14 118 13 [3,1,0,12,10,9,11,7,0,5,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step128140 : Forces 14 118 13 [3,1,0,0,10,9,11,7,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step128141 : Forces 14 118 13 [3,1,0,0,10,9,11,7,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step80105 : Forces 14 118 12 [3,1,0,0,10,9,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step128137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128138⟩, step128139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128140⟩, True.intro⟩, step128141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80106 : Forces 14 118 12 [3,1,0,0,10,9,0,7,11,5,0,6,2] [] Required := by
  refine priced 10006 [(234,p 0x366ad435691ab41528e614728f34518828c2),(79,p 0x366ad435691ab41524e610728f34518828c2),(546,p 0x366ad4356916b41524e610728f34518828c2),(79,p 0x366ad4356916b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step80107 : Forces 14 118 12 [3,1,0,0,10,9,0,7,0,5,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step41886 : Forces 14 118 11 [3,1,0,0,10,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80103⟩, step80104⟩, True.intro⟩, True.intro⟩, step80105⟩, True.intro⟩, step80106⟩, True.intro⟩, step80107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41887 : Forces 14 118 11 [3,1,0,0,0,9,10,7,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44d24418820c2)] ?_
  decide +kernel

theorem step41888 : Forces 14 118 11 [3,1,0,0,0,9,0,7,10,5,0,6,2] [] Required := by
  refine priced 10002 [(309,p 0x6cd5a86ad235682e51cc4cf34618830c2),(103,p 0x6cd5a86ad235682a51cc4cf34618828c2),(103,p 0x6cd5a86ad235682a51cc44d34618828c2),(104,p 0x6cd5a86ad22d682a51cc44d34618828c2),(412,p 0x1b356a2641cc3cd24418820c2),(206,p 0x1ce70e18c4)] ?_
  decide +kernel

theorem step41889 : Forces 14 118 11 [3,1,0,0,0,9,0,7,0,5,10,6,2] [] Required := by
  refine priced 10000 [(909,p 0x1729282641cc3cd24418820c2),(455,p 0x1729282641cc3cd24418818c2),(454,p 0x1529282241cc34d24418818c2)] ?_
  decide +kernel

theorem step22346 : Forces 14 118 10 [3,1,0,0,0,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step41883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41884⟩, step41885⟩, step41886⟩, True.intro⟩, step41887⟩, True.intro⟩, step41888⟩, True.intro⟩, step41889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22347 : Forces 14 118 10 [3,1,0,0,0,0,9,7,0,5,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0xd9ab51b2d2814939344f2c518828c2),(209,p 0xd9ab517292814939144d2c518828c2),(208,p 0xd9ab517292814939144d24418820c2),(417,p 0xd9ab515292814939144d24418820c2),(208,p 0xd9ab51529281493913cd24418820c2),(208,p 0xd9ab51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step22348 : Forces 14 118 10 [3,1,0,0,0,0,0,7,9,5,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad05554cf34518828c2)] ?_
  decide +kernel

theorem step22349 : Forces 14 118 10 [3,1,0,0,0,0,0,7,0,5,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x365a5055344f34518828c2),(2,p 0x2a52504d13cd24418820c2),(2,p 0x264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step12088 : Forces 14 118 9 [3,1,0,0,0,0,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step22342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22343⟩, step22344⟩, step22345⟩, step22346⟩, step22347⟩, True.intro⟩, step22348⟩, True.intro⟩, step22349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5224 : Forces 14 118 8 [3,1,0,0,0,0,0,7,0,5,0,6,2] [] Required := by
  refine advance 11 13 ?_ step12088
  decide +kernel

theorem step5225 : Forces 14 118 8 [3,1,0,0,0,0,0,0,7,5,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0x1b356a1ab49755344f34518828c2),(139,p 0x1b356a1ab4955533cb24418820c2),(139,p 0x1ab59344f3491c318818c2),(139,p 0xf18c60e18c4)] ?_
  decide +kernel

theorem step5226 : Forces 14 118 8 [3,1,0,0,0,0,0,0,0,5,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x6d755344f34518828c2),(2,p 0x5554d13cd24418820c2),(2,p 0x4d344f3491c318818c2)] ?_
  decide +kernel

theorem step2204 : Forces 14 118 7 [3,1,0,0,0,0,0,0,0,0,5,0,2] [6] Required := by
  refine priced 58 [(4,p 0xd9ac59b6d755344f34518828c2),(2,p 0xd9ac59b5554d13cd24418820c2),(2,p 0xd9ac5954d344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2205 : Forces 14 118 7 [3,1,6,0,0,0,0,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(374,p 0x6cd62cdb6baa9a278c41852082902),(442,p 0x6cd62cdaeaa689e68a41852082902),(170,p 0x6cd62cbae9a689a58841842082102),(136,p 0x1b358b2eba689e6922106),(783,p 0x6cd62cba69a279a2108)] ?_
  decide +kernel

theorem step2206 : Forces 14 118 7 [3,1,0,6,0,0,0,0,0,0,5,0,2] [] Required := by
  refine priced 10001 [(667,p 0x6cd62cdb6ba69a239482c518828c2),(444,p 0x6cd62cdaaaa689e314824418820c2),(222,p 0x6cd62cbaa9a689a314824418820c2),(223,p 0x6cd62c9a279a294a)] ?_
  decide +kernel

theorem step2207 : Forces 14 118 7 [3,1,0,0,6,0,0,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x6cd62cdb6ba6990628f2c518828c2),(834,p 0x6cd62cba69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step5227 : Forces 14 118 8 [3,1,0,0,0,6,0,0,0,0,5,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cdb6baa49cc44f34518828c2),(2,p 0x6cd62cdaaaa641cc3cd24418820c2),(2,p 0x6cd62caa69a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step5228 : Forces 14 118 8 [3,1,7,0,0,6,0,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0x366b166db5d524e62278c41852082902),(62,p 0x366b166d755320e62278a41852082902),(27,p 0x366b166d755320e61e68a41852082902),(418,p 0x366b166d755320e61e68841842082102),(27,p 0x366b166d74d31ce61e68841842082102),(10,p 0x366b166534d11ce61a3108),(99,p 0x366b165d34d11ce61a2908),(275,p 0x366b165534d11ce61a2108),(89,p 0xd9ac5954d320e71a2108),(10,p 0xd9ac5954d120e7162108),(179,p 0x366b164d11ce7162108)] ?_
  decide +kernel

theorem step5229 : Forces 14 118 8 [3,1,0,7,0,6,0,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(308,p 0x366b166db6d524e626414834618830c2),(69,p 0x366b166db5d324e622394834618828c2),(34,p 0x366b166d74d324e61e314824418820c2),(788,p 0x366b166d74d320e61e314824418820c2),(34,p 0x366b166574d320e61e314824418820c2),(68,p 0x366b165d54d320e61a314824418820c2),(172,p 0x6cc62c9a239ce),(239,p 0x358c264210)] ?_
  decide +kernel

theorem step5230 : Forces 14 118 8 [3,1,0,0,7,6,0,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(82,p 0x366b166db6d524e612729134618830c2),(81,p 0x366b166db6d524e612728f34618830c2),(82,p 0x366b166db65524e612728f34618830c2),(408,p 0x366b166db5d324e610728f34618828c2),(123,p 0x366b166d54d120e60e728d1c318818c2),(734,p 0x366b165d54d11ce60e728b1c318818c2),(449,p 0xc6304210)] ?_
  decide +kernel

theorem step5231 : Forces 14 118 8 [3,1,0,0,0,6,7,0,0,0,5,0,2] [] Required := by
  refine priced 9999 [(377,p 0x366b166db5ca41c4a0c44f34518828c2),(566,p 0x366b166d74c941c4a0c3cf24418820c2),(189,p 0x366b166d74c941c420c3cd24418820c2),(189,p 0x366b166574c841c420c3cb1c318818c2),(377,p 0x1b358b2a9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step5232 : Forces 14 118 8 [3,1,0,0,0,6,0,7,0,0,5,0,2] [] Required := by
  refine priced 9999 [(352,p 0x366b166db35282a49cc4d134618830c2),(141,p 0x366b166d729282649cc3cd24418820c2),(493,p 0x366b166d729282641cc3cd24418820c2),(141,p 0x366b165d325282241cc34b24418818c2),(281,p 0x366b165d325282239cc34b1c318818c2),(141,p 0x366b1655325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5233 : Forces 14 118 8 [3,1,0,0,0,6,0,0,7,0,5,0,2] [] Required := by
  refine priced 10003 [(122,p 0x366b166cd524daa49cc4d134618830c2),(61,p 0x366b166cd524ba649cc44f34618828c2),(427,p 0x366b166cd524ba649cc44f2c518828c2),(244,p 0x366b166cb524aa649cc3cd24418820c2),(244,p 0x366b166cb5249a649cc3cd24418820c2),(365,p 0xd9ac58a52899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step5234 : Forces 14 118 8 [3,1,0,0,0,6,0,0,0,7,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0x366b16358a36baa49cc44f34518828c2),(62,p 0x366b16358a2eaa641cc44f2c518828c2),(27,p 0x366b16358a2eaa641cc3cd2c518828c2),(418,p 0x366b16358a2eaa641cc3cd24418820c2),(27,p 0x366b16358a2e9a639cc3cd24418820c2),(10,p 0x366b16318a269a239cc34d1c318818c2),(99,p 0x1b358b269a239cc34b1c318818c2),(275,p 0x1b358b269a239cc3491c318818c2),(10,p 0x6cd62c9a641ce3491c318818c2),(79,p 0x366b164d320e71a48e18c4),(10,p 0x366b164d120e71648e18c4),(179,p 0x366b164d11ce7162108)] ?_
  decide +kernel

theorem step12089 : Forces 14 118 9 [3,1,0,0,0,6,0,0,0,0,5,7,2] [8] Required := by
  refine priced 58 [(4,p 0xdb6baa49cc44f34518828c2),(2,p 0xdaaaa641cc3cd24418820c2),(2,p 0xaa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12090 : Forces 14 118 9 [3,1,8,0,0,6,0,0,0,0,5,7,2] [] Required := by
  refine collision 1 3 11 13 9 ?_
  decide +kernel

theorem step12091 : Forces 14 118 9 [3,1,0,8,0,6,0,0,0,0,5,7,2] [] Required := by
  refine priced 9997 [(222,p 0x6db5d524e622394834618828c2),(222,p 0x6db5d324e622394834518828c2),(889,p 0x6d74d320e61e314824418820c2),(445,p 0x1344739c294a)] ?_
  decide +kernel

theorem step12092 : Forces 14 118 9 [3,1,0,0,8,6,0,0,0,0,5,7,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step12093 : Forces 14 118 9 [3,1,0,0,0,6,8,0,0,0,5,7,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step12094 : Forces 14 118 9 [3,1,0,0,0,6,0,8,0,0,5,7,2] [] Required := by
  refine priced 9999 [(238,p 0x6db35282a49cc4d134618830c2),(714,p 0x6d729282641cc3cd24418820c2),(953,p 0x5d325282239cc34b1c318818c2),(476,p 0x94a42108)] ?_
  decide +kernel

theorem step41890 : Forces 14 118 11 [3,1,0,0,0,6,0,0,8,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step41891 : Forces 14 118 11 [3,1,10,0,0,6,0,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step41892 : Forces 14 118 11 [3,1,0,10,0,6,0,0,8,0,5,7,2] [] Required := by
  refine priced 10000 [(169,p 0x366a926d524e626414834618830c2),(170,p 0x366a925d324e622394834618828c2),(1017,p 0x365a924d320e61e314824418820c2),(339,p 0x44739c294a)] ?_
  decide +kernel

theorem step41893 : Forces 14 118 11 [3,1,0,0,10,6,0,0,8,0,5,7,2] [] Required := by
  refine priced 9999 [(952,p 0x366a925d324e610728f2c518828c2),(477,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step41894 : Forces 14 118 11 [3,1,0,0,0,6,10,0,8,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x365a924c941c420c3cd24418820c2),(1,p 0x17294926420e34b1c318818c2),(1,p 0x2108162108)] ?_
  decide +kernel

theorem step80108 : Forces 14 118 12 [3,1,0,0,0,6,0,10,8,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step80109 : Forces 14 118 12 [3,1,11,0,0,6,0,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step158329 : Forces 14 118 14 [3,1,0,11,0,6,0,10,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step158330 : Forces 14 118 14 [3,1,13,11,0,6,0,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step180241 : Forces 14 118 16 [3,1,0,11,13,6,0,10,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step180242 : Forces 14 118 16 [3,1,15,11,13,6,0,10,8,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step184615 : Forces 14 118 17 [3,1,0,11,13,6,15,10,8,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184616 : Forces 14 118 17 [3,1,16,11,13,6,15,10,8,0,5,7,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step184617 : Forces 14 118 17 [3,1,0,11,13,6,15,10,8,16,5,7,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step180243 : Forces 14 118 16 [3,1,0,11,13,6,15,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step184615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180244 : Forces 14 118 16 [3,1,0,11,13,6,0,10,8,15,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step172539 : Forces 14 118 15 [3,1,0,11,13,6,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step180241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180243⟩, True.intro⟩, True.intro⟩, step180244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158331 : Forces 14 118 14 [3,1,0,11,13,6,0,10,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step172539
  decide +kernel

theorem step158332 : Forces 14 118 14 [3,1,0,11,0,6,13,10,8,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x36629229481e314824418820c2),(1,p 0xa528314a1c318818c2),(2,p 0x294a)] ?_
  decide +kernel

theorem step158333 : Forces 14 118 14 [3,1,0,11,0,6,0,10,8,13,5,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step128142 : Forces 14 118 13 [3,1,0,11,0,6,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step158329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158330⟩, True.intro⟩, step158331⟩, True.intro⟩, step158332⟩, True.intro⟩, True.intro⟩, step158333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80110 : Forces 14 118 12 [3,1,0,11,0,6,0,10,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step128142
  decide +kernel

theorem step80111 : Forces 14 118 12 [3,1,0,0,11,6,0,10,8,0,5,7,2] [] Required := by
  refine priced 10005 [(167,p 0x1b35491aa41728e612729134618830c2),(166,p 0x1b35491aa41524e612729134618830c2),(334,p 0x1b35491aa41524e612728f34618830c2),(1000,p 0x52943c739848e18c4)] ?_
  decide +kernel

theorem step80112 : Forces 14 118 12 [3,1,0,0,0,6,11,10,8,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cc52452903cd24418820c2),(1,p 0x52943491c318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step80113 : Forces 14 118 12 [3,1,0,0,0,6,0,10,8,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step41895 : Forces 14 118 11 [3,1,0,0,0,6,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step80108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80109⟩, step80110⟩, step80111⟩, True.intro⟩, step80112⟩, True.intro⟩, True.intro⟩, step80113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41896 : Forces 14 118 11 [3,1,0,0,0,6,0,0,8,10,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22350 : Forces 14 118 10 [3,1,0,0,0,6,0,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step41890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41891⟩, step41892⟩, step41893⟩, True.intro⟩, step41894⟩, step41895⟩, True.intro⟩, step41896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12095 : Forces 14 118 9 [3,1,0,0,0,6,0,0,8,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step22350
  decide +kernel

theorem step12096 : Forces 14 118 9 [3,1,0,0,0,6,0,0,0,8,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f34518828c2),(2,p 0x2aaa641cc3cd24418820c2),(2,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5235 : Forces 14 118 8 [3,1,0,0,0,6,0,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step12089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12090⟩, step12091⟩, step12092⟩, True.intro⟩, step12093⟩, step12094⟩, step12095⟩, step12096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2208 : Forces 14 118 7 [3,1,0,0,0,6,0,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step5227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5228⟩, step5229⟩, step5230⟩, True.intro⟩, step5231⟩, step5232⟩, step5233⟩, step5234⟩, True.intro⟩, step5235⟩, True.intro⟩
  decide +kernel

theorem step2209 : Forces 14 118 7 [3,1,0,0,0,0,6,0,0,0,5,0,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd62cdb6b94839344f2c518828c2),(555,p 0x6cd62cdae99283913cd24418820c2),(556,p 0x6cd62caa6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step5236 : Forces 14 118 8 [3,1,0,0,0,0,0,6,0,0,5,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cdb65a5055344f34518828c2),(2,p 0x6cd62cdaa52504d13cd24418820c2),(2,p 0x6cd62caa64a5044f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step5237 : Forces 14 118 8 [3,1,7,0,0,0,0,6,0,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0x366b166db2d282a9a278c41852082902),(62,p 0x366b166d72928268a278a41852082902),(27,p 0x366b166d729282689e68a41852082902),(418,p 0x366b166d729282689e68841842082102),(27,p 0x366b166d725282679e68841842082102),(10,p 0x366b1665325282279a3108),(99,p 0x366b165d325282279a2908),(275,p 0x366b1655325282279a2108),(89,p 0x366b1655325282269a2108),(10,p 0xd9ac5952529226962108),(179,p 0x366b1625291e6962108)] ?_
  decide +kernel

theorem step5238 : Forces 14 118 8 [3,1,0,7,0,0,0,6,0,0,5,0,2] [] Required := by
  refine priced 10001 [(108,p 0x366b166db35282e9a6414834618830c2),(107,p 0x366b166db2d28269a241482c518828c2),(323,p 0x366b166db2d28269a239482c518828c2),(107,p 0x366b166d92d28269a239482c518828c2),(215,p 0x366b166d729282689e314824418820c2),(430,p 0x366b1665525282689a314824418820c2),(108,p 0xd9ac5894a489a294a)] ?_
  decide +kernel

theorem step5239 : Forces 14 118 8 [3,1,0,0,7,0,0,6,0,0,5,0,2] [] Required := by
  refine priced 13 [(1,p 0x366b166db2d282a990628f34518828c2),(1,p 0x366b165d325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step5240 : Forces 14 118 8 [3,1,0,0,0,7,0,6,0,0,5,0,2] [] Required := by
  refine priced 9999 [(352,p 0x366b166db35282a49cc4d134618830c2),(141,p 0x366b166d729282649cc3cd24418820c2),(493,p 0x366b166d729282641cc3cd24418820c2),(141,p 0x366b165d325282241cc34b24418818c2),(281,p 0x366b165d325282239cc34b1c318818c2),(141,p 0x366b1655325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5241 : Forces 14 118 8 [3,1,0,0,0,0,7,6,0,0,5,0,2] [] Required := by
  refine priced 10000 [(741,p 0x366b166d92d2814939344f2c518828c2),(370,p 0x366b166d525281293913cb24418820c2),(370,p 0x366b165d3252812939134b1c318818c2)] ?_
  decide +kernel

theorem step5242 : Forces 14 118 8 [3,1,0,0,0,0,0,6,7,0,5,0,2] [] Required := by
  refine priced 10003 [(556,p 0x366b166cd5246a905d34d134618828c2),(69,p 0x366b166cd5245a904d344d2c518820c2),(139,p 0x366b166cb5245a904d33cd24418820c2),(139,p 0x1b358b2e52924d134b24418820c2),(555,p 0x366b163cd2c91c318818c2),(139,p 0x1ac6063182108)] ?_
  decide +kernel

theorem step5243 : Forces 14 118 8 [3,1,0,0,0,0,0,6,0,7,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0x366b16358a365a5055344f34518828c2),(62,p 0x366b16358a2e52504d144f2c518828c2),(27,p 0x366b16358a2e52504d13cd2c518828c2),(418,p 0x366b16358a2e52504d13cd24418820c2),(27,p 0x366b16358a2e4a504cf3cd24418820c2),(10,p 0x366b16318a264a5044f34d1c318818c2),(99,p 0x1b358b264a5044f34b1c318818c2),(275,p 0x1b358b264a5044f3491c318818c2),(10,p 0x1b358b264a5044d3491c318818c2),(79,p 0xd9ac59325282269a48e18c4),(10,p 0x366b1625292269648e18c4),(179,p 0x366b1625291e6962108)] ?_
  decide +kernel

theorem step12097 : Forces 14 118 9 [3,1,0,0,0,0,0,6,0,0,5,7,2] [8] Required := by
  refine priced 58 [(4,p 0xdb65a5055344f34518828c2),(2,p 0xdaa52504d13cd24418820c2),(2,p 0xaa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step12098 : Forces 14 118 9 [3,1,8,0,0,0,0,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 11 13 9 ?_
  decide +kernel

theorem step12099 : Forces 14 118 9 [3,1,0,8,0,0,0,6,0,0,5,7,2] [] Required := by
  refine priced 10001 [(667,p 0x6db2d28269a239482c518828c2),(666,p 0x6d525282689a314824418820c2),(667,p 0x94a479a294a)] ?_
  decide +kernel

theorem step12100 : Forces 14 118 9 [3,1,0,0,8,0,0,6,0,0,5,7,2] [] Required := by
  refine priced 9999 [(238,p 0x6db35282e992629134618830c2),(238,p 0x6db31282a990628f2c518828c2),(357,p 0x6d7292826890628d2c518820c2),(596,p 0x5d325282278c628b1c318818c2),(119,p 0x55325282268c628b1c318818c2)] ?_
  decide +kernel

theorem step12101 : Forces 14 118 9 [3,1,0,0,0,8,0,6,0,0,5,7,2] [] Required := by
  refine priced 9999 [(238,p 0x6db35282a49cc4d134618830c2),(714,p 0x6d729282641cc3cd24418820c2),(953,p 0x5d325282239cc34b1c318818c2),(476,p 0x94a42108)] ?_
  decide +kernel

theorem step12102 : Forces 14 118 9 [3,1,0,0,0,0,8,6,0,0,5,7,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step12103 : Forces 14 118 9 [3,1,0,0,0,0,0,6,8,0,5,7,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step12104 : Forces 14 118 9 [3,1,0,0,0,0,0,6,0,8,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x365a5055344f34518828c2),(2,p 0x2a52504d13cd24418820c2),(2,p 0x264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step5244 : Forces 14 118 8 [3,1,0,0,0,0,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step12097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12098⟩, step12099⟩, step12100⟩, step12101⟩, step12102⟩, True.intro⟩, step12103⟩, step12104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2210 : Forces 14 118 7 [3,1,0,0,0,0,0,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step5236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5237⟩, step5238⟩, step5239⟩, step5240⟩, step5241⟩, True.intro⟩, step5242⟩, step5243⟩, True.intro⟩, step5244⟩, True.intro⟩
  decide +kernel

theorem step5245 : Forces 14 118 8 [3,1,0,0,0,0,0,0,6,0,5,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cd9aa49755344f34518828c2),(2,p 0x6cd62cd94a4954d13cd24418820c2),(2,p 0x1b358b14a51344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step5246 : Forces 14 118 8 [3,1,7,0,0,0,0,0,6,0,5,0,2] [] Required := by
  refine priced 10002 [(80,p 0x366b166cd524baa9a278c41862083102),(505,p 0x366b166cd524baa9a278c41852082902),(80,p 0x366b166cd524ba699e68c41852082902),(159,p 0x366b166cd524aa689e58841842082102),(240,p 0x366b165ca5249a279a58841842082102),(612,p 0xd9ac58a5289a279a2108)] ?_
  decide +kernel

theorem step5247 : Forces 14 118 8 [3,1,0,7,0,0,0,0,6,0,5,0,2] [] Required := by
  refine priced 10000 [(909,p 0x366b166cd524ba69a239482c518828c2),(76,p 0x366b165ca5249a689a294824418820c2),(227,p 0x366b165ca5249a279a294824418820c2),(758,p 0xd63089e318c)] ?_
  decide +kernel

theorem step5248 : Forces 14 118 8 [3,1,0,0,7,0,0,0,6,0,5,0,2] [] Required := by
  refine priced 5002 [(435,p 0x366b166cd524baa990628f34518828c2),(217,p 0xd9ac58a5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step5249 : Forces 14 118 8 [3,1,0,0,0,7,0,0,6,0,5,0,2] [] Required := by
  refine priced 10000 [(769,p 0x366b166cd524ba649cc44f2c518828c2),(154,p 0x366b166cb524aa649cc3cd24418820c2),(154,p 0x366b166cb5249a649cc3cd24418820c2),(154,p 0xd9ac58a5289a239cc3491c318818c2),(154,p 0xd9ac58a52899e39cc3491c318818c2),(153,p 0xd9ac5931ce71648e18c4)] ?_
  decide +kernel

theorem step5250 : Forces 14 118 8 [3,1,0,0,0,0,7,0,6,0,5,0,2] [] Required := by
  refine priced 10002 [(476,p 0x366b166cd524b94839344f2c518828c2),(318,p 0x366b166cd524a92839344f2c518828c2),(158,p 0x366b166cb52499283933cd24418820c2),(159,p 0x366b165cb52499283913cb24418820c2),(318,p 0xd9ac58a528990838f3491c318818c2)] ?_
  decide +kernel

theorem step5251 : Forces 14 118 8 [3,1,0,0,0,0,0,7,6,0,5,0,2] [] Required := by
  refine priced 10003 [(556,p 0x366b166cd5246a905d34d134618828c2),(69,p 0x366b166cd5245a904d344d2c518820c2),(139,p 0x366b166cb5245a904d33cd24418820c2),(139,p 0x1b358b2e52924d134b24418820c2),(555,p 0x366b163cd2c91c318818c2),(139,p 0x1ac6063182108)] ?_
  decide +kernel

theorem step5252 : Forces 14 118 8 [3,1,0,0,0,0,0,0,6,7,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x366b16358a1ac49755344f34518828c2),(2,p 0x1b358b1ac5154d13cd24418820c2),(2,p 0xd9ac59344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step12105 : Forces 14 118 9 [3,1,0,0,0,0,0,0,6,0,5,7,2] [8] Required := by
  refine priced 58 [(4,p 0xd9aa49755344f34518828c2),(2,p 0xd94a4954d13cd24418820c2),(2,p 0x14a51344f3491c318818c2)] ?_
  decide +kernel

theorem step12106 : Forces 14 118 9 [3,1,8,0,0,0,0,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 11 13 9 ?_
  decide +kernel

theorem step12107 : Forces 14 118 9 [3,1,0,8,0,0,0,0,6,0,5,7,2] [] Required := by
  refine priced 10002 [(500,p 0x6cd524ba699e39482c518828c2),(500,p 0x6cd524aa699e31482c518828c2),(167,p 0x5ca5249a679a294824418820c2),(1000,p 0x2279a294a),(833,p 0x89e318c),(167,p 0x318c)] ?_
  decide +kernel

theorem step12108 : Forces 14 118 9 [3,1,0,0,8,0,0,0,6,0,5,7,2] [] Required := by
  refine priced 33 [(1,p 0x6cd524ba6992628f2c518828c2),(1,p 0x6cd524ba6990628f2c518828c2),(1,p 0x6cd524aa6990628d2c518828c2),(1,p 0x5ca5249a278c628b1c318818c2),(1,p 0xa5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step12109 : Forces 14 118 9 [3,1,0,0,0,8,0,0,6,0,5,7,2] [] Required := by
  refine priced 10001 [(333,p 0x6cd524ba649cc44f2c518820c2),(667,p 0x6cd524aa649cc3cd2c518820c2),(667,p 0xa52899e39cc3491c318818c2),(1000,p 0x111ce7162108)] ?_
  decide +kernel

theorem step12110 : Forces 14 118 9 [3,1,0,0,0,0,8,0,6,0,5,7,2] [] Required := by
  refine priced 9999 [(357,p 0x6cd524b94839344f2c518828c2),(357,p 0x6cd524b92839344f2c518828c2),(357,p 0x6cb52499283913cd24418820c2),(358,p 0xa528990838f3491c318818c2),(178,p 0x842069648e18c4),(179,p 0x84206962108)] ?_
  decide +kernel

theorem step12111 : Forces 14 118 9 [3,1,0,0,0,0,0,8,6,0,5,7,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step12112 : Forces 14 118 9 [3,1,0,0,0,0,0,0,6,8,5,7,2] [] Required := by
  refine collision 8 10 10 13 14 ?_
  decide +kernel

theorem step5253 : Forces 14 118 8 [3,1,0,0,0,0,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step12105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12106⟩, step12107⟩, step12108⟩, step12109⟩, step12110⟩, step12111⟩, True.intro⟩, step12112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2211 : Forces 14 118 7 [3,1,0,0,0,0,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step5245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5246⟩, step5247⟩, step5248⟩, step5249⟩, step5250⟩, step5251⟩, True.intro⟩, step5252⟩, True.intro⟩, step5253⟩, True.intro⟩
  decide +kernel

theorem step2212 : Forces 14 118 7 [3,1,0,0,0,0,0,0,0,6,5,0,2] [] Required := by
  refine priced 10002 [(536,p 0x6cd62c6b146d755344f34518828c2),(238,p 0x6cd62c6b145d74d144d2c418820c2),(238,p 0x6cd62c6b145d54513cb24418820c2),(59,p 0x6cd62c6b145534513cb24318818c2),(60,p 0x6cd62c6b1455345134b24318818c2),(179,p 0x6cd62c6b1455345134b1c318818c2),(178,p 0x6cd62c6b1455144f34b1c318818c2)] ?_
  decide +kernel

theorem step2213 : Forces 14 118 7 [3,1,0,0,0,0,0,0,0,0,5,6,2] [] Required := by
  refine priced 10000 [(83,p 0x1b6db55344f34618828c2),(84,p 0x1b6d955344f34518828c2),(83,p 0x1b6d755344f2c518828c2),(250,p 0x1b6d74d33cd2c518828c2),(500,p 0x1b5d34d13cd24418820c2),(750,p 0x174d344f34b1c318818c2),(500,p 0x2689e6962108)] ?_
  decide +kernel

theorem step1201 : Forces 14 118 6 [3,1,0,0,0,0,0,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step2204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2205⟩, step2206⟩, step2207⟩, step2208⟩, step2209⟩, step2210⟩, step2211⟩, step2212⟩, True.intro⟩, step2213⟩, True.intro⟩
  decide +kernel

theorem step2214 : Forces 14 118 7 [3,1,0,0,0,0,0,0,0,0,0,5,2] [6] Required := by
  refine priced 58 [(4,p 0x6db6d755344f34518828c2),(2,p 0x6db5554d13cd24418820c2),(2,p 0x6d54d344f3491c318818c2)] ?_
  decide +kernel

theorem step2215 : Forces 14 118 7 [3,1,6,0,0,0,0,0,0,0,0,5,2] [] Required := by
  refine collision 1 3 11 13 7 ?_
  decide +kernel

end Pure14L118
