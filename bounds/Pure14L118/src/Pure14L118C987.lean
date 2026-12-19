import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22326 : Forces 14 118 10 [3,1,0,0,0,7,0,0,0,5,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22327 : Forces 14 118 10 [3,1,9,0,0,7,0,0,0,5,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b65528e62278c41862083102),(833,p 0xd9ab51555120e61e58841842082102),(417,p 0x16b59544f1ce61a2108),(416,p 0x1344739c294a)] ?_
  decide +kernel

theorem step22328 : Forces 14 118 10 [3,1,0,9,0,7,0,0,0,5,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394834518828c2),(1,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step41841 : Forces 14 118 11 [3,1,0,0,9,7,0,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step41842 : Forces 14 118 11 [3,1,10,0,9,7,0,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x6cd5a8daea92730839478c41862083102),(454,p 0x6cd5a8baa990730839468a41852082902),(2273,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step41843 : Forces 14 118 11 [3,1,0,10,9,7,0,0,0,5,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0x6cd5a8daea92730839439c834518828c2),(541,p 0x6cd5a8daaa90730839439c834518828c2),(270,p 0x6cd5a8daa990730839439c82c418820c2),(270,p 0x2239ce)] ?_
  decide +kernel

theorem step80048 : Forces 14 118 12 [3,1,0,0,9,7,10,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step80049 : Forces 14 118 12 [3,1,11,0,9,7,10,0,0,5,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x366ad46d7290714830841478c41862083102),(715,p 0xd96b51544841c2108),(714,p 0x4210)] ?_
  decide +kernel

theorem step80050 : Forces 14 118 12 [3,1,0,11,9,7,10,0,0,5,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a36a948388418420a34518828c2),(1,p 0x1b356a32a948388418420a2c418820c2)] ?_
  decide +kernel

theorem step128089 : Forces 14 118 13 [3,1,0,0,9,7,10,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128090 : Forces 14 118 13 [3,1,12,0,9,7,10,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step128091 : Forces 14 118 13 [3,1,0,12,9,7,10,11,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step128092 : Forces 14 118 13 [3,1,0,0,9,7,10,11,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step128093 : Forces 14 118 13 [3,1,0,0,9,7,10,11,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step80051 : Forces 14 118 12 [3,1,0,0,9,7,10,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step128089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128090⟩, step128091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128092⟩, True.intro⟩, step128093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80052 : Forces 14 118 12 [3,1,0,0,9,7,10,0,11,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step80053 : Forces 14 118 12 [3,1,0,0,9,7,10,0,0,5,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step41844 : Forces 14 118 11 [3,1,0,0,9,7,10,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80049⟩, step80050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80051⟩, step80052⟩, True.intro⟩, step80053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80054 : Forces 14 118 12 [3,1,0,0,9,7,0,10,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step158310 : Forces 14 118 14 [3,1,11,0,9,7,0,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158311 : Forces 14 118 14 [3,1,11,13,9,7,0,10,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step172511 : Forces 14 118 15 [3,1,11,0,9,7,13,10,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172512 : Forces 14 118 15 [3,1,11,14,9,7,13,10,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step172513 : Forces 14 118 15 [3,1,11,0,9,7,13,10,14,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step172514 : Forces 14 118 15 [3,1,11,0,9,7,13,10,0,5,14,6,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step158312 : Forces 14 118 14 [3,1,11,0,9,7,13,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step172511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172513⟩, True.intro⟩, step172514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158313 : Forces 14 118 14 [3,1,11,0,9,7,0,10,13,5,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1b356a1ab48d5a0a94730939478c41862083102),(555,p 0x6cd5a8990730739458841842082102)] ?_
  decide +kernel

theorem step158314 : Forces 14 118 14 [3,1,11,0,9,7,0,10,0,5,13,6,2] [] Required := by
  refine priced 5000 [(769,p 0x54a4a0890730739468841842082102),(385,p 0x2a4a504473982108),(769,p 0x4a52)] ?_
  decide +kernel

theorem step128094 : Forces 14 118 13 [3,1,11,0,9,7,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step158310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158311⟩, True.intro⟩, True.intro⟩, step158312⟩, True.intro⟩, step158313⟩, True.intro⟩, step158314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80055 : Forces 14 118 12 [3,1,11,0,9,7,0,10,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step128094
  decide +kernel

theorem step80056 : Forces 14 118 12 [3,1,0,11,9,7,0,10,0,5,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(222,p 0x1b356a2e52504c839841ca2c518828c2)] ?_
  decide +kernel

theorem step128095 : Forces 14 118 13 [3,1,0,0,9,7,11,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128096 : Forces 14 118 13 [3,1,12,0,9,7,11,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step128097 : Forces 14 118 13 [3,1,0,12,9,7,11,10,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step128098 : Forces 14 118 13 [3,1,0,0,9,7,11,10,12,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step128099 : Forces 14 118 13 [3,1,0,0,9,7,11,10,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step80057 : Forces 14 118 12 [3,1,0,0,9,7,11,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step128095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128096⟩, step128097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128098⟩, True.intro⟩, step128099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80058 : Forces 14 118 12 [3,1,0,0,9,7,0,10,11,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step80059 : Forces 14 118 12 [3,1,0,0,9,7,0,10,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step41845 : Forces 14 118 11 [3,1,0,0,9,7,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80055⟩, step80056⟩, True.intro⟩, True.intro⟩, step80057⟩, True.intro⟩, step80058⟩, True.intro⟩, step80059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41846 : Forces 14 118 11 [3,1,0,0,9,7,0,0,10,5,0,6,2] [] Required := by
  refine priced 10001 [(661,p 0x6cd5a86ad265528e612728f34618830c2),(83,p 0x6cd5a86ad25d524e610728f34518828c2),(82,p 0x6cd5a85ad24d11ce60e728b1c318818c2),(331,p 0x1b2d6a2278e73091c318818c2)] ?_
  decide +kernel

theorem step41847 : Forces 14 118 11 [3,1,0,0,9,7,0,0,0,5,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step22329 : Forces 14 118 10 [3,1,0,0,9,7,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step41841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41842⟩, step41843⟩, True.intro⟩, True.intro⟩, step41844⟩, step41845⟩, step41846⟩, True.intro⟩, step41847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41848 : Forces 14 118 11 [3,1,0,0,0,7,9,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step41849 : Forces 14 118 11 [3,1,10,0,0,7,9,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8aaa420e21061e58841842082102),(1428,p 0x16b59521081a2108),(1429,p 0x132108162108)] ?_
  decide +kernel

theorem step41850 : Forces 14 118 11 [3,1,0,10,0,7,9,0,0,5,0,6,2] [] Required := by
  refine priced 10000 [(444,p 0x6cd5a8daa520e290622394834518828c2),(223,p 0x6cd5a8daa520e25062239482c418820c2),(222,p 0x6cd5a8aaa4a0e21061e314824418820c2),(444,p 0x6cd5a8aaa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step80060 : Forces 14 118 12 [3,1,0,0,10,7,9,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step80061 : Forces 14 118 12 [3,1,11,0,10,7,9,0,0,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step80062 : Forces 14 118 12 [3,1,0,11,10,7,9,0,0,5,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a36a948388418420a34518828c2),(1,p 0x1b356a32a948388418420a2c418820c2)] ?_
  decide +kernel

theorem step128100 : Forces 14 118 13 [3,1,0,0,10,7,9,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128101 : Forces 14 118 13 [3,1,12,0,10,7,9,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step128102 : Forces 14 118 13 [3,1,0,12,10,7,9,11,0,5,0,6,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step128103 : Forces 14 118 13 [3,1,0,0,10,7,9,11,12,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step128104 : Forces 14 118 13 [3,1,0,0,10,7,9,11,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step80063 : Forces 14 118 12 [3,1,0,0,10,7,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step128100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128101⟩, step128102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128103⟩, True.intro⟩, step128104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80064 : Forces 14 118 12 [3,1,0,0,10,7,9,0,11,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step80065 : Forces 14 118 12 [3,1,0,0,10,7,9,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step41851 : Forces 14 118 11 [3,1,0,0,10,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80061⟩, step80062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80063⟩, step80064⟩, True.intro⟩, step80065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80066 : Forces 14 118 12 [3,1,0,0,0,7,9,10,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step80067 : Forces 14 118 12 [3,1,11,0,0,7,9,10,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a2a525025271e68841842082102),(1428,p 0x5ad629291a2108)] ?_
  decide +kernel

theorem step80068 : Forces 14 118 12 [3,1,0,11,0,7,9,10,0,5,0,6,2] [] Required := by
  refine priced 10003 [(182,p 0x366ad46ca4a0524e292622394834518828c2),(363,p 0x366ad464a4a0524e25262239482c418820c2),(182,p 0x1b356a2a525029272239482c418820c2),(728,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step128105 : Forces 14 118 13 [3,1,0,0,11,7,9,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128106 : Forces 14 118 13 [3,1,12,0,11,7,9,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step128107 : Forces 14 118 13 [3,1,0,12,11,7,9,10,0,5,0,6,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step128108 : Forces 14 118 13 [3,1,0,0,11,7,9,10,12,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step128109 : Forces 14 118 13 [3,1,0,0,11,7,9,10,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step80069 : Forces 14 118 12 [3,1,0,0,11,7,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step128105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128106⟩, step128107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128108⟩, True.intro⟩, step128109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80070 : Forces 14 118 12 [3,1,0,0,0,7,9,10,11,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step80071 : Forces 14 118 12 [3,1,0,0,0,7,9,10,0,5,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step41852 : Forces 14 118 11 [3,1,0,0,0,7,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80067⟩, step80068⟩, step80069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80070⟩, True.intro⟩, step80071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41853 : Forces 14 118 11 [3,1,0,0,0,7,9,0,10,5,0,6,2] [] Required := by
  refine priced 10001 [(189,p 0x6cd5a86ad254a41c520c44f34618828c2),(566,p 0x6cd5a86ad254a41c4a0c44f2c518820c2),(377,p 0x6cd5a85ad254941c4a0c3cd24418820c2),(189,p 0xc5ac42103491c318818c2),(188,p 0xb5ac42103491c318818c2)] ?_
  decide +kernel

theorem step41854 : Forces 14 118 11 [3,1,0,0,0,7,9,0,0,5,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step22330 : Forces 14 118 10 [3,1,0,0,0,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step41848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41849⟩, step41850⟩, step41851⟩, True.intro⟩, True.intro⟩, step41852⟩, step41853⟩, True.intro⟩, step41854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41855 : Forces 14 118 11 [3,1,0,0,0,7,0,9,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step41856 : Forces 14 118 11 [3,1,10,0,0,7,0,9,0,5,0,6,2] [] Required := by
  refine priced 10003 [(299,p 0x6cd5a8d9a941528e62278c41862083102),(149,p 0x6cd5a8b94941320e61e68841842082102),(746,p 0x6cd5a8a94941320e61e68841842082102),(149,p 0x6cd5a8a94941120e61e58841842082102),(597,p 0x12948739c294a),(448,p 0x294a)] ?_
  decide +kernel

theorem step41857 : Forces 14 118 11 [3,1,0,10,0,7,0,9,0,5,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618828c2),(416,p 0x6cd5a8a94941320e61e31482c418820c2),(417,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step80072 : Forces 14 118 12 [3,1,0,0,10,7,0,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step80073 : Forces 14 118 12 [3,1,11,0,10,7,0,9,0,5,0,6,2] [] Required := by
  refine priced 9995 [(339,p 0x366ad46cd4a0a94730939478c41862083102),(169,p 0x366ad46cc4a0a94730839478c41862083102),(678,p 0x366ad454a4a0890730739458841842082102),(678,p 0x39ce)] ?_
  decide +kernel

theorem step80074 : Forces 14 118 12 [3,1,0,11,10,7,0,9,0,5,0,6,2] [] Required := by
  refine priced 51 [(3,p 0x366ad46cc4a0a94730839441c834618830c2),(1,p 0x1b356a2a525044839839ca2c418820c2),(2,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step128110 : Forces 14 118 13 [3,1,0,0,10,7,11,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172515 : Forces 14 118 15 [3,1,12,0,10,7,11,9,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172516 : Forces 14 118 15 [3,1,12,14,10,7,11,9,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step172517 : Forces 14 118 15 [3,1,12,0,10,7,11,9,14,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step172518 : Forces 14 118 15 [3,1,12,0,10,7,11,9,0,5,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step158315 : Forces 14 118 14 [3,1,12,0,10,7,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step172515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172517⟩, True.intro⟩, step172518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128111 : Forces 14 118 13 [3,1,12,0,10,7,11,9,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step158315
  decide +kernel

theorem step128112 : Forces 14 118 13 [3,1,0,12,10,7,11,9,0,5,0,6,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step128113 : Forces 14 118 13 [3,1,0,0,10,7,11,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step128114 : Forces 14 118 13 [3,1,0,0,10,7,11,9,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step80075 : Forces 14 118 12 [3,1,0,0,10,7,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step128110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128111⟩, step128112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128113⟩, True.intro⟩, step128114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80076 : Forces 14 118 12 [3,1,0,0,10,7,0,9,11,5,0,6,2] [] Required := by
  refine priced 10006 [(234,p 0x366ad435691ab41528e614728f34518828c2),(79,p 0x366ad435691ab41524e610728f34518828c2),(546,p 0x366ad4356916b41524e610728f34518828c2),(79,p 0x366ad4356916b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step80077 : Forces 14 118 12 [3,1,0,0,10,7,0,9,0,5,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step41858 : Forces 14 118 11 [3,1,0,0,10,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80073⟩, step80074⟩, True.intro⟩, True.intro⟩, step80075⟩, True.intro⟩, step80076⟩, True.intro⟩, step80077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80078 : Forces 14 118 12 [3,1,0,0,0,7,10,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step80079 : Forces 14 118 12 [3,1,11,0,0,7,10,9,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a2a525025271e68841842082102),(1428,p 0x5ad629291a2108)] ?_
  decide +kernel

theorem step80080 : Forces 14 118 12 [3,1,0,11,0,7,10,9,0,5,0,6,2] [] Required := by
  refine priced 10003 [(182,p 0x366ad46ca4a0524e292622394834518828c2),(363,p 0x366ad464a4a0524e25262239482c418820c2),(182,p 0x1b356a2a525029272239482c418820c2),(728,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step128115 : Forces 14 118 13 [3,1,0,0,11,7,10,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172519 : Forces 14 118 15 [3,1,12,0,11,7,10,9,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172520 : Forces 14 118 15 [3,1,12,14,11,7,10,9,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step172521 : Forces 14 118 15 [3,1,12,0,11,7,10,9,14,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step172522 : Forces 14 118 15 [3,1,12,0,11,7,10,9,0,5,14,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step158316 : Forces 14 118 14 [3,1,12,0,11,7,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step172519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172521⟩, True.intro⟩, step172522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128116 : Forces 14 118 13 [3,1,12,0,11,7,10,9,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step158316
  decide +kernel

theorem step128117 : Forces 14 118 13 [3,1,0,12,11,7,10,9,0,5,0,6,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step128118 : Forces 14 118 13 [3,1,0,0,11,7,10,9,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step128119 : Forces 14 118 13 [3,1,0,0,11,7,10,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step80081 : Forces 14 118 12 [3,1,0,0,11,7,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step128115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128116⟩, step128117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128118⟩, True.intro⟩, step128119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80082 : Forces 14 118 12 [3,1,0,0,0,7,10,9,11,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step80083 : Forces 14 118 12 [3,1,0,0,0,7,10,9,0,5,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step41859 : Forces 14 118 11 [3,1,0,0,0,7,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80079⟩, step80080⟩, step80081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80082⟩, True.intro⟩, step80083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41860 : Forces 14 118 11 [3,1,0,0,0,7,0,9,10,5,0,6,2] [] Required := by
  refine priced 10002 [(309,p 0x6cd5a86ad235682e51cc4cf34618830c2),(103,p 0x6cd5a86ad235682a51cc4cf34618828c2),(103,p 0x6cd5a86ad235682a51cc44d34618828c2),(104,p 0x6cd5a86ad22d682a51cc44d34618828c2),(412,p 0x1b356a2641cc3cd24418820c2),(206,p 0x1ce70e18c4)] ?_
  decide +kernel

theorem step41861 : Forces 14 118 11 [3,1,0,0,0,7,0,9,0,5,10,6,2] [] Required := by
  refine priced 10000 [(909,p 0x1729282641cc3cd24418820c2),(455,p 0x1729282641cc3cd24418818c2),(454,p 0x1529282241cc34d24418818c2)] ?_
  decide +kernel

theorem step22331 : Forces 14 118 10 [3,1,0,0,0,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step41855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41856⟩, step41857⟩, step41858⟩, True.intro⟩, step41859⟩, True.intro⟩, step41860⟩, True.intro⟩, step41861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22332 : Forces 14 118 10 [3,1,0,0,0,7,0,0,9,5,0,6,2] [] Required := by
  refine priced 10002 [(662,p 0xd9ab50d5a4baa51cc44f34618828c2),(73,p 0xd9ab50d5a4aa649cc3cd24418820c2),(147,p 0xd9ab50d5a4aa641cc3cd24418820c2),(74,p 0xd9ab50b5a4aa641cc3cd24418820c2),(294,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22333 : Forces 14 118 10 [3,1,0,0,0,7,0,0,0,5,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f34518828c2),(2,p 0x2aaa641cc3cd24418820c2),(2,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12086 : Forces 14 118 9 [3,1,0,0,0,7,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step22326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22327⟩, step22328⟩, step22329⟩, True.intro⟩, step22330⟩, step22331⟩, step22332⟩, True.intro⟩, step22333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5222 : Forces 14 118 8 [3,1,0,0,0,7,0,0,0,5,0,6,2] [] Required := by
  refine advance 11 13 ?_ step12086
  decide +kernel

theorem step22334 : Forces 14 118 10 [3,1,0,0,0,0,7,0,0,5,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step22335 : Forces 14 118 10 [3,1,9,0,0,0,7,0,0,5,0,6,2] [] Required := by
  refine priced 10001 [(513,p 0xd9ab51b54a41c8a268a41852082902),(256,p 0xd9ab51754a41c89e58a41852082102),(513,p 0xd9ab5154c941c89e58841842082102),(513,p 0x5ad64c84207962108),(513,p 0x4c84207962108),(513,p 0x1321081a294a),(256,p 0x294a)] ?_
  decide +kernel

theorem step22336 : Forces 14 118 10 [3,1,0,9,0,0,7,0,0,5,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c9a2394834518828c2),(1,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step41862 : Forces 14 118 11 [3,1,0,0,9,0,7,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step41863 : Forces 14 118 11 [3,1,10,0,9,0,7,0,0,5,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8daa520e44831478a41852082902),(527,p 0x6cd5a8baa520e44831468a41852082902),(1579,p 0x5ad64c8420318c),(526,p 0x318c)] ?_
  decide +kernel

theorem step41864 : Forces 14 118 11 [3,1,0,10,9,0,7,0,0,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2)] ?_
  decide +kernel

theorem step80084 : Forces 14 118 12 [3,1,0,0,9,10,7,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step80085 : Forces 14 118 12 [3,1,11,0,9,10,7,0,0,5,0,6,2] [] Required := by
  refine priced 10001 [(909,p 0x366ad46d5290712830841478a41852082902),(130,p 0x1b356a2a990838841858841842082102),(260,p 0xd96b51544841c2108),(779,p 0x4210)] ?_
  decide +kernel

theorem step80086 : Forces 14 118 12 [3,1,0,11,9,10,7,0,0,5,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a36a948388418420a34518828c2),(1,p 0x1b356a32a948388418420a2c418820c2)] ?_
  decide +kernel

theorem step128120 : Forces 14 118 13 [3,1,0,0,9,10,7,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172523 : Forces 14 118 15 [3,1,12,0,9,10,7,11,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172524 : Forces 14 118 15 [3,1,12,14,9,10,7,11,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step172525 : Forces 14 118 15 [3,1,12,0,9,10,7,11,14,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step172526 : Forces 14 118 15 [3,1,12,0,9,10,7,11,0,5,14,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step158317 : Forces 14 118 14 [3,1,12,0,9,10,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step172523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172525⟩, True.intro⟩, step172526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128121 : Forces 14 118 13 [3,1,12,0,9,10,7,11,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step158317
  decide +kernel

theorem step128122 : Forces 14 118 13 [3,1,0,12,9,10,7,11,0,5,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x1b356a2e52502c418820c2)] ?_
  decide +kernel

theorem step128123 : Forces 14 118 13 [3,1,0,0,9,10,7,11,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step128124 : Forces 14 118 13 [3,1,0,0,9,10,7,11,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step80087 : Forces 14 118 12 [3,1,0,0,9,10,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step128120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128121⟩, step128122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128123⟩, True.intro⟩, step128124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80088 : Forces 14 118 12 [3,1,0,0,9,10,7,0,11,5,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad435692e520e250610828f34518828c2),(527,p 0x366ad435692a520e250610828d2c518820c2)] ?_
  decide +kernel

theorem step80089 : Forces 14 118 12 [3,1,0,0,9,10,7,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step41865 : Forces 14 118 11 [3,1,0,0,9,10,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80085⟩, step80086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80087⟩, step80088⟩, True.intro⟩, step80089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41866 : Forces 14 118 11 [3,1,0,0,9,0,7,10,0,5,0,6,2] [] Required := by
  refine priced 10003 [(714,p 0x6cd5a8b94940a49c890628d2c518820c2),(715,p 0x6cd5a8b94940a49c890628d24418820c2)] ?_
  decide +kernel

theorem step41867 : Forces 14 118 11 [3,1,0,0,9,0,7,0,10,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c990628d2c518828c2)] ?_
  decide +kernel

theorem step41868 : Forces 14 118 11 [3,1,0,0,9,0,7,0,0,5,10,6,2] [] Required := by
  refine priced 10000 [(588,p 0x1b5ca41c890628f2c518828c2),(196,p 0x1754941c890628d2c518828c2),(981,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22337 : Forces 14 118 10 [3,1,0,0,9,0,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step41862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41863⟩, step41864⟩, True.intro⟩, step41865⟩, True.intro⟩, step41866⟩, step41867⟩, True.intro⟩, step41868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41869 : Forces 14 118 11 [3,1,0,0,0,9,7,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step41870 : Forces 14 118 11 [3,1,10,0,0,9,7,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8aaa420e21061e58841842082102),(1428,p 0x16b59521081a2108),(1429,p 0x132108162108)] ?_
  decide +kernel

theorem step41871 : Forces 14 118 11 [3,1,0,10,0,9,7,0,0,5,0,6,2] [] Required := by
  refine priced 10000 [(444,p 0x6cd5a8daa520e290622394834518828c2),(223,p 0x6cd5a8daa520e25062239482c418820c2),(222,p 0x6cd5a8aaa4a0e21061e314824418820c2),(444,p 0x6cd5a8aaa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step80090 : Forces 14 118 12 [3,1,0,0,10,9,7,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step158318 : Forces 14 118 14 [3,1,11,0,10,9,7,0,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step158319 : Forces 14 118 14 [3,1,11,13,10,9,7,0,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step172527 : Forces 14 118 15 [3,1,11,0,10,9,7,13,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172528 : Forces 14 118 15 [3,1,11,14,10,9,7,13,0,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step172529 : Forces 14 118 15 [3,1,11,0,10,9,7,13,14,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step172530 : Forces 14 118 15 [3,1,11,0,10,9,7,13,0,5,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step158320 : Forces 14 118 14 [3,1,11,0,10,9,7,13,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step172527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172529⟩, True.intro⟩, step172530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158321 : Forces 14 118 14 [3,1,11,0,10,9,7,0,13,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step158322 : Forces 14 118 14 [3,1,11,0,10,9,7,0,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step128125 : Forces 14 118 13 [3,1,11,0,10,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step158318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158320⟩, step158321⟩, True.intro⟩, step158322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80091 : Forces 14 118 12 [3,1,11,0,10,9,7,0,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step128125
  decide +kernel

theorem step80092 : Forces 14 118 12 [3,1,0,11,10,9,7,0,0,5,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a36a948388418420a34518828c2),(1,p 0x1b356a32a948388418420a2c418820c2)] ?_
  decide +kernel

theorem step128126 : Forces 14 118 13 [3,1,0,0,10,9,7,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128127 : Forces 14 118 13 [3,1,12,0,10,9,7,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step128128 : Forces 14 118 13 [3,1,0,12,10,9,7,11,0,5,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step128129 : Forces 14 118 13 [3,1,0,0,10,9,7,11,12,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step128130 : Forces 14 118 13 [3,1,0,0,10,9,7,11,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step80093 : Forces 14 118 12 [3,1,0,0,10,9,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step128126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128127⟩, step128128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128129⟩, True.intro⟩, step128130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80094 : Forces 14 118 12 [3,1,0,0,10,9,7,0,11,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step80095 : Forces 14 118 12 [3,1,0,0,10,9,7,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step41872 : Forces 14 118 11 [3,1,0,0,10,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step80090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80091⟩, step80092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80093⟩, step80094⟩, True.intro⟩, step80095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41873 : Forces 14 118 11 [3,1,0,0,0,9,7,10,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44d24418820c2)] ?_
  decide +kernel

theorem step41874 : Forces 14 118 11 [3,1,0,0,0,9,7,0,10,5,0,6,2] [] Required := by
  refine priced 10001 [(189,p 0x6cd5a86ad254a41c520c44f34618828c2),(566,p 0x6cd5a86ad254a41c4a0c44f2c518820c2),(377,p 0x6cd5a85ad254941c4a0c3cd24418820c2),(189,p 0xc5ac42103491c318818c2),(188,p 0xb5ac42103491c318818c2)] ?_
  decide +kernel

theorem step41875 : Forces 14 118 11 [3,1,0,0,0,9,7,0,0,5,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step22338 : Forces 14 118 10 [3,1,0,0,0,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step41869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41870⟩, step41871⟩, step41872⟩, True.intro⟩, True.intro⟩, step41873⟩, step41874⟩, True.intro⟩, step41875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22339 : Forces 14 118 10 [3,1,0,0,0,0,7,9,0,5,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0xd9ab51b2d2814939344f2c518828c2),(209,p 0xd9ab517292814939144d2c518828c2),(208,p 0xd9ab517292814939144d24418820c2),(417,p 0xd9ab515292814939144d24418820c2),(208,p 0xd9ab51529281493913cd24418820c2),(208,p 0xd9ab51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step22340 : Forces 14 118 10 [3,1,0,0,0,0,7,0,9,5,0,6,2] [] Required := by
  refine priced 10002 [(175,p 0xd9ab50d5a4b94839544f2c518828c2),(702,p 0xd9ab50d5a4a94839344f2c518828c2),(176,p 0xd9ab50b5a4a9283913cb24418820c2),(175,p 0xd5ac990838f3491c318818c2),(176,p 0x2d6b10840f2c91c318818c2)] ?_
  decide +kernel

theorem step22341 : Forces 14 118 10 [3,1,0,0,0,0,7,0,0,5,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x36b94839344f34518828c2),(2,p 0x2aa9283913cd24418820c2),(2,p 0x26990838f3491c318818c2)] ?_
  decide +kernel

theorem step12087 : Forces 14 118 9 [3,1,0,0,0,0,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step22334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22335⟩, step22336⟩, step22337⟩, step22338⟩, True.intro⟩, step22339⟩, step22340⟩, True.intro⟩, step22341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5223 : Forces 14 118 8 [3,1,0,0,0,0,7,0,0,5,0,6,2] [] Required := by
  refine advance 11 13 ?_ step12087
  decide +kernel

end Pure14L118
