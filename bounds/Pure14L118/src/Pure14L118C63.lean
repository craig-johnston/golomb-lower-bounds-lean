import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12852 : Forces 14 118 10 [1,3,0,0,6,0,0,0,0,8,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step12853 : Forces 14 118 10 [1,3,9,0,6,0,0,0,0,8,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xd9ab51b55544831468a41852082902),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step12854 : Forces 14 118 10 [1,3,0,9,6,0,0,0,0,8,0,2,5] [] Required := by
  refine priced 9997 [(305,p 0xd9ab51b5d54c8314418834618828c2),(458,p 0xd9ab51b5d54c8314398834518828c2),(229,p 0xd9ab51755344731439882c518828c2),(153,p 0x356b2689e318c),(305,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step24141 : Forces 14 118 11 [1,3,0,0,6,9,0,0,0,8,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step24142 : Forces 14 118 11 [1,3,10,0,6,9,0,0,0,8,0,2,5] [] Required := by
  refine priced 9998 [(400,p 0x6cd5a8db2a94730939478c41862083102),(533,p 0x6cd5a8caa990730839468a41852082902),(667,p 0xc5ac9a239ce)] ?_
  decide +kernel

theorem step24143 : Forces 14 118 11 [1,3,0,10,6,9,0,0,0,8,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8daea92730839439c834518828c2),(1,p 0x366ad45554c839839ca24418820c2)] ?_
  decide +kernel

theorem step24144 : Forces 14 118 11 [1,3,0,0,6,9,10,0,0,8,0,2,5] [] Required := by
  refine priced 10000 [(132,p 0x6cd5a8db2520e290612828f34618830c2),(657,p 0x6cd5a8daa520e250610828f34518828c2),(527,p 0x1b316a2a990838b1c318818c2),(263,p 0x842018c6)] ?_
  decide +kernel

theorem step44978 : Forces 14 118 12 [1,3,0,0,6,9,0,10,0,8,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step44979 : Forces 14 118 12 [1,3,11,0,6,9,0,10,0,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step44980 : Forces 14 118 12 [1,3,0,11,6,9,0,10,0,8,0,2,5] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step83593 : Forces 14 118 13 [1,3,0,0,6,9,11,10,0,8,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step83594 : Forces 14 118 13 [1,3,12,0,6,9,11,10,0,8,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step83595 : Forces 14 118 13 [1,3,0,12,6,9,11,10,0,8,0,2,5] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(417,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step83596 : Forces 14 118 13 [1,3,0,0,6,9,11,10,12,8,0,2,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step83597 : Forces 14 118 13 [1,3,0,0,6,9,11,10,0,8,12,2,5] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step44981 : Forces 14 118 12 [1,3,0,0,6,9,11,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step83593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83594⟩, step83595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83596⟩, True.intro⟩, step83597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44982 : Forces 14 118 12 [1,3,0,0,6,9,0,10,11,8,0,2,5] [] Required := by
  refine priced 10000 [(345,p 0x366ad435691ab41728e614728f34618830c2),(172,p 0x366ad435691ab41524e612728f34518828c2),(173,p 0x366ad4356916b41524e610728f34518828c2),(172,p 0x366ad4356916b41524e610728d34518828c2)] ?_
  decide +kernel

theorem step44983 : Forces 14 118 12 [1,3,0,0,6,9,0,10,0,8,11,2,5] [] Required := by
  refine priced 7 [(1,p 0xc94941320e610728d2c418820c2)] ?_
  decide +kernel

theorem step24145 : Forces 14 118 11 [1,3,0,0,6,9,0,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step44978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44979⟩, step44980⟩, True.intro⟩, True.intro⟩, step44981⟩, True.intro⟩, step44982⟩, True.intro⟩, step44983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24146 : Forces 14 118 11 [1,3,0,0,6,9,0,0,10,8,0,2,5] [] Required := by
  refine priced 10001 [(893,p 0x6cd5a86ad25d524e610728f34518828c2),(178,p 0x366ad45511ce60e72891c318818c2),(358,p 0x44739c18c6)] ?_
  decide +kernel

theorem step24147 : Forces 14 118 11 [1,3,0,0,6,9,0,0,0,8,10,2,5] [] Required := by
  refine priced 10001 [(517,p 0x1b5d524e610728f34518828c2),(62,p 0x1755320e610728f2c518828c2),(27,p 0x1755320e60e728d2c518828c2),(418,p 0x1755320e60e728d24418820c2),(27,p 0x174d31ce60e728d24418820c2),(10,p 0x9a688e730d1c318818c2),(99,p 0x9a688e730b1c318818c2),(275,p 0x9a688e73091c318818c2),(10,p 0x2699073891c318818c2),(79,p 0x134c839c48e18c4),(10,p 0x1344839c48e18c4),(179,p 0x1344739c2108)] ?_
  decide +kernel

theorem step12855 : Forces 14 118 10 [1,3,0,0,6,9,0,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step24141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24142⟩, step24143⟩, True.intro⟩, True.intro⟩, step24144⟩, step24145⟩, step24146⟩, True.intro⟩, step24147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12856 : Forces 14 118 10 [1,3,0,0,6,0,9,0,0,8,0,2,5] [] Required := by
  refine priced 10000 [(317,p 0xd9ab51b54a41c990628f2c518828c2),(265,p 0xd9ab51954a41c990628f2c518828c2),(317,p 0xd9ab51954a41c990628d2c518828c2),(53,p 0xd9ab51754941c890628d2c518828c2),(424,p 0xd98b5154c841c78e628b1c318818c2),(158,p 0x10840631818c6)] ?_
  decide +kernel

theorem step24148 : Forces 14 118 11 [1,3,0,0,6,0,0,9,0,8,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step24149 : Forces 14 118 11 [1,3,10,0,6,0,0,9,0,8,0,2,5] [] Required := by
  refine priced 10004 [(323,p 0x6cd5a8d9894154c931478c41862083102),(645,p 0x6cd5a8c94941344831468a41852082902),(1290,p 0x5ad625291e318c)] ?_
  decide +kernel

theorem step24150 : Forces 14 118 11 [1,3,0,10,6,0,0,9,0,8,0,2,5] [] Required := by
  refine priced 49 [(1,p 0x6cd5a8d9a9417549314418834618830c2),(1,p 0x6cd5a8d9a94154c831441882c518828c2),(4,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step44984 : Forces 14 118 12 [1,3,0,0,6,10,0,9,0,8,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step83598 : Forces 14 118 13 [1,3,11,0,6,10,0,9,0,8,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83599 : Forces 14 118 13 [1,3,11,12,6,10,0,9,0,8,0,2,5] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step131221 : Forces 14 118 14 [1,3,11,0,6,10,12,9,0,8,0,2,5] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131222 : Forces 14 118 14 [1,3,11,13,6,10,12,9,0,8,0,2,5] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step131223 : Forces 14 118 14 [1,3,11,0,6,10,12,9,13,8,0,2,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step131224 : Forces 14 118 14 [1,3,11,0,6,10,12,9,0,8,13,2,5] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step83600 : Forces 14 118 13 [1,3,11,0,6,10,12,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step131221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131223⟩, True.intro⟩, step131224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83601 : Forces 14 118 13 [1,3,11,0,6,10,0,9,12,8,0,2,5] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83602 : Forces 14 118 13 [1,3,11,0,6,10,0,9,0,8,12,2,5] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step44985 : Forces 14 118 12 [1,3,11,0,6,10,0,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step83598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83599⟩, True.intro⟩, True.intro⟩, step83600⟩, True.intro⟩, step83601⟩, True.intro⟩, step83602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44986 : Forces 14 118 12 [1,3,0,11,6,10,0,9,0,8,0,2,5] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step83603 : Forces 14 118 13 [1,3,0,0,6,10,11,9,0,8,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step83604 : Forces 14 118 13 [1,3,12,0,6,10,11,9,0,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step83605 : Forces 14 118 13 [1,3,0,12,6,10,11,9,0,8,0,2,5] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(417,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step83606 : Forces 14 118 13 [1,3,0,0,6,10,11,9,12,8,0,2,5] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step83607 : Forces 14 118 13 [1,3,0,0,6,10,11,9,0,8,12,2,5] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step44987 : Forces 14 118 12 [1,3,0,0,6,10,11,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step83603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83604⟩, step83605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83606⟩, True.intro⟩, step83607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44988 : Forces 14 118 12 [1,3,0,0,6,10,0,9,11,8,0,2,5] [] Required := by
  refine priced 10000 [(345,p 0x366ad435691ab41728e614728f34618830c2),(172,p 0x366ad435691ab41524e612728f34518828c2),(173,p 0x366ad4356916b41524e610728f34518828c2),(172,p 0x366ad4356916b41524e610728d34518828c2)] ?_
  decide +kernel

theorem step44989 : Forces 14 118 12 [1,3,0,0,6,10,0,9,0,8,11,2,5] [] Required := by
  refine priced 7 [(1,p 0xc94941320e610728d2c418820c2)] ?_
  decide +kernel

theorem step24151 : Forces 14 118 11 [1,3,0,0,6,10,0,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step44984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44985⟩, step44986⟩, True.intro⟩, True.intro⟩, step44987⟩, True.intro⟩, step44988⟩, True.intro⟩, step44989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44990 : Forces 14 118 12 [1,3,0,0,6,0,10,9,0,8,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step44991 : Forces 14 118 12 [1,3,11,0,6,0,10,9,0,8,0,2,5] [] Required := by
  refine priced 10003 [(1053,p 0x366ad464a4a0524e44831468a41852082902),(526,p 0x356b2a4a503c63142108)] ?_
  decide +kernel

theorem step44992 : Forces 14 118 12 [1,3,0,11,6,0,10,9,0,8,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x366ad46cb4a0524e4c8314398834518828c2),(1,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step83608 : Forces 14 118 13 [1,3,0,0,6,11,10,9,0,8,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step83609 : Forces 14 118 13 [1,3,12,0,6,11,10,9,0,8,0,2,5] [] Required := by
  refine priced 10003 [(426,p 0xd9ab51b292814938949868a41852082902),(638,p 0x6cd5a8c94940a49c68a41852082902),(213,p 0x3662d45494a02908)] ?_
  decide +kernel

theorem step83610 : Forces 14 118 13 [1,3,0,12,6,11,10,9,0,8,0,2,5] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(417,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step83611 : Forces 14 118 13 [1,3,0,0,6,11,10,9,12,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step83612 : Forces 14 118 13 [1,3,0,0,6,11,10,9,0,8,12,2,5] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step44993 : Forces 14 118 12 [1,3,0,0,6,11,10,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step83608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83609⟩, step83610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83611⟩, True.intro⟩, step83612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44994 : Forces 14 118 12 [1,3,0,0,6,0,10,9,11,8,0,2,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step44995 : Forces 14 118 12 [1,3,0,0,6,0,10,9,0,8,11,2,5] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step24152 : Forces 14 118 11 [1,3,0,0,6,0,10,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step44990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44991⟩, step44992⟩, True.intro⟩, step44993⟩, True.intro⟩, True.intro⟩, step44994⟩, True.intro⟩, step44995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24153 : Forces 14 118 11 [1,3,0,0,6,0,0,9,10,8,0,2,5] [] Required := by
  refine priced 5002 [(435,p 0x6cd5a86ad22d682a990628f34518828c2),(217,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step24154 : Forces 14 118 11 [1,3,0,0,6,0,0,9,0,8,10,2,5] [] Required := by
  refine priced 10004 [(286,p 0x1b35282a990628f34518828c2),(857,p 0x17292826890628d2c418820c2),(286,p 0x1529282288c628b24318818c2)] ?_
  decide +kernel

theorem step12857 : Forces 14 118 10 [1,3,0,0,6,0,0,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step24148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24149⟩, step24150⟩, True.intro⟩, step24151⟩, step24152⟩, True.intro⟩, step24153⟩, True.intro⟩, step24154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12858 : Forces 14 118 10 [1,3,0,0,6,0,0,0,9,8,0,2,5] [] Required := by
  refine priced 119 [(2,p 0xd9ab50d5a4caaa92628f34518828c2),(6,p 0xd9ab50d5a4baa992628f34518828c2),(3,p 0xd9ab50d5a4aa6890628d2c518828c2),(2,p 0x6cc5a89a278e628b1c318818c2)] ?_
  decide +kernel

theorem step12859 : Forces 14 118 10 [1,3,0,0,6,0,0,0,0,8,9,2,5] [] Required := by
  refine priced 58 [(4,p 0x36baa990628f34518828c2),(2,p 0x2aaa688e628d24418820c2),(2,p 0x269a278c62891c318818c2)] ?_
  decide +kernel

theorem step6102 : Forces 14 118 9 [1,3,0,0,6,0,0,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step12852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12853⟩, step12854⟩, True.intro⟩, step12855⟩, step12856⟩, step12857⟩, step12858⟩, True.intro⟩, step12859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6103 : Forces 14 118 9 [1,3,0,0,6,0,0,0,0,0,8,2,5] [] Required := by
  refine priced 25 [(1,p 0xdb6caa992628f34518828c2),(1,p 0xdb6aa6890628f2c518828c2),(2,p 0xba69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step6104 : Forces 14 118 9 [1,3,0,0,0,6,0,0,0,0,0,2,5] [8] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc44f34518828c2),(2,p 0x36daaaa641cc3cd24418820c2),(2,p 0x36aa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6105 : Forces 14 118 9 [1,3,8,0,0,6,0,0,0,0,0,2,5] [] Required := by
  refine priced 9999 [(357,p 0x1b6db65528e62678c41862083102),(714,p 0x1b6d555320e61e68841842082102),(358,p 0x6d55533c73986922106),(357,p 0x1955344f1ce61a2108)] ?_
  decide +kernel

theorem step12860 : Forces 14 118 10 [1,3,0,8,0,6,0,0,0,0,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step12861 : Forces 14 118 10 [1,3,9,8,0,6,0,0,0,0,0,2,5] [] Required := by
  refine priced 58 [(4,p 0xdb6daea9273111ca40c51852882942),(2,p 0x1b6d555320e61e3148),(2,p 0x6d54d3447398314a)] ?_
  decide +kernel

theorem step12862 : Forces 14 118 10 [1,3,0,8,9,6,0,0,0,0,0,2,5] [] Required := by
  refine priced 12 [(1,p 0xdb6daea92730939441c834618830c2)] ?_
  decide +kernel

theorem step12863 : Forces 14 118 10 [1,3,0,8,0,6,9,0,0,0,0,2,5] [] Required := by
  refine priced 10003 [(175,p 0xdb6dae520e29062641483c618830c2),(176,p 0xdb6daa4a0e250622394834418820c2),(351,p 0xdb6baa4a0e25061e394824418820c2),(351,p 0xdb6aaa4a0e21061e314824418820c2),(351,p 0xdb6aa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step12864 : Forces 14 118 10 [1,3,0,8,0,6,0,9,0,0,0,2,5] [] Required := by
  refine priced 9996 [(333,p 0xdb6d98941524e626414834618830c2),(1000,p 0xdb6a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step24155 : Forces 14 118 11 [1,3,0,8,0,6,0,0,9,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step24156 : Forces 14 118 11 [1,3,10,8,0,6,0,0,9,0,0,2,5] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step24157 : Forces 14 118 11 [1,3,0,8,10,6,0,0,9,0,0,2,5] [] Required := by
  refine priced 10004 [(93,p 0x6db35492ea94730939449c83c618830c2),(187,p 0x6db35492ea92730939441c834618830c2),(468,p 0x6db35492ea92730839439c834518828c2),(187,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step24158 : Forces 14 118 11 [1,3,0,8,0,6,10,0,9,0,0,2,5] [] Required := by
  refine priced 9997 [(89,p 0x6db354936520e290626414834618830c2),(357,p 0x6db35492e520e250622394834518828c2),(268,p 0x6db31492a4a0e25061e394824418820c2),(90,p 0x6db29492a4a0e21061e314824418820c2),(535,p 0x6d92949264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step44996 : Forces 14 118 12 [1,3,0,8,0,6,0,10,9,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step44997 : Forces 14 118 12 [1,3,11,8,0,6,0,10,9,0,0,2,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step44998 : Forces 14 118 12 [1,3,0,8,11,6,0,10,9,0,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step44999 : Forces 14 118 12 [1,3,0,8,0,6,11,10,9,0,0,2,5] [] Required := by
  refine priced 9996 [(333,p 0x1b6cd5246290294726414834618830c2),(1000,p 0xdb6529229481e314824418820c2)] ?_
  decide +kernel

theorem step45000 : Forces 14 118 12 [1,3,0,8,0,6,0,10,9,11,0,2,5] [] Required := by
  refine priced 10003 [(380,p 0x366ad435691ab41528e626414834618830c2),(126,p 0x1b356a16b49320e61e314824418820c2),(633,p 0xd9ab51320e61e314824418820c2),(127,p 0xd9ab51120e61a314824418820c2)] ?_
  decide +kernel

theorem step83613 : Forces 14 118 13 [1,3,0,8,0,6,0,10,9,0,11,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83614 : Forces 14 118 13 [1,3,12,8,0,6,0,10,9,0,11,2,5] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step83615 : Forces 14 118 13 [1,3,0,8,12,6,0,10,9,0,11,2,5] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step83616 : Forces 14 118 13 [1,3,0,8,0,6,12,10,9,0,11,2,5] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step83617 : Forces 14 118 13 [1,3,0,8,0,6,0,10,9,12,11,2,5] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step45001 : Forces 14 118 12 [1,3,0,8,0,6,0,10,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step83613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83614⟩, True.intro⟩, step83615⟩, True.intro⟩, step83616⟩, True.intro⟩, True.intro⟩, step83617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24159 : Forces 14 118 11 [1,3,0,8,0,6,0,10,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step44996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44997⟩, True.intro⟩, step44998⟩, True.intro⟩, step44999⟩, True.intro⟩, True.intro⟩, step45000⟩, step45001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24160 : Forces 14 118 11 [1,3,0,8,0,6,0,0,9,10,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad25d524e622394834518828c2),(1,p 0x366ad455320e61e314824418820c2)] ?_
  decide +kernel

theorem step45002 : Forces 14 118 12 [1,3,0,8,0,6,0,0,9,0,10,2,5] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step45003 : Forces 14 118 12 [1,3,11,8,0,6,0,0,9,0,10,2,5] [] Required := by
  refine priced 4 [(1,p 0x2a52924cf1ce61a2948),(1,p 0xa94a4933c7398294a)] ?_
  decide +kernel

theorem step45004 : Forces 14 118 12 [1,3,0,8,11,6,0,0,9,0,10,2,5] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step45005 : Forces 14 118 12 [1,3,0,8,0,6,11,0,9,0,10,2,5] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step131225 : Forces 14 118 14 [1,3,0,8,0,6,0,11,9,0,10,2,5] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131226 : Forces 14 118 14 [1,3,13,8,0,6,0,11,9,0,10,2,5] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step131227 : Forces 14 118 14 [1,3,0,8,13,6,0,11,9,0,10,2,5] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step159802 : Forces 14 118 15 [1,3,0,8,0,6,13,11,9,0,10,2,5] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159803 : Forces 14 118 15 [1,3,14,8,0,6,13,11,9,0,10,2,5] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step159804 : Forces 14 118 15 [1,3,0,8,14,6,13,11,9,0,10,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step159805 : Forces 14 118 15 [1,3,0,8,0,6,13,11,9,14,10,2,5] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step131228 : Forces 14 118 14 [1,3,0,8,0,6,13,11,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step159802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159803⟩, True.intro⟩, step159804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131229 : Forces 14 118 14 [1,3,0,8,0,6,0,11,9,13,10,2,5] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step83618 : Forces 14 118 13 [1,3,0,8,0,6,0,11,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step131225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131226⟩, True.intro⟩, step131227⟩, True.intro⟩, step131228⟩, True.intro⟩, True.intro⟩, step131229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45006 : Forces 14 118 12 [1,3,0,8,0,6,0,11,9,0,10,2,5] [] Required := by
  refine advance 10 12 ?_ step83618
  decide +kernel

theorem step45007 : Forces 14 118 12 [1,3,0,8,0,6,0,0,9,11,10,2,5] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step24161 : Forces 14 118 11 [1,3,0,8,0,6,0,0,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step45002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45003⟩, True.intro⟩, step45004⟩, True.intro⟩, step45005⟩, step45006⟩, True.intro⟩, step45007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12865 : Forces 14 118 10 [1,3,0,8,0,6,0,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step24155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24156⟩, True.intro⟩, step24157⟩, True.intro⟩, step24158⟩, step24159⟩, True.intro⟩, step24160⟩, step24161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12866 : Forces 14 118 10 [1,3,0,8,0,6,0,0,0,9,0,2,5] [] Required := by
  refine priced 10002 [(192,p 0xd9ab51b65528e62641483c618830c2),(96,p 0xd9ab51b5d528e622414834618830c2),(97,p 0xd9ab51b5d524e622394834618830c2),(769,p 0xd9ab51755320e61e314824418820c2),(96,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step12867 : Forces 14 118 10 [1,3,0,8,0,6,0,0,0,0,9,2,5] [] Required := by
  refine priced 200 [(3,p 0x6db6d524e622414834618830c2),(5,p 0x6db55324e622394834518828c2),(7,p 0x6d955320e61e314824418820c2),(12,p 0x6d54d320e61e314824418820c2),(8,p 0x1344739c294a),(11,p 0x264210)] ?_
  decide +kernel

theorem step6106 : Forces 14 118 9 [1,3,0,8,0,6,0,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step12860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12861⟩, True.intro⟩, step12862⟩, True.intro⟩, step12863⟩, step12864⟩, step12865⟩, step12866⟩, step12867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12868 : Forces 14 118 10 [1,3,0,0,8,6,0,0,0,0,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f34518828c2),(2,p 0x1b6d555320e60e728d24418820c2),(2,p 0xdaa9a688e73091c318818c2)] ?_
  decide +kernel

theorem step12869 : Forces 14 118 10 [1,3,9,0,8,6,0,0,0,0,0,2,5] [] Required := by
  refine priced 9998 [(769,p 0xdb6caa990730839478c41862083102),(3846,p 0xbaa9a239ce)] ?_
  decide +kernel

theorem step12870 : Forces 14 118 10 [1,3,0,9,8,6,0,0,0,0,0,2,5] [] Required := by
  refine priced 12 [(1,p 0xdb6daea92730939441c834618830c2)] ?_
  decide +kernel

theorem step12871 : Forces 14 118 10 [1,3,0,0,8,6,9,0,0,0,0,2,5] [] Required := by
  refine priced 10001 [(800,p 0xdb6daa520e250610828f34518828c2),(133,p 0x6d9553250710830b1c318818c2),(267,p 0x6d9553210710830b1c318818c2),(133,p 0x6d5553210710830b1c318818c2),(134,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step24162 : Forces 14 118 11 [1,3,0,0,8,6,0,9,0,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step24163 : Forces 14 118 11 [1,3,10,0,8,6,0,9,0,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step24164 : Forces 14 118 11 [1,3,0,10,8,6,0,9,0,0,0,2,5] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(527,p 0x36daa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step24165 : Forces 14 118 11 [1,3,0,0,8,6,10,9,0,0,0,2,5] [] Required := by
  refine priced 10002 [(470,p 0x6db6cc4a0524e292612929134618830c2),(335,p 0x1b6d5292812938d2c418820c2),(403,p 0xdb2a92940b1c318818c2),(269,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step24166 : Forces 14 118 11 [1,3,0,0,8,6,0,9,10,0,0,2,5] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612728f34618830c2),(666,p 0x6ca52888e730b1c318818c2)] ?_
  decide +kernel

theorem step24167 : Forces 14 118 11 [1,3,0,0,8,6,0,9,0,10,0,2,5] [] Required := by
  refine priced 100 [(6,p 0x6cd5a8d98941524e612728f34618830c2),(1,p 0x6cd5a8a94941320e610728d2c418820c2),(1,p 0x6cd5a8a94941120e60e728d24418820c2),(4,p 0x6cc5a8a92941120e60e728b1c318818c2),(1,p 0x18b5894a478e73091c318818c2)] ?_
  decide +kernel

theorem step24168 : Forces 14 118 11 [1,3,0,0,8,6,0,9,0,0,10,2,5] [] Required := by
  refine priced 10005 [(570,p 0x36d9a941524e612729134618830c2),(316,p 0x36a92941120e60e728d24318818c2),(127,p 0x195494a088e730b1c318818c2),(190,p 0x154c94a088e73091c318818c2),(316,p 0x5494a478e73091c318818c2)] ?_
  decide +kernel

theorem step12872 : Forces 14 118 10 [1,3,0,0,8,6,0,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step24162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24163⟩, step24164⟩, True.intro⟩, True.intro⟩, step24165⟩, True.intro⟩, step24166⟩, step24167⟩, step24168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12873 : Forces 14 118 10 [1,3,0,0,8,6,0,0,9,0,0,2,5] [] Required := by
  refine priced 10003 [(333,p 0xdb66a9265528e612729134618830c2),(334,p 0xdb66a9265524e612728f34618830c2),(333,p 0xdb252924d11ce60e728b1c318818c2),(333,p 0x1b294a2278e73091c318818c2)] ?_
  decide +kernel

theorem step12874 : Forces 14 118 10 [1,3,0,0,8,6,0,0,0,9,0,2,5] [] Required := by
  refine priced 9999 [(545,p 0xd9ab51b65528e612728f34618830c2),(273,p 0xd9ab51555120e60e728d24418820c2),(182,p 0xd9ab5154d120e60e728d24318818c2),(91,p 0xd98b5154d120e60e728b1c318818c2),(91,p 0xd98b5154d11ce60e728b1c318818c2),(182,p 0xc5ac9a278e73091c318818c2)] ?_
  decide +kernel

theorem step12875 : Forces 14 118 10 [1,3,0,0,8,6,0,0,0,0,9,2,5] [] Required := by
  refine priced 9999 [(435,p 0x6db6d524e612728f34618830c2),(204,p 0x6db55324e610728f34518828c2),(358,p 0x6d54d120e60e728d24318818c2),(26,p 0x32aa688e730b1c318818c2),(281,p 0x2a9a688e73091c318818c2),(26,p 0x2a9a678e73091c318818c2),(307,p 0x55344f1ce61218c6)] ?_
  decide +kernel

theorem step6107 : Forces 14 118 9 [1,3,0,0,8,6,0,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step12868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12869⟩, step12870⟩, True.intro⟩, True.intro⟩, step12871⟩, step12872⟩, step12873⟩, step12874⟩, step12875⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
