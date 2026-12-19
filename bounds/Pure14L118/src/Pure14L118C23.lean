import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5725 : Forces 14 118 9 [1,2,0,0,0,0,0,6,7,0,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step5726 : Forces 14 118 9 [1,2,8,0,0,0,0,6,7,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x17294a1e6962108)] ?_
  decide +kernel

theorem step23136 : Forces 14 118 11 [1,2,0,8,0,0,0,6,7,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step23137 : Forces 14 118 11 [1,2,10,8,0,0,0,6,7,0,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step23138 : Forces 14 118 11 [1,2,0,8,10,0,0,6,7,0,0,5,4] [] Required := by
  refine priced 9999 [(417,p 0x6db35491aa4154c9314418834618830c2),(416,p 0x6db314916a4154c831439882c518828c2),(417,p 0x1b294a22318c1c318818c2)] ?_
  decide +kernel

theorem step23139 : Forces 14 118 11 [1,2,0,8,0,10,0,6,7,0,0,5,4] [] Required := by
  refine priced 10004 [(455,p 0x6db35491aa41528e626414834618830c2),(151,p 0x6db2d4914a41324e61e314824418820c2),(379,p 0x6d9294914a41320e61a314824418820c2),(227,p 0x36b94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step23140 : Forces 14 118 11 [1,2,0,8,0,0,10,6,7,0,0,5,4] [] Required := by
  refine priced 10001 [(175,p 0x6db35491aa40b51caa6494834618830c2),(527,p 0x6db354918a40a51c9a239482c518828c2),(526,p 0x1b54a52489a294824418820c2),(351,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step23141 : Forces 14 118 11 [1,2,0,8,0,0,0,6,7,10,0,5,4] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad22d682a9a2394834518828c2),(527,p 0x366ad435692a99e31482c518828c2),(526,p 0x1e318c)] ?_
  decide +kernel

theorem step43650 : Forces 14 118 12 [1,2,0,8,0,0,0,6,7,0,10,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step43651 : Forces 14 118 12 [1,2,11,8,0,0,0,6,7,0,10,5,4] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step43652 : Forces 14 118 12 [1,2,0,8,11,0,0,6,7,0,10,5,4] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step82702 : Forces 14 118 13 [1,2,0,8,0,11,0,6,7,0,10,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82703 : Forces 14 118 13 [1,2,12,8,0,11,0,6,7,0,10,5,4] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step82704 : Forces 14 118 13 [1,2,0,8,12,11,0,6,7,0,10,5,4] [] Required := by
  refine priced 10003 [(667,p 0xd9aa48d520a92730939441c834618830c2),(333,p 0x1929492641cc24418820c2),(333,p 0x39ce)] ?_
  decide +kernel

theorem step82705 : Forces 14 118 13 [1,2,0,8,0,11,12,6,7,0,10,5,4] [] Required := by
  refine priced 10005 [(556,p 0xd9aa48d5205a8e294626414834618830c2),(555,p 0x1729491a294824418820c2)] ?_
  decide +kernel

theorem step82706 : Forces 14 118 13 [1,2,0,8,0,11,0,6,7,12,10,5,4] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step43653 : Forces 14 118 12 [1,2,0,8,0,11,0,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step82702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82703⟩, True.intro⟩, step82704⟩, True.intro⟩, step82705⟩, True.intro⟩, True.intro⟩, step82706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43654 : Forces 14 118 12 [1,2,0,8,0,0,11,6,7,0,10,5,4] [] Required := by
  refine priced 3334 [(115,p 0x1b35491aa40b51c9a6414834618830c2),(115,p 0x1b354916a40a51c9a239482c518828c2),(153,p 0x5ca52489a294824418820c2)] ?_
  decide +kernel

theorem step43655 : Forces 14 118 12 [1,2,0,8,0,0,0,6,7,11,10,5,4] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step23142 : Forces 14 118 11 [1,2,0,8,0,0,0,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step43650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43651⟩, True.intro⟩, step43652⟩, step43653⟩, step43654⟩, True.intro⟩, True.intro⟩, step43655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12455 : Forces 14 118 10 [1,2,0,8,0,0,0,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step23136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23137⟩, True.intro⟩, step23138⟩, step23139⟩, step23140⟩, True.intro⟩, True.intro⟩, step23141⟩, step23142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5727 : Forces 14 118 9 [1,2,0,8,0,0,0,6,7,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12455
  decide +kernel

theorem step5728 : Forces 14 118 9 [1,2,0,0,8,0,0,6,7,0,0,5,4] [] Required := by
  refine priced 10003 [(322,p 0xdb66a9231482a992628f34618830c2),(117,p 0xdb66a9231482a992628f2c518828c2),(263,p 0xdb66a922d482a992628f2c518828c2),(117,p 0xdb66a922d482a992628d2c518828c2),(409,p 0x1b294a2268c628b1c318818c2),(146,p 0x5ca52888c63091c318818c2)] ?_
  decide +kernel

theorem step23143 : Forces 14 118 11 [1,2,0,0,0,8,0,6,7,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step23144 : Forces 14 118 11 [1,2,10,0,0,8,0,6,7,0,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step23145 : Forces 14 118 11 [1,2,0,10,0,8,0,6,7,0,0,5,4] [] Required := by
  refine priced 10004 [(455,p 0x6db35491aa41528e626414834618830c2),(151,p 0x6db2d4914a41324e61e314824418820c2),(379,p 0x6d9294914a41320e61a314824418820c2),(227,p 0x36b94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step23146 : Forces 14 118 11 [1,2,0,0,10,8,0,6,7,0,0,5,4] [] Required := by
  refine priced 10003 [(235,p 0x6db35491aa41528e612729134618830c2),(236,p 0x6db354918a41528e612729134618830c2),(235,p 0x6db354918a41524e612728d34618830c2),(78,p 0x36c94a48a52088e730b1c318818c2),(432,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step23147 : Forces 14 118 11 [1,2,0,0,0,8,10,6,7,0,0,5,4] [] Required := by
  refine priced 10000 [(247,p 0x6db35491aa40c51c5a8c5533c718838c2),(864,p 0x1b6ca52452903cd24418820c2),(370,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step23148 : Forces 14 118 11 [1,2,0,0,0,8,0,6,7,10,0,5,4] [] Required := by
  refine priced 10001 [(455,p 0x6cd5a86ad235682a51cc4cf34618828c2),(454,p 0x6cd5a86ad22d682a51cc44d2c518828c2)] ?_
  decide +kernel

theorem step43656 : Forces 14 118 12 [1,2,0,0,0,8,0,6,7,0,10,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step43657 : Forces 14 118 12 [1,2,11,0,0,8,0,6,7,0,10,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step82707 : Forces 14 118 13 [1,2,0,11,0,8,0,6,7,0,10,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82708 : Forces 14 118 13 [1,2,12,11,0,8,0,6,7,0,10,5,4] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step82709 : Forces 14 118 13 [1,2,0,11,12,8,0,6,7,0,10,5,4] [] Required := by
  refine priced 10003 [(667,p 0xd9aa48d520a92730939441c834618830c2),(333,p 0x1929492641cc24418820c2),(333,p 0x39ce)] ?_
  decide +kernel

theorem step82710 : Forces 14 118 13 [1,2,0,11,0,8,12,6,7,0,10,5,4] [] Required := by
  refine priced 10005 [(556,p 0xd9aa48d5205a8e294626414834618830c2),(555,p 0x1729491a294824418820c2)] ?_
  decide +kernel

theorem step82711 : Forces 14 118 13 [1,2,0,11,0,8,0,6,7,12,10,5,4] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step43658 : Forces 14 118 12 [1,2,0,11,0,8,0,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step82707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82708⟩, True.intro⟩, step82709⟩, True.intro⟩, step82710⟩, True.intro⟩, True.intro⟩, step82711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43659 : Forces 14 118 12 [1,2,0,0,11,8,0,6,7,0,10,5,4] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step43660 : Forces 14 118 12 [1,2,0,0,0,8,11,6,7,0,10,5,4] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step43661 : Forces 14 118 12 [1,2,0,0,0,8,0,6,7,11,10,5,4] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step23149 : Forces 14 118 11 [1,2,0,0,0,8,0,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step43656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43657⟩, step43658⟩, step43659⟩, True.intro⟩, step43660⟩, True.intro⟩, True.intro⟩, step43661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12456 : Forces 14 118 10 [1,2,0,0,0,8,0,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step23143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23144⟩, step23145⟩, step23146⟩, True.intro⟩, step23147⟩, True.intro⟩, True.intro⟩, step23148⟩, step23149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5729 : Forces 14 118 9 [1,2,0,0,0,8,0,6,7,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12456
  decide +kernel

theorem step5730 : Forces 14 118 9 [1,2,0,0,0,0,8,6,7,0,0,5,4] [] Required := by
  refine priced 9999 [(64,p 0xdb66a92354818a3954d12c518828c2),(128,p 0xdb66a922d4814a3934d12c518828c2),(64,p 0xdb66a922d4814a3934cf2c518828c2),(513,p 0xdb662922d4814a39344f2c518828c2),(257,p 0x6d7294914a4133cb24418820c2),(192,p 0x36a94a48f2cb1c318818c2),(128,p 0xd94a50f2cb1c318818c2),(192,p 0xd94a50f2c91c318818c2)] ?_
  decide +kernel

theorem step5731 : Forces 14 118 9 [1,2,0,0,0,0,0,6,7,8,0,5,4] [] Required := by
  refine priced 10003 [(312,p 0xd9ab50d5a46ad05d54d134618830c2),(41,p 0xd9ab50d5a46ad05d34d134618830c2),(164,p 0xd9ab50d5a46ad05534d134618830c2),(41,p 0xd9ab50d5a46ad05534d134618828c2),(49,p 0xd9ab50d5a462d055344d2c518828c2),(263,p 0x365ad44d134b24418820c2),(443,p 0x6ad644d2c91c318818c2),(32,p 0x16b5863182108)] ?_
  decide +kernel

theorem step5732 : Forces 14 118 9 [1,2,0,0,0,0,0,6,7,0,8,5,4] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step2428 : Forces 14 118 8 [1,2,0,0,0,0,0,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step5725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5726⟩, step5727⟩, step5728⟩, step5729⟩, step5730⟩, True.intro⟩, True.intro⟩, step5731⟩, step5732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5733 : Forces 14 118 9 [1,2,0,0,0,0,0,6,0,7,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step5734 : Forces 14 118 9 [1,2,8,0,0,0,0,6,0,7,0,5,4] [] Required := by
  refine priced 10002 [(59,p 0xd9ab51b35282aaa268c41862083102),(706,p 0xd9ab51729282a9a268a41852082902),(588,p 0xd9ab51529282289a58841842082102),(353,p 0x16b5894a489a294a),(470,p 0x5ad625291a294a),(353,p 0x25291a294a)] ?_
  decide +kernel

theorem step5735 : Forces 14 118 9 [1,2,0,8,0,0,0,6,0,7,0,5,4] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a9a2394834518828c2),(1,p 0xd9ab51529282689e314824418820c2)] ?_
  decide +kernel

theorem step23150 : Forces 14 118 11 [1,2,0,0,8,0,0,6,0,7,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step23151 : Forces 14 118 11 [1,2,10,0,8,0,0,6,0,7,0,5,4] [] Required := by
  refine priced 10001 [(106,p 0x6cd5a8d9a941554931478c41862083102),(320,p 0x6cd5a8c96941544831468a41852082902),(319,p 0x6cd5a8b94941544831468a41852082902),(319,p 0x6cd5a8b94941344831468a41852082902),(1383,p 0x5ad625291e318c)] ?_
  decide +kernel

theorem step23152 : Forces 14 118 11 [1,2,0,10,8,0,0,6,0,7,0,5,4] [] Required := by
  refine priced 10003 [(179,p 0x6cd5a8d9a9415548314418834618830c2),(357,p 0x6cd5a8d9694154c831439882c518828c2),(178,p 0x6cd5a8a94941344731431882c518820c2),(536,p 0x6cd5a8a949413447314318824418820c2)] ?_
  decide +kernel

theorem step43662 : Forces 14 118 12 [1,2,0,0,8,10,0,6,0,7,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step82712 : Forces 14 118 13 [1,2,11,0,8,10,0,6,0,7,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step82713 : Forces 14 118 13 [1,2,11,12,8,10,0,6,0,7,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step82714 : Forces 14 118 13 [1,2,11,0,8,10,12,6,0,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step82715 : Forces 14 118 13 [1,2,11,0,8,10,0,6,12,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step82716 : Forces 14 118 13 [1,2,11,0,8,10,0,6,0,7,12,5,4] [] Required := by
  refine priced 10001 [(1765,p 0x2a525044839858841842082102),(588,p 0x2a4a504473982108),(588,p 0x992940839c2108)] ?_
  decide +kernel

theorem step43663 : Forces 14 118 12 [1,2,11,0,8,10,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step82712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82713⟩, True.intro⟩, True.intro⟩, step82714⟩, True.intro⟩, step82715⟩, True.intro⟩, step82716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43664 : Forces 14 118 12 [1,2,0,11,8,10,0,6,0,7,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0a92730839441c834618828c2),(1,p 0x366ad46cb4a0a92730839439c82c518828c2),(1,p 0x1b356a2e52504c839841ca2c518820c2),(1,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step82717 : Forces 14 118 13 [1,2,0,0,8,10,11,6,0,7,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step130826 : Forces 14 118 14 [1,2,12,0,8,10,11,6,0,7,0,5,4] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step130827 : Forces 14 118 14 [1,2,12,13,8,10,11,6,0,7,0,5,4] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step130828 : Forces 14 118 14 [1,2,12,0,8,10,11,6,13,7,0,5,4] [] Required := by
  refine priced 10003 [(755,p 0x1b356a1ab48d5a078c41862083102),(188,p 0x6cb5a82108),(189,p 0x5ad6)] ?_
  decide +kernel

theorem step130829 : Forces 14 118 14 [1,2,12,0,8,10,11,6,0,7,13,5,4] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step82718 : Forces 14 118 13 [1,2,12,0,8,10,11,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step130826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130828⟩, True.intro⟩, step130829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82719 : Forces 14 118 13 [1,2,0,12,8,10,11,6,0,7,0,5,4] [] Required := by
  refine priced 10000 [(769,p 0x6cd5a8d96940a49c4a4c34518828c2),(385,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step82720 : Forces 14 118 13 [1,2,0,0,8,10,11,6,12,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step82721 : Forces 14 118 13 [1,2,0,0,8,10,11,6,0,7,12,5,4] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step43665 : Forces 14 118 12 [1,2,0,0,8,10,11,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step82717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82718⟩, step82719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82720⟩, True.intro⟩, step82721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43666 : Forces 14 118 12 [1,2,0,0,8,10,0,6,11,7,0,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step43667 : Forces 14 118 12 [1,2,0,0,8,10,0,6,0,7,11,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step23153 : Forces 14 118 11 [1,2,0,0,8,10,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step43662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43663⟩, step43664⟩, True.intro⟩, True.intro⟩, step43665⟩, True.intro⟩, step43666⟩, True.intro⟩, step43667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43668 : Forces 14 118 12 [1,2,0,0,8,0,10,6,0,7,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step43669 : Forces 14 118 12 [1,2,11,0,8,0,10,6,0,7,0,5,4] [] Required := by
  refine priced 10002 [(714,p 0x366ad464a4a0524e4c831468a41852082902),(715,p 0x366ad454a4a04a4e44831458841842082102)] ?_
  decide +kernel

theorem step43670 : Forces 14 118 12 [1,2,0,11,8,0,10,6,0,7,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0524e4c8314418834618828c2),(1,p 0x366ad46cb4a0524e4c831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c518820c2),(1,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step82722 : Forces 14 118 13 [1,2,0,0,8,11,10,6,0,7,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step82723 : Forces 14 118 13 [1,2,12,0,8,11,10,6,0,7,0,5,4] [] Required := by
  refine priced 10002 [(357,p 0xd9ab5192d2814938949868a41852082902),(357,p 0xd9ab517292814938949868a41852082902),(715,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step82724 : Forces 14 118 13 [1,2,0,12,8,11,10,6,0,7,0,5,4] [] Required := by
  refine priced 10002 [(714,p 0x6cd5a8c94940a49c4a4c2c518820c2),(715,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step82725 : Forces 14 118 13 [1,2,0,0,8,11,10,6,12,7,0,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step82726 : Forces 14 118 13 [1,2,0,0,8,11,10,6,0,7,12,5,4] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step43671 : Forces 14 118 12 [1,2,0,0,8,11,10,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step82722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82723⟩, step82724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82725⟩, True.intro⟩, step82726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43672 : Forces 14 118 12 [1,2,0,0,8,0,10,6,11,7,0,5,4] [] Required := by
  refine priced 10000 [(167,p 0x1b356a1ab48b5a0a92628f2c518828c2),(833,p 0x1b356a1ab48b5a0a90628d2c518828c2),(333,p 0xe63091c318818c2)] ?_
  decide +kernel

theorem step43673 : Forces 14 118 12 [1,2,0,0,8,0,10,6,0,7,11,5,4] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step23154 : Forces 14 118 11 [1,2,0,0,8,0,10,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step43668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43669⟩, step43670⟩, True.intro⟩, step43671⟩, True.intro⟩, True.intro⟩, step43672⟩, True.intro⟩, step43673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23155 : Forces 14 118 11 [1,2,0,0,8,0,0,6,10,7,0,5,4] [] Required := by
  refine priced 10001 [(455,p 0x6cd5a86ad235682aa92628f34618828c2),(454,p 0x6cd5a86ad22d682aa90628d2c518828c2)] ?_
  decide +kernel

theorem step23156 : Forces 14 118 11 [1,2,0,0,8,0,0,6,0,7,10,5,4] [] Required := by
  refine priced 10003 [(667,p 0x1b2d282a890628f2c518828c2),(222,p 0x17292826890628d2c518828c2),(222,p 0x1525282288e628b1c318818c2),(445,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step12457 : Forces 14 118 10 [1,2,0,0,8,0,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step23150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23151⟩, step23152⟩, True.intro⟩, step23153⟩, step23154⟩, True.intro⟩, step23155⟩, True.intro⟩, step23156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5736 : Forces 14 118 9 [1,2,0,0,8,0,0,6,0,7,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12457
  decide +kernel

theorem step23157 : Forces 14 118 11 [1,2,0,0,0,8,0,6,0,7,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step43674 : Forces 14 118 12 [1,2,10,0,0,8,0,6,0,7,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step43675 : Forces 14 118 12 [1,2,10,11,0,8,0,6,0,7,0,5,4] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94941120e61e3148),(834,p 0x6cd5a8a9494111ce61a2948),(3333,p 0x12948739c294a)] ?_
  decide +kernel

theorem step159644 : Forces 14 118 15 [1,2,10,0,11,8,0,6,0,7,0,5,4] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step159645 : Forces 14 118 15 [1,2,10,14,11,8,0,6,0,7,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step173265 : Forces 14 118 16 [1,2,10,0,11,8,14,6,0,7,0,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173266 : Forces 14 118 16 [1,2,10,15,11,8,14,6,0,7,0,5,4] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step173267 : Forces 14 118 16 [1,2,10,0,11,8,14,6,15,7,0,5,4] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step173268 : Forces 14 118 16 [1,2,10,0,11,8,14,6,0,7,15,5,4] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step159646 : Forces 14 118 15 [1,2,10,0,11,8,14,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step173265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173267⟩, True.intro⟩, step173268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159647 : Forces 14 118 15 [1,2,10,0,11,8,0,6,14,7,0,5,4] [] Required := by
  refine priced 10003 [(556,p 0x1b356a1ab48d5a0a94730939478c41862083102),(555,p 0x6cd5a8990730739458841842082102)] ?_
  decide +kernel

theorem step159648 : Forces 14 118 15 [1,2,10,0,11,8,0,6,0,7,14,5,4] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step130830 : Forces 14 118 14 [1,2,10,0,11,8,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step159644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159645⟩, True.intro⟩, True.intro⟩, step159646⟩, True.intro⟩, step159647⟩, True.intro⟩, step159648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82727 : Forces 14 118 13 [1,2,10,0,11,8,0,6,0,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step130830
  decide +kernel

theorem step43676 : Forces 14 118 12 [1,2,10,0,11,8,0,6,0,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step82727
  decide +kernel

theorem step43677 : Forces 14 118 12 [1,2,10,0,0,8,11,6,0,7,0,5,4] [] Required := by
  refine priced 9998 [(385,p 0x366ad45ca4a0524e25262268a41852082102),(384,p 0x366ad45ca4a0524e25262268841842082102),(769,p 0x1b356a2a525025272268841842082102)] ?_
  decide +kernel

theorem step43678 : Forces 14 118 12 [1,2,10,0,0,8,0,6,11,7,0,5,4] [] Required := by
  refine priced 10004 [(455,p 0x366ad435691ab41528e62278c41862083102),(454,p 0x1b356a16b49320e61e68841842082102),(455,p 0x16b58f1ce61a2108),(454,p 0x16b58f1ce6162108),(455,p 0x5ad61ce7162108)] ?_
  decide +kernel

theorem step43679 : Forces 14 118 12 [1,2,10,0,0,8,0,6,0,7,11,5,4] [] Required := by
  refine priced 10001 [(833,p 0xa94941120e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x4a521ce7162108),(2500,p 0x12948739c294a)] ?_
  decide +kernel

theorem step23158 : Forces 14 118 11 [1,2,10,0,0,8,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step43674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step43675⟩, step43676⟩, True.intro⟩, step43677⟩, True.intro⟩, step43678⟩, True.intro⟩, step43679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23159 : Forces 14 118 11 [1,2,0,10,0,8,0,6,0,7,0,5,4] [] Required := by
  refine priced 10003 [(179,p 0x6cd5a8d9a941528e622414834618830c2),(357,p 0x6cd5a8d96941524e62239482c518828c2),(178,p 0x6cd5a8a94941320e61e31482c518820c2),(536,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step43680 : Forces 14 118 12 [1,2,0,0,10,8,0,6,0,7,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step82728 : Forces 14 118 13 [1,2,11,0,10,8,0,6,0,7,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step82729 : Forces 14 118 13 [1,2,11,12,10,8,0,6,0,7,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step82730 : Forces 14 118 13 [1,2,11,0,10,8,12,6,0,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step82731 : Forces 14 118 13 [1,2,11,0,10,8,0,6,12,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step82732 : Forces 14 118 13 [1,2,11,0,10,8,0,6,0,7,12,5,4] [] Required := by
  refine priced 10001 [(1765,p 0x2a525044839858841842082102),(588,p 0x2a4a504473982108),(588,p 0x992940839c2108)] ?_
  decide +kernel

theorem step43681 : Forces 14 118 12 [1,2,11,0,10,8,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step82728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82729⟩, True.intro⟩, True.intro⟩, step82730⟩, True.intro⟩, step82731⟩, True.intro⟩, step82732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43682 : Forces 14 118 12 [1,2,0,11,10,8,0,6,0,7,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0a92730839441c834618828c2),(1,p 0x366ad46cb4a0a92730839439c82c518828c2),(1,p 0x1b356a2e52504c839841ca2c518820c2),(1,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step43683 : Forces 14 118 12 [1,2,0,0,10,8,11,6,0,7,0,5,4] [] Required := by
  refine priced 9998 [(385,p 0x1b356a2e5250292712930d2c518820c2),(384,p 0x1b356a2e5250292712930d24418820c2),(769,p 0xd9ab515292812938d24418820c2)] ?_
  decide +kernel

theorem step43684 : Forces 14 118 12 [1,2,0,0,10,8,0,6,11,7,0,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step43685 : Forces 14 118 12 [1,2,0,0,10,8,0,6,0,7,11,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step23160 : Forces 14 118 11 [1,2,0,0,10,8,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step43680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43681⟩, step43682⟩, True.intro⟩, True.intro⟩, step43683⟩, True.intro⟩, step43684⟩, True.intro⟩, step43685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23161 : Forces 14 118 11 [1,2,0,0,0,8,10,6,0,7,0,5,4] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step23162 : Forces 14 118 11 [1,2,0,0,0,8,0,6,10,7,0,5,4] [] Required := by
  refine priced 10001 [(455,p 0x6cd5a86ad235682a51cc4cf34618828c2),(454,p 0x6cd5a86ad22d682a51cc44d2c518828c2)] ?_
  decide +kernel

theorem step23163 : Forces 14 118 11 [1,2,0,0,0,8,0,6,0,7,10,5,4] [] Required := by
  refine priced 10002 [(119,p 0x1b35282e51cc4d134618830c2),(357,p 0x1929282641cc3cd24418820c2),(238,p 0x1729282641cc3cd24418820c2),(357,p 0x1529282641cc3cd24418820c2),(239,p 0x1529282241cc3cd24418820c2),(119,p 0x1529282241cc34d24418820c2),(238,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step12458 : Forces 14 118 10 [1,2,0,0,0,8,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step23157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23158⟩, step23159⟩, step23160⟩, True.intro⟩, step23161⟩, True.intro⟩, step23162⟩, True.intro⟩, step23163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5737 : Forces 14 118 9 [1,2,0,0,0,8,0,6,0,7,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12458
  decide +kernel

theorem step5738 : Forces 14 118 9 [1,2,0,0,0,0,8,6,0,7,0,5,4] [] Required := by
  refine priced 10002 [(476,p 0xd9ab519292814939344f2c518828c2),(476,p 0xd9ab517292814939144d24418820c2),(477,p 0xd9ab51529281293913cb24418820c2),(476,p 0x294a)] ?_
  decide +kernel

theorem step5739 : Forces 14 118 9 [1,2,0,0,0,0,0,6,8,7,0,5,4] [] Required := by
  refine priced 10003 [(312,p 0xd9ab50d5a46ad05d54d134618830c2),(41,p 0xd9ab50d5a46ad05d34d134618830c2),(164,p 0xd9ab50d5a46ad05534d134618830c2),(41,p 0xd9ab50d5a46ad05534d134618828c2),(49,p 0xd9ab50d5a462d055344d2c518828c2),(263,p 0x365ad44d134b24418820c2),(443,p 0x6ad644d2c91c318818c2),(32,p 0x16b5863182108)] ?_
  decide +kernel

theorem step5740 : Forces 14 118 9 [1,2,0,0,0,0,0,6,0,7,8,5,4] [] Required := by
  refine priced 10002 [(517,p 0x365a5055344f34518828c2),(62,p 0x2e52504d144f2c518828c2),(27,p 0x2e52504d13cd2c518828c2),(418,p 0x2e52504d13cd24418820c2),(27,p 0x2e4a504cf3cd24418820c2),(10,p 0x264a5044f34d1c318818c2),(99,p 0x264a5044f34b1c318818c2),(275,p 0x264a5044f3491c318818c2),(10,p 0x264a5044d3491c318818c2),(79,p 0x1325282269a48e18c4),(10,p 0x25292269648e18c4),(179,p 0x25291e6962108)] ?_
  decide +kernel

theorem step2429 : Forces 14 118 8 [1,2,0,0,0,0,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step5733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5734⟩, step5735⟩, step5736⟩, step5737⟩, step5738⟩, True.intro⟩, step5739⟩, True.intro⟩, step5740⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
