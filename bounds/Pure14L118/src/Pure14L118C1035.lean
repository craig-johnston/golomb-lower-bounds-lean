import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22679 : Forces 14 118 10 [3,1,0,0,0,0,0,8,0,6,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step22680 : Forces 14 118 10 [3,1,9,0,0,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xd9ab51729282689e68a41852082102),(769,p 0xd9ab51529282689a58841842082102),(1539,p 0x94a479a294a),(769,p 0x1a294a)] ?_
  decide +kernel

theorem step22681 : Forces 14 118 10 [3,1,0,9,0,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 10003 [(179,p 0xd9ab51b35282aaa2414834618830c2),(357,p 0xd9ab51b2d282a9a239482c518828c2),(178,p 0xd9ab51529282689e31482c518820c2),(536,p 0xd9ab51529282689e314824418820c2)] ?_
  decide +kernel

theorem step43059 : Forces 14 118 11 [3,1,0,0,9,0,0,8,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step43060 : Forces 14 118 11 [3,1,10,0,9,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 9997 [(357,p 0x6cd5a8d96941544831468c41852082902),(714,p 0x6cd5a8b94941344831468a41852082902),(1429,p 0x5ad625291e318c),(714,p 0x25291e318c)] ?_
  decide +kernel

theorem step43061 : Forces 14 118 11 [3,1,0,10,9,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8d9894154c8314418834618828c2),(1,p 0x6cd5a8d9694154c831439882c518828c2),(1,p 0x6cd5a8b94941344831431882c518820c2),(1,p 0x6cd5a8a949413447314318824418820c2)] ?_
  decide +kernel

theorem step82332 : Forces 14 118 12 [3,1,0,0,9,10,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step159560 : Forces 14 118 14 [3,1,11,0,9,10,0,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step159561 : Forces 14 118 14 [3,1,11,13,9,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step173218 : Forces 14 118 15 [3,1,11,0,9,10,13,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173219 : Forces 14 118 15 [3,1,11,14,9,10,13,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step184787 : Forces 14 118 17 [3,1,11,0,9,10,13,8,14,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184788 : Forces 14 118 17 [3,1,11,16,9,10,13,8,14,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step184789 : Forces 14 118 17 [3,1,11,0,9,10,13,8,14,6,16,5,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step180448 : Forces 14 118 16 [3,1,11,0,9,10,13,8,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step184787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173220 : Forces 14 118 15 [3,1,11,0,9,10,13,8,14,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step180448
  decide +kernel

theorem step173221 : Forces 14 118 15 [3,1,11,0,9,10,13,8,0,6,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step159562 : Forces 14 118 14 [3,1,11,0,9,10,13,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173220⟩, True.intro⟩, step173221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159563 : Forces 14 118 14 [3,1,11,0,9,10,0,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step159564 : Forces 14 118 14 [3,1,11,0,9,10,0,8,0,6,13,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step130701 : Forces 14 118 13 [3,1,11,0,9,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step159560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159561⟩, True.intro⟩, True.intro⟩, step159562⟩, True.intro⟩, step159563⟩, True.intro⟩, step159564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82333 : Forces 14 118 12 [3,1,11,0,9,10,0,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step130701
  decide +kernel

theorem step82334 : Forces 14 118 12 [3,1,0,11,9,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 10000 [(769,p 0x366ad46cb4a0a92730839439c834518828c2),(385,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step82335 : Forces 14 118 12 [3,1,0,0,9,10,11,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step82336 : Forces 14 118 12 [3,1,0,0,9,10,0,8,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step82337 : Forces 14 118 12 [3,1,0,0,9,10,0,8,0,6,11,5,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e60e728d24418820c2)] ?_
  decide +kernel

theorem step43062 : Forces 14 118 11 [3,1,0,0,9,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82333⟩, step82334⟩, True.intro⟩, True.intro⟩, step82335⟩, True.intro⟩, step82336⟩, True.intro⟩, step82337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82338 : Forces 14 118 12 [3,1,0,0,9,0,10,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step82339 : Forces 14 118 12 [3,1,11,0,9,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step82340 : Forces 14 118 12 [3,1,0,11,9,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 10000 [(256,p 0x366ad46cb4a0524e4c831441882c518828c2),(257,p 0x366ad46cb4a0524e4c831439882c518828c2),(256,p 0x366ad45ca4a0524e44831439882c518828c2),(513,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step130702 : Forces 14 118 13 [3,1,0,0,9,11,10,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step173222 : Forces 14 118 15 [3,1,12,0,9,11,10,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173223 : Forces 14 118 15 [3,1,12,14,9,11,10,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step173224 : Forces 14 118 15 [3,1,12,0,9,11,10,8,14,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step173225 : Forces 14 118 15 [3,1,12,0,9,11,10,8,0,6,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step159565 : Forces 14 118 14 [3,1,12,0,9,11,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173224⟩, True.intro⟩, step173225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130703 : Forces 14 118 13 [3,1,12,0,9,11,10,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159565
  decide +kernel

theorem step130704 : Forces 14 118 13 [3,1,0,12,9,11,10,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step130705 : Forces 14 118 13 [3,1,0,0,9,11,10,8,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step130706 : Forces 14 118 13 [3,1,0,0,9,11,10,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step82341 : Forces 14 118 12 [3,1,0,0,9,11,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step130702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130703⟩, step130704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130705⟩, True.intro⟩, step130706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82342 : Forces 14 118 12 [3,1,0,0,9,0,10,8,11,6,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step82343 : Forces 14 118 12 [3,1,0,0,9,0,10,8,0,6,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step43063 : Forces 14 118 11 [3,1,0,0,9,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82339⟩, step82340⟩, True.intro⟩, step82341⟩, True.intro⟩, True.intro⟩, step82342⟩, True.intro⟩, step82343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43064 : Forces 14 118 11 [3,1,0,0,9,0,0,8,10,6,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34618830c2),(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a992628d2c518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step43065 : Forces 14 118 11 [3,1,0,0,9,0,0,8,0,6,10,5,2] [] Required := by
  refine priced 9999 [(476,p 0x1b2d282a890628f2c518828c2),(476,p 0x1729282288e628d24418820c2),(953,p 0x1525282278c628b1c318818c2),(476,p 0x3c63182108)] ?_
  decide +kernel

theorem step22682 : Forces 14 118 10 [3,1,0,0,9,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step43059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43060⟩, step43061⟩, True.intro⟩, step43062⟩, step43063⟩, True.intro⟩, step43064⟩, True.intro⟩, step43065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43066 : Forces 14 118 11 [3,1,0,0,0,9,0,8,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step43067 : Forces 14 118 11 [3,1,10,0,0,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94941120e61e68841842082102),(834,p 0x6cd5a8a9494111ce61a58841842082102),(833,p 0x4a521ce7162108),(2500,p 0x12948739c294a)] ?_
  decide +kernel

theorem step43068 : Forces 14 118 11 [3,1,0,10,0,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 9996 [(180,p 0x6cd5a8d9a941728e626414834618830c2),(90,p 0x6cd5a8d9a941524e622414834618830c2),(45,p 0x6cd5a8d9a941524e622394834618830c2),(90,p 0x6cd5a8d96941524e622394834618830c2),(856,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step82344 : Forces 14 118 12 [3,1,0,0,10,9,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step159566 : Forces 14 118 14 [3,1,11,0,10,9,0,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step159567 : Forces 14 118 14 [3,1,11,13,10,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step173226 : Forces 14 118 15 [3,1,11,0,10,9,13,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173227 : Forces 14 118 15 [3,1,11,14,10,9,13,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a5250)] ?_
  decide +kernel

theorem step173228 : Forces 14 118 15 [3,1,11,0,10,9,13,8,14,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step173229 : Forces 14 118 15 [3,1,11,0,10,9,13,8,0,6,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step159568 : Forces 14 118 14 [3,1,11,0,10,9,13,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173228⟩, True.intro⟩, step173229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159569 : Forces 14 118 14 [3,1,11,0,10,9,0,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step159570 : Forces 14 118 14 [3,1,11,0,10,9,0,8,0,6,13,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step130707 : Forces 14 118 13 [3,1,11,0,10,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step159566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159567⟩, True.intro⟩, True.intro⟩, step159568⟩, True.intro⟩, step159569⟩, True.intro⟩, step159570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82345 : Forces 14 118 12 [3,1,11,0,10,9,0,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step130707
  decide +kernel

theorem step82346 : Forces 14 118 12 [3,1,0,11,10,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0x366ad46cd4a0a94730939441c834618830c2),(209,p 0x366ad46cd4a0a92730839441c834618830c2),(833,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step82347 : Forces 14 118 12 [3,1,0,0,10,9,11,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step82348 : Forces 14 118 12 [3,1,0,0,10,9,0,8,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step82349 : Forces 14 118 12 [3,1,0,0,10,9,0,8,0,6,11,5,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e60e728d24418820c2)] ?_
  decide +kernel

theorem step43069 : Forces 14 118 11 [3,1,0,0,10,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82345⟩, step82346⟩, True.intro⟩, True.intro⟩, step82347⟩, True.intro⟩, step82348⟩, True.intro⟩, step82349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82350 : Forces 14 118 12 [3,1,0,0,0,9,10,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step82351 : Forces 14 118 12 [3,1,11,0,0,9,10,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e68841842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step82352 : Forces 14 118 12 [3,1,0,11,0,9,10,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(84,p 0x366ad46cd4a0624e292626414834618830c2),(168,p 0x366ad46cc4a0524e292626414834618830c2),(84,p 0x366ad46cc4a0524e292626414834618828c2),(1009,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step130708 : Forces 14 118 13 [3,1,0,0,11,9,10,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step173230 : Forces 14 118 15 [3,1,12,0,11,9,10,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173231 : Forces 14 118 15 [3,1,12,14,11,9,10,8,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step173232 : Forces 14 118 15 [3,1,12,0,11,9,10,8,14,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step173233 : Forces 14 118 15 [3,1,12,0,11,9,10,8,0,6,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step159571 : Forces 14 118 14 [3,1,12,0,11,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173232⟩, True.intro⟩, step173233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130709 : Forces 14 118 13 [3,1,12,0,11,9,10,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159571
  decide +kernel

theorem step130710 : Forces 14 118 13 [3,1,0,12,11,9,10,8,0,6,0,5,2] [] Required := by
  refine priced 9996 [(222,p 0xd9ab51b352816938a4984a4a34618830c2),(111,p 0xd9ab51b2d2814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step130711 : Forces 14 118 13 [3,1,0,0,11,9,10,8,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step130712 : Forces 14 118 13 [3,1,0,0,11,9,10,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82353 : Forces 14 118 12 [3,1,0,0,11,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step130708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130709⟩, step130710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130711⟩, True.intro⟩, step130712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82354 : Forces 14 118 12 [3,1,0,0,0,9,10,8,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step82355 : Forces 14 118 12 [3,1,0,0,0,9,10,8,0,6,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step43070 : Forces 14 118 11 [3,1,0,0,0,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82351⟩, step82352⟩, step82353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82354⟩, True.intro⟩, step82355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43071 : Forces 14 118 11 [3,1,0,0,0,9,0,8,10,6,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad235682a51cc4cf34618830c2),(555,p 0x1b356a2641cc3cb24418820c2)] ?_
  decide +kernel

theorem step43072 : Forces 14 118 11 [3,1,0,0,0,9,0,8,0,6,10,5,2] [] Required := by
  refine priced 10002 [(213,p 0x1b35282a49cc44f2c518828c2),(213,p 0x1729282641cc3cd24418820c2),(851,p 0x1529282641cc3cd24418820c2),(212,p 0x1529282241cc34d24418818c2),(213,p 0x1529282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22683 : Forces 14 118 10 [3,1,0,0,0,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step43066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43067⟩, step43068⟩, step43069⟩, True.intro⟩, step43070⟩, True.intro⟩, step43071⟩, True.intro⟩, step43072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43073 : Forces 14 118 11 [3,1,0,0,0,0,9,8,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step43074 : Forces 14 118 11 [3,1,10,0,0,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c89e68841842082102),(834,p 0x6cd5a8a94940949c89e58841842082102),(833,p 0x94a46962108)] ?_
  decide +kernel

theorem step43075 : Forces 14 118 11 [3,1,0,10,0,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8d96940a49c9a241482c518828c2),(222,p 0x6cd5a8d96940a49c9a239482c518828c2),(223,p 0x6cd5a8b94940a49c9a239482c518828c2),(444,p 0x6cd5a8a94940949c89e314824418820c2),(222,p 0x6cd5a8a94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step82356 : Forces 14 118 12 [3,1,0,0,10,0,9,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step82357 : Forces 14 118 12 [3,1,11,0,10,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e44831468a41852082902),(1053,p 0x366ad454a4a04a4e44731458841842082102),(1053,p 0x94a4318c)] ?_
  decide +kernel

theorem step82358 : Forces 14 118 12 [3,1,0,11,10,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 10000 [(256,p 0x366ad46cb4a0524e4c831441882c518828c2),(257,p 0x366ad46cb4a0524e4c831439882c518828c2),(256,p 0x366ad45ca4a0524e44831439882c518828c2),(513,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step130713 : Forces 14 118 13 [3,1,0,0,10,11,9,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step173234 : Forces 14 118 15 [3,1,12,0,10,11,9,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173235 : Forces 14 118 15 [3,1,12,14,10,11,9,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step173236 : Forces 14 118 15 [3,1,12,0,10,11,9,8,14,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step173237 : Forces 14 118 15 [3,1,12,0,10,11,9,8,0,6,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step159572 : Forces 14 118 14 [3,1,12,0,10,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173236⟩, True.intro⟩, step173237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130714 : Forces 14 118 13 [3,1,12,0,10,11,9,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159572
  decide +kernel

theorem step130715 : Forces 14 118 13 [3,1,0,12,10,11,9,8,0,6,0,5,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8d96940a49c4a4c2c518828c2),(223,p 0x6cd5a8b94940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step130716 : Forces 14 118 13 [3,1,0,0,10,11,9,8,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step130717 : Forces 14 118 13 [3,1,0,0,10,11,9,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step82359 : Forces 14 118 12 [3,1,0,0,10,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step130713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130714⟩, step130715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130716⟩, True.intro⟩, step130717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82360 : Forces 14 118 12 [3,1,0,0,10,0,9,8,11,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step82361 : Forces 14 118 12 [3,1,0,0,10,0,9,8,0,6,11,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step43076 : Forces 14 118 11 [3,1,0,0,10,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82357⟩, step82358⟩, True.intro⟩, step82359⟩, True.intro⟩, True.intro⟩, step82360⟩, True.intro⟩, step82361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82362 : Forces 14 118 12 [3,1,0,0,0,10,9,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step82363 : Forces 14 118 12 [3,1,11,0,0,10,9,8,0,6,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x366ad45ca4a0524e25262268a41852082902),(1,p 0x1b356a2a525029271e68841842082102),(1,p 0x1b356a2a525029271e58841842082102),(1,p 0x1b356a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step82364 : Forces 14 118 12 [3,1,0,11,0,10,9,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(714,p 0x366ad464a4a0524e25262239482c518820c2),(715,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step130718 : Forces 14 118 13 [3,1,0,0,11,10,9,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step130719 : Forces 14 118 13 [3,1,12,0,11,10,9,8,0,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xd9ab517292814938949868a41852082102),(1,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step130720 : Forces 14 118 13 [3,1,0,12,11,10,9,8,0,6,0,5,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8d96940a49c4a4c2c518828c2),(223,p 0x6cd5a8b94940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step130721 : Forces 14 118 13 [3,1,0,0,11,10,9,8,12,6,0,5,2] [] Required := by
  refine priced 9999 [(408,p 0x366ad4356916b40f34618828c2),(816,p 0x1b356a16b48d24418820c2),(205,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step130722 : Forces 14 118 13 [3,1,0,0,11,10,9,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82365 : Forces 14 118 12 [3,1,0,0,11,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step130718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130719⟩, step130720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130721⟩, True.intro⟩, step130722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82366 : Forces 14 118 12 [3,1,0,0,0,10,9,8,11,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step82367 : Forces 14 118 12 [3,1,0,0,0,10,9,8,0,6,11,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step43077 : Forces 14 118 11 [3,1,0,0,0,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82363⟩, step82364⟩, step82365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82366⟩, True.intro⟩, step82367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43078 : Forces 14 118 11 [3,1,0,0,0,0,9,8,10,6,0,5,2] [] Required := by
  refine priced 10000 [(167,p 0x366ad4356916b4154cf2c518828c2),(833,p 0x366ad4356916b41544d2c518828c2),(333,p 0xf2c91c318818c2)] ?_
  decide +kernel

theorem step43079 : Forces 14 118 11 [3,1,0,0,0,0,9,8,0,6,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step22684 : Forces 14 118 10 [3,1,0,0,0,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step43073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43074⟩, step43075⟩, step43076⟩, step43077⟩, True.intro⟩, True.intro⟩, step43078⟩, True.intro⟩, step43079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22685 : Forces 14 118 10 [3,1,0,0,0,0,0,8,9,6,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0xd9ab50d5a46ad05554cf34618828c2),(454,p 0xd9ab50d5a45ad055544d2c518828c2)] ?_
  decide +kernel

theorem step22686 : Forces 14 118 10 [3,1,0,0,0,0,0,8,0,6,9,5,2] [] Required := by
  refine priced 10000 [(43,p 0x366a5065544f2c518828c2),(256,p 0x366a5055144d2c518828c2),(43,p 0x2e52504d13cd24418820c2),(1154,p 0x2a52504d13cd24418820c2),(42,p 0x2a52504d134b1c318818c2)] ?_
  decide +kernel

theorem step12173 : Forces 14 118 9 [3,1,0,0,0,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step22679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22680⟩, step22681⟩, step22682⟩, step22683⟩, step22684⟩, True.intro⟩, step22685⟩, True.intro⟩, step22686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12174 : Forces 14 118 9 [3,1,0,0,0,0,0,0,8,6,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab49955544f34518828c2),(1,p 0x1b356a1ab4955533cd2c518828c2),(1,p 0xf34529418c6)] ?_
  decide +kernel

theorem step12175 : Forces 14 118 9 [3,1,0,0,0,0,0,0,0,6,8,5,2] [] Required := by
  refine priced 10002 [(517,p 0x6d755344f34518828c2),(62,p 0x5d54d144f2c518828c2),(27,p 0x5d54d13cd2c518828c2),(418,p 0x5d54d13cd24418820c2),(27,p 0x5d34cf3cd24418820c2),(10,p 0x4d344f34d1c318818c2),(99,p 0x4d344f34b1c318818c2),(275,p 0x4d344f3491c318818c2),(10,p 0x4d344d3491c318818c2),(79,p 0x269a269a48e18c4),(10,p 0x268a269648e18c4),(179,p 0x2689e6962108)] ?_
  decide +kernel

theorem step2223 : Forces 14 118 7 [3,1,0,0,0,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x2a9a279a59218c6)] ?_
  decide +kernel

theorem step147 : Forces 14 118 4 [0,1,3,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db6d755344f18830a410b),(2,p 0x1b6db5554d13cd1083084109),(2,p 0x36daa9a689e6884207),(3,p 0x1ac605),(18,p 0x3)] ?_
  decide +kernel

theorem step148 : Forces 14 118 4 [0,1,0,3,0,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(19,p 0x1b6db6db5534c929078c310d),(651,p 0x1b6db6d755344729068a310b),(10,p 0x1b6db6d54d33c72905883109),(19,p 0x1b6db5554d33c62904883109),(340,p 0x1b6db5554d13c62904883109),(9,p 0x1b6db5534d13c62904883109),(142,p 0x1b6d74d34d13462904883109),(19,p 0x1b6d54d34d12c52904883109),(113,p 0x6cd5ac9a278c6305),(571,p 0x1ac605),(3107,p 0x3)] ?_
  decide +kernel

theorem step149 : Forces 14 118 4 [0,1,0,0,3,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(248,p 0x1b6db6d955324c51e68c310b),(249,p 0x1b6db6d755324c51e58a310b),(404,p 0x1b6db5d54d120c51a58a310b),(31,p 0x1b6db55544f1cc5163863107),(31,p 0x1b6d955344f1cc5163863107),(279,p 0x1b6d755344f1cc5163863107),(62,p 0x1b6d755344f18c5163863107),(31,p 0x1b6d74d344f18c5163863107),(31,p 0x1b6d74d344d18c5123863107),(32,p 0x358c108405),(667,p 0x1ac605)] ?_
  decide +kernel

theorem step150 : Forces 14 118 4 [0,1,0,0,0,3,0,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(114,p 0x1b6db6db54a39899e68c310d),(113,p 0x1b6db6d754a39899e68c310d),(228,p 0x1b6db6d754939889e68c310d),(454,p 0x1b6db5d54c939879a4883109),(227,p 0x1b6db55344839879a4883107),(228,p 0x1b6d54d34473986923863107),(1136,p 0x18c605)] ?_
  decide +kernel

theorem step151 : Forces 14 118 4 [0,1,0,0,0,0,3,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(575,p 0x1b6db6d529072699e58a310b),(230,p 0x1b6db5d525072279a5883109),(344,p 0x1b6db5532507227964883109),(115,p 0x1b6db5532507227964883107),(115,p 0x1b6d75532507227964883107),(403,p 0x1ac605),(3218,p 0x3)] ?_
  decide +kernel

theorem step152 : Forces 14 118 4 [0,1,0,0,0,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x1b6db5cb4a09a689a58a3109),(2,p 0x18c605)] ?_
  decide +kernel

theorem step153 : Forces 14 118 4 [0,1,0,0,0,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 10000 [(377,p 0x1b6db35492eaa699e68c310b),(189,p 0x1b6db35492eaa689e58a310b),(189,p 0x1b6db35492a9a679a58a3109),(188,p 0x1b6db31492a9a679a4883109),(189,p 0x1b6d529492699e6964883107),(189,p 0x6db294a2689e6923863107),(1132,p 0x18c605)] ?_
  decide +kernel

theorem step154 : Forces 14 118 4 [0,1,0,0,0,0,0,0,0,3,0,0,2] [] Required := by
  refine priced 10002 [(9,p 0x1b6cd5a8db6baaa9e68c310d),(32,p 0x1b6cd5a8db2baaa9e68c310d),(21,p 0x1b6cd5a8db2baaa9e68c310b),(9,p 0x1b6cd5a8db2aaa89e68c310b),(22,p 0x1b6cd5a8daeaaa89e68c310b),(9,p 0x1b6cd5a8daeaa689e68c310b),(459,p 0x1b6cd5a8daeaa689e68a310b),(22,p 0x1b6cd5a8daaaa689e68a310b),(9,p 0x1b6cd5a8daaaa689a68a310b),(70,p 0x1b6cd5a8baaaa289a58a310b),(168,p 0x1b6cd5a8aaa9a279a4883109),(69,p 0x1b6cd5a8aaa9a27964883109),(343,p 0x1b6cd5a8aaa8a27964883107),(57,p 0x1ac61544f3c62943863107),(585,p 0x1ac605)] ?_
  decide +kernel

theorem step155 : Forces 14 118 4 [0,1,0,0,0,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0x1b358b36daeaa689e68a310b),(62,p 0x1b358b36baa9a289e58a310b),(27,p 0x1b358b36baa9a279a58a310b),(418,p 0x1b358b36baa9a279a4883109),(27,p 0x1b358b36ba699e79a4883109),(10,p 0x1b358b329a689e69a3863107),(99,p 0x1b358b2e9a689e6963863107),(275,p 0x1b358b2a9a689e6923863107),(10,p 0x1b358b2a9a689a6923863107),(79,p 0x1b358b2a9a689a6923863105),(10,p 0x1b358b2a9a289a5923863105),(179,p 0x6cd62c9a279a5884205)] ?_
  decide +kernel

theorem step448 : Forces 14 118 5 [0,1,0,0,0,0,0,0,0,0,0,3,2] [4] Required := by
  refine priced 58 [(4,p 0xdb6daeaa689e68a310b),(2,p 0xdb6aaa9a279a4883109),(2,p 0xdaa9a689e6923863107),(3,p 0x5),(18,p 0x3)] ?_
  decide +kernel

theorem step449 : Forces 14 118 5 [4,1,0,0,0,0,0,0,0,0,0,3,2] [] Required := by
  refine collision 0 2 11 13 5 ?_
  decide +kernel

theorem step450 : Forces 14 118 5 [0,1,4,0,0,0,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 11 13 5 ?_
  decide +kernel

theorem step451 : Forces 14 118 5 [0,1,0,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6d755344729068a310b),(2,p 0x6db5554d13c62904883109),(2,p 0x1b5534d13c62943863107),(3,p 0x5),(18,p 0x3)] ?_
  decide +kernel

theorem step452 : Forces 14 118 5 [0,1,0,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6d755320c51e68a310b),(2,p 0x6db5554d11cc51a4883109),(2,p 0x6d54d344f18c5123863107),(3,p 0x5),(18,p 0x3)] ?_
  decide +kernel

theorem step453 : Forces 14 118 5 [0,1,0,0,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6d754939889e68a310b),(2,p 0x6db5554c839879a4883109),(2,p 0x6d54d34473986923863107),(3,p 0x5),(18,p 0x3)] ?_
  decide +kernel

theorem step454 : Forces 14 118 5 [0,1,0,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6d729072689e68a310b),(2,p 0x6db55525072279a4883109),(2,p 0x6d54d321071e6923863107),(3,p 0x5),(18,p 0x3)] ?_
  decide +kernel

theorem step455 : Forces 14 118 5 [0,1,0,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0aa689e68a310b),(2,p 0x6db54a4a09a279a4883109),(2,p 0x6d54c94a089e6923863107),(3,p 0x5),(18,p 0x3)] ?_
  decide +kernel

theorem step456 : Forces 14 118 5 [0,1,0,0,0,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492eaa689e68a310b),(2,p 0x6db29492a9a279a4883109),(2,p 0x1b294a2689e6923863107),(3,p 0x5),(18,p 0x3)] ?_
  decide +kernel

theorem step457 : Forces 14 118 5 [0,1,0,0,0,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daeaa689e68a310b),(2,p 0x6cd5a8aaa9a279a4883109),(2,p 0xd5ac9a689e6923863107),(3,p 0x5),(18,p 0x3)] ?_
  decide +kernel

theorem step458 : Forces 14 118 5 [0,1,0,0,0,0,0,0,0,0,4,3,2] [] Required := by
  refine priced 58 [(4,p 0x36daeaa689e68a310b),(2,p 0x36aaa9a279a4883109),(2,p 0x2a9a689e6923863107),(3,p 0x5),(18,p 0x3)] ?_
  decide +kernel

theorem step156 : Forces 14 118 4 [0,1,0,0,0,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step449⟩, True.intro⟩, step450⟩, step451⟩, step452⟩, step453⟩, step454⟩, step455⟩, step456⟩, step457⟩, step458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4 : Forces 14 118 2 [0,0,1,0,0,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 10002 [(230,p 0xdb6db6db6aaa99e390634d),(345,p 0xdb6db6daaaa689a31062cb),(14,p 0xdb6db6aaaaa289629062cb),(101,p 0xdb6db6aaa9a27962906249),(230,p 0xdb6db6aa69a27962906249),(100,p 0xdb6db2aa69a26962906249),(259,p 0xdb6daeaa689e69221061c7),(115,p 0x36db6aa69a279a21081c7),(186,p 0xdb6baa9a279a294a1c7),(503,p 0xd98c603),(2917,p 0x1ad683)] ?_
  decide +kernel

theorem step5 : Forces 14 118 2 [0,0,0,1,0,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(19,p 0xdb6db6db6aa6992520f34d),(651,p 0xdb6db6daeaa688e520d2cb),(10,p 0xdb6db6daa9a678e520b249),(19,p 0xdb6db6aaa9a678c5209249),(340,p 0xdb6db6aaa9a278c5209249),(9,p 0xdb6db6aa69a278c5209249),(142,p 0xdb6dae9a69a268c5209249),(19,p 0xdb6daa9a69a258a5209249),(113,p 0x6db356b2689e318c145),(571,p 0x366b18145),(3107,p 0x1ad683)] ?_
  decide +kernel

theorem step6 : Forces 14 118 2 [0,0,0,0,1,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(135,p 0xdb6db6db2aa6498a3cd34b),(541,p 0xdb6db6daeaa6418a3cd2cb),(157,p 0xdb6db6baa9a2418a34b2cb),(45,p 0xdb6db6aaa9a2418a2cb1c7),(90,p 0xdb6db6aa69a2418a2cb1c7),(91,p 0xdb6db2aa689e398a2c71c7),(45,p 0xdb6daa9a689e318a2c71c7),(157,p 0xdb6daa9a689e318a2471c7),(45,p 0xdb6daa9a689a318a2471c7),(1262,p 0x366318143),(45,p 0x6b5a143),(3108,p 0x1ad683)] ?_
  decide +kernel

theorem step7 : Forces 14 118 2 [0,0,0,0,0,1,0,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(65,p 0xdb6db6db6a94731344f34d),(97,p 0xdb6db6db6a94731344d34d),(97,p 0xdb6db6db6a9473133cd34d),(65,p 0xdb6db6daea9473133cd34d),(97,p 0xdb6db6daa99273113cd34d),(420,p 0xdb6db6baa992730f349249),(195,p 0xdb6db6aaa990730f349249),(64,p 0xdb6db6aa6890730f349247),(292,p 0xdb6daa9a278e730d2471c7),(614,p 0x366318143),(259,p 0xd98c603),(3075,p 0x1ad683)] ?_
  decide +kernel

theorem step8 : Forces 14 118 2 [0,0,0,0,0,0,1,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(575,p 0xdb6db6daa520e4d33cb2cb),(230,p 0xdb6db6baa4a0e44f34b249),(344,p 0xdb6db6aa64a0e44f2c9249),(115,p 0xdb6db6aa64a0e44f2c9247),(115,p 0xdb6daeaa64a0e44f2c9247),(403,p 0x366b18145),(3218,p 0x1ad683)] ?_
  decide +kernel

end Pure14L118
