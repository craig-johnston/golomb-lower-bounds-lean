import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30479 : Forces 14 118 11 [1,3,0,0,0,6,8,0,0,5,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step30480 : Forces 14 118 11 [1,3,10,0,0,6,8,0,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step56356 : Forces 14 118 12 [1,3,0,10,0,6,8,0,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step56357 : Forces 14 118 12 [1,3,11,10,0,6,8,0,0,5,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step56358 : Forces 14 118 12 [1,3,0,10,11,6,8,0,0,5,0,7,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46d72907148308414420834618830c2),(370,p 0x1b356a36a948389418420a2c518828c2),(371,p 0x1b356a2ea928388418420a24418820c2),(185,p 0xd9ab5174c841c420c24418820c2)] ?_
  decide +kernel

theorem step96824 : Forces 14 118 13 [1,3,0,10,0,6,8,11,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step96825 : Forces 14 118 13 [1,3,12,10,0,6,8,11,0,5,0,7,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step96826 : Forces 14 118 13 [1,3,0,10,12,6,8,11,0,5,0,7,2] [] Required := by
  refine priced 9997 [(167,p 0xd9ab51b352816938a4984a4a34618830c2),(166,p 0xd9ab51b312814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step96827 : Forces 14 118 13 [1,3,0,10,0,6,8,11,12,5,0,7,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x366ad42d691e314824418820c2),(1,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step96828 : Forces 14 118 13 [1,3,0,10,0,6,8,11,0,5,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step56359 : Forces 14 118 12 [1,3,0,10,0,6,8,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96825⟩, True.intro⟩, step96826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96827⟩, True.intro⟩, step96828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56360 : Forces 14 118 12 [1,3,0,10,0,6,8,0,11,5,0,7,2] [] Required := by
  refine priced 34 [(1,p 0x366ad435692e520e290622394834618830c2),(1,p 0x366ad435692e520e290622394834518828c2),(2,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step56361 : Forces 14 118 12 [1,3,0,10,0,6,8,0,0,5,11,7,2] [] Required := by
  refine priced 10001 [(323,p 0xdaa4a0e21062239482c418820c2),(322,p 0xdaa4a0e21061e394824418820c2),(645,p 0xbaa420e21061e394824418820c2),(323,p 0xbaa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step30481 : Forces 14 118 11 [1,3,0,10,0,6,8,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56357⟩, True.intro⟩, step56358⟩, True.intro⟩, True.intro⟩, step56359⟩, step56360⟩, True.intro⟩, step56361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56362 : Forces 14 118 12 [1,3,0,0,10,6,8,0,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step56363 : Forces 14 118 12 [1,3,11,0,10,6,8,0,0,5,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step56364 : Forces 14 118 12 [1,3,0,11,10,6,8,0,0,5,0,7,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46d72907148308414420834618830c2),(370,p 0x1b356a36a948389418420a2c518828c2),(371,p 0x1b356a2ea928388418420a24418820c2),(185,p 0xd9ab5174c841c420c24418820c2)] ?_
  decide +kernel

theorem step96829 : Forces 14 118 13 [1,3,0,0,10,6,8,11,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step96830 : Forces 14 118 13 [1,3,12,0,10,6,8,11,0,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step96831 : Forces 14 118 13 [1,3,0,12,10,6,8,11,0,5,0,7,2] [] Required := by
  refine priced 9997 [(167,p 0xd9ab51b352816938a4984a4a34618830c2),(166,p 0xd9ab51b312814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step96832 : Forces 14 118 13 [1,3,0,0,10,6,8,11,12,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step96833 : Forces 14 118 13 [1,3,0,0,10,6,8,11,0,5,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step56365 : Forces 14 118 12 [1,3,0,0,10,6,8,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96830⟩, step96831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96832⟩, True.intro⟩, step96833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56366 : Forces 14 118 12 [1,3,0,0,10,6,8,0,11,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step56367 : Forces 14 118 12 [1,3,0,0,10,6,8,0,0,5,11,7,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step30482 : Forces 14 118 11 [1,3,0,0,10,6,8,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56363⟩, step56364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56365⟩, step56366⟩, True.intro⟩, step56367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56368 : Forces 14 118 12 [1,3,0,0,0,6,8,10,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step56369 : Forces 14 118 12 [1,3,11,0,0,6,8,10,0,5,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step56370 : Forces 14 118 12 [1,3,0,11,0,6,8,10,0,5,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step96834 : Forces 14 118 13 [1,3,0,0,11,6,8,10,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138406 : Forces 14 118 14 [1,3,12,0,11,6,8,10,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138407 : Forces 14 118 14 [1,3,12,13,11,6,8,10,0,5,0,7,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step138408 : Forces 14 118 14 [1,3,12,0,11,6,8,10,13,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138409 : Forces 14 118 14 [1,3,12,0,11,6,8,10,0,5,13,7,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step96835 : Forces 14 118 13 [1,3,12,0,11,6,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138408⟩, True.intro⟩, step138409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96836 : Forces 14 118 13 [1,3,0,12,11,6,8,10,0,5,0,7,2] [] Required := by
  refine priced 9997 [(167,p 0xd9ab51b352816938a4984a4a34618830c2),(166,p 0xd9ab51b312814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step96837 : Forces 14 118 13 [1,3,0,0,11,6,8,10,12,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step96838 : Forces 14 118 13 [1,3,0,0,11,6,8,10,0,5,12,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step56371 : Forces 14 118 12 [1,3,0,0,11,6,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96835⟩, step96836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96837⟩, True.intro⟩, step96838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56372 : Forces 14 118 12 [1,3,0,0,0,6,8,10,11,5,0,7,2] [] Required := by
  refine priced 10002 [(9,p 0x1b356a1ab48d5a05ace54f34618830c2),(32,p 0x1b356a1ab48c5a05ace54f34618830c2),(21,p 0x1b356a1ab48c5a05ace54f34618828c2),(9,p 0xd9ab50d5a462d044f34618828c2),(31,p 0xd9ab50d5a45ad044f34618828c2),(459,p 0xd9ab50d5a45ad044f34518828c2),(22,p 0x6cd5a86ad244f34518828c2),(9,p 0x6cd5a86ad244d34518828c2),(70,p 0x6cd5a85ad244d2c518828c2),(168,p 0x366ad43cd24418820c2),(69,p 0x366ad43cb24418820c2),(343,p 0x366ad43cb24418818c2),(57,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step56373 : Forces 14 118 12 [1,3,0,0,0,6,8,10,0,5,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step30483 : Forces 14 118 11 [1,3,0,0,0,6,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56369⟩, step56370⟩, step56371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56372⟩, True.intro⟩, step56373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56374 : Forces 14 118 12 [1,3,0,0,0,6,8,0,10,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step56375 : Forces 14 118 12 [1,3,11,0,0,6,8,0,10,5,0,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step56376 : Forces 14 118 12 [1,3,0,11,0,6,8,0,10,5,0,7,2] [] Required := by
  refine priced 34 [(1,p 0x366ad435692e520e290622394834618830c2),(1,p 0x366ad435692e520e290622394834518828c2),(2,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step96839 : Forces 14 118 13 [1,3,0,0,11,6,8,0,10,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step96840 : Forces 14 118 13 [1,3,12,0,11,6,8,0,10,5,0,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step96841 : Forces 14 118 13 [1,3,0,12,11,6,8,0,10,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96842 : Forces 14 118 13 [1,3,0,0,11,6,8,12,10,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step96843 : Forces 14 118 13 [1,3,0,0,11,6,8,0,10,5,12,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step56377 : Forces 14 118 12 [1,3,0,0,11,6,8,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step96839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96840⟩, step96841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96842⟩, True.intro⟩, True.intro⟩, step96843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56378 : Forces 14 118 12 [1,3,0,0,0,6,8,11,10,5,0,7,2] [] Required := by
  refine priced 10002 [(9,p 0x1b356a1ab48d5a05ace54f34618830c2),(32,p 0x1b356a1ab48c5a05ace54f34618830c2),(21,p 0x1b356a1ab48c5a05ace54f34618828c2),(9,p 0xd9ab50d5a462d044f34618828c2),(31,p 0xd9ab50d5a45ad044f34618828c2),(459,p 0xd9ab50d5a45ad044f34518828c2),(22,p 0x6cd5a86ad244f34518828c2),(9,p 0x6cd5a86ad244d34518828c2),(70,p 0x6cd5a85ad244d2c518828c2),(168,p 0x366ad43cd24418820c2),(69,p 0x366ad43cb24418820c2),(343,p 0x366ad43cb24418818c2),(57,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step56379 : Forces 14 118 12 [1,3,0,0,0,6,8,0,10,5,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step30484 : Forces 14 118 11 [1,3,0,0,0,6,8,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step56374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56375⟩, step56376⟩, step56377⟩, True.intro⟩, True.intro⟩, step56378⟩, True.intro⟩, True.intro⟩, step56379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30485 : Forces 14 118 11 [1,3,0,0,0,6,8,0,0,5,10,7,2] [] Required := by
  refine priced 10002 [(476,p 0x1b54a41c4a0c44f24418820c2),(476,p 0x174c941c420c3cf24418820c2),(477,p 0x174c841c420c3cb24418820c2),(476,p 0x1544841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step16513 : Forces 14 118 10 [1,3,0,0,0,6,8,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step30479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30480⟩, step30481⟩, step30482⟩, True.intro⟩, True.intro⟩, step30483⟩, step30484⟩, True.intro⟩, step30485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8027 : Forces 14 118 9 [1,3,0,0,0,6,8,0,0,5,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16513
  decide +kernel

theorem step30486 : Forces 14 118 11 [1,3,0,0,0,6,0,8,0,5,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step56380 : Forces 14 118 12 [1,3,10,0,0,6,0,8,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step56381 : Forces 14 118 12 [1,3,10,11,0,6,0,8,0,5,0,7,2] [] Required := by
  refine priced 10001 [(270,p 0x366ad46cb4a0a9473111ca40c51862883142),(271,p 0x366ad454a4a0990730f18a40a51852882942),(135,p 0xd9ab51529282241cc3462902946),(1216,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step96844 : Forces 14 118 13 [1,3,10,0,11,6,0,8,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step96845 : Forces 14 118 13 [1,3,10,12,11,6,0,8,0,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step175069 : Forces 14 118 16 [1,3,10,0,11,6,12,8,0,5,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175070 : Forces 14 118 16 [1,3,10,15,11,6,12,8,0,5,0,7,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step175071 : Forces 14 118 16 [1,3,10,0,11,6,12,8,15,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step175072 : Forces 14 118 16 [1,3,10,0,11,6,12,8,0,5,15,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step164385 : Forces 14 118 15 [1,3,10,0,11,6,12,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step175069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175071⟩, True.intro⟩, step175072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138410 : Forces 14 118 14 [1,3,10,0,11,6,12,8,0,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step164385
  decide +kernel

theorem step96846 : Forces 14 118 13 [1,3,10,0,11,6,12,8,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step138410
  decide +kernel

theorem step96847 : Forces 14 118 13 [1,3,10,0,11,6,0,8,12,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step96848 : Forces 14 118 13 [1,3,10,0,11,6,0,8,0,5,12,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step56382 : Forces 14 118 12 [1,3,10,0,11,6,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96845⟩, True.intro⟩, True.intro⟩, step96846⟩, True.intro⟩, step96847⟩, True.intro⟩, step96848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96849 : Forces 14 118 13 [1,3,10,0,0,6,11,8,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step96850 : Forces 14 118 13 [1,3,10,12,0,6,11,8,0,5,0,7,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step175073 : Forces 14 118 16 [1,3,10,0,12,6,11,8,0,5,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175074 : Forces 14 118 16 [1,3,10,15,12,6,11,8,0,5,0,7,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step181672 : Forces 14 118 17 [1,3,10,0,12,6,11,8,15,5,0,7,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181673 : Forces 14 118 17 [1,3,10,16,12,6,11,8,15,5,0,7,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step181674 : Forces 14 118 17 [1,3,10,0,12,6,11,8,15,5,16,7,2] [] Required := by
  refine collision 5 8 10 13 25 ?_
  decide +kernel

theorem step175075 : Forces 14 118 16 [1,3,10,0,12,6,11,8,15,5,0,7,2] [] Required := by
  refine splitGap ?_ step181672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175076 : Forces 14 118 16 [1,3,10,0,12,6,11,8,0,5,15,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step164386 : Forces 14 118 15 [1,3,10,0,12,6,11,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step175073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175075⟩, True.intro⟩, step175076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138411 : Forces 14 118 14 [1,3,10,0,12,6,11,8,0,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step164386
  decide +kernel

theorem step96851 : Forces 14 118 13 [1,3,10,0,12,6,11,8,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step138411
  decide +kernel

theorem step96852 : Forces 14 118 13 [1,3,10,0,0,6,11,8,12,5,0,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step96853 : Forces 14 118 13 [1,3,10,0,0,6,11,8,0,5,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step56383 : Forces 14 118 12 [1,3,10,0,0,6,11,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96850⟩, step96851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96852⟩, True.intro⟩, step96853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56384 : Forces 14 118 12 [1,3,10,0,0,6,0,8,11,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b41528e62268c41852082902)] ?_
  decide +kernel

theorem step56385 : Forces 14 118 12 [1,3,10,0,0,6,0,8,0,5,11,7,2] [] Required := by
  refine priced 10000 [(690,p 0xb96941320e61e68841842082102),(344,p 0xa94941320e61e68841842082102),(690,p 0xa94941120e61a58841842082102),(345,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step30487 : Forces 14 118 11 [1,3,10,0,0,6,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56381⟩, step56382⟩, True.intro⟩, step56383⟩, True.intro⟩, step56384⟩, True.intro⟩, step56385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30488 : Forces 14 118 11 [1,3,0,10,0,6,0,8,0,5,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step56386 : Forces 14 118 12 [1,3,0,0,10,6,0,8,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step96854 : Forces 14 118 13 [1,3,11,0,10,6,0,8,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step96855 : Forces 14 118 13 [1,3,11,12,10,6,0,8,0,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step138412 : Forces 14 118 14 [1,3,11,0,10,6,12,8,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138413 : Forces 14 118 14 [1,3,11,13,10,6,12,8,0,5,0,7,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step138414 : Forces 14 118 14 [1,3,11,0,10,6,12,8,13,5,0,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138415 : Forces 14 118 14 [1,3,11,0,10,6,12,8,0,5,13,7,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step96856 : Forces 14 118 13 [1,3,11,0,10,6,12,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138414⟩, True.intro⟩, step138415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96857 : Forces 14 118 13 [1,3,11,0,10,6,0,8,12,5,0,7,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939478c41862083102),(277,p 0x1b356a1ab48d5a0a94730839468c41852082902),(556,p 0x39ce)] ?_
  decide +kernel

theorem step96858 : Forces 14 118 13 [1,3,11,0,10,6,0,8,0,5,12,7,2] [] Required := by
  refine priced 11 [(2,p 0x2a525044839858841842082102),(1,p 0x2a4a504473982108)] ?_
  decide +kernel

theorem step56387 : Forces 14 118 12 [1,3,11,0,10,6,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96855⟩, True.intro⟩, True.intro⟩, step96856⟩, True.intro⟩, step96857⟩, True.intro⟩, step96858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56388 : Forces 14 118 12 [1,3,0,11,10,6,0,8,0,5,0,7,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad46cd4a0a94730839441c834618830c2),(333,p 0x1b356a2a52504c839841ca24418820c2),(334,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step96859 : Forces 14 118 13 [1,3,0,0,10,6,11,8,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step96860 : Forces 14 118 13 [1,3,12,0,10,6,11,8,0,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step96861 : Forces 14 118 13 [1,3,0,12,10,6,11,8,0,5,0,7,2] [] Required := by
  refine priced 9997 [(167,p 0xd9ab51b352816938a4984a4a34618830c2),(166,p 0xd9ab51b312814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step96862 : Forces 14 118 13 [1,3,0,0,10,6,11,8,12,5,0,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step96863 : Forces 14 118 13 [1,3,0,0,10,6,11,8,0,5,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step56389 : Forces 14 118 12 [1,3,0,0,10,6,11,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96860⟩, step96861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96862⟩, True.intro⟩, step96863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56390 : Forces 14 118 12 [1,3,0,0,10,6,0,8,11,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step56391 : Forces 14 118 12 [1,3,0,0,10,6,0,8,0,5,11,7,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step30489 : Forces 14 118 11 [1,3,0,0,10,6,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56387⟩, step56388⟩, True.intro⟩, True.intro⟩, step56389⟩, True.intro⟩, step56390⟩, True.intro⟩, step56391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56392 : Forces 14 118 12 [1,3,0,0,0,6,10,8,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step96864 : Forces 14 118 13 [1,3,11,0,0,6,10,8,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step96865 : Forces 14 118 13 [1,3,11,12,0,6,10,8,0,5,0,7,2] [] Required := by
  refine priced 10002 [(357,p 0x1b356a365a5029271493111ca40c51862883142),(179,p 0x366ad454a4a0524e25261e3148),(893,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step96866 : Forces 14 118 13 [1,3,11,0,12,6,10,8,0,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step96867 : Forces 14 118 13 [1,3,11,0,0,6,10,8,12,5,0,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a1e68841842082102),(1428,p 0x2d6b1a2108)] ?_
  decide +kernel

theorem step96868 : Forces 14 118 13 [1,3,11,0,0,6,10,8,0,5,12,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step56393 : Forces 14 118 12 [1,3,11,0,0,6,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96865⟩, step96866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96867⟩, True.intro⟩, step96868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96869 : Forces 14 118 13 [1,3,0,11,0,6,10,8,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step96870 : Forces 14 118 13 [1,3,12,11,0,6,10,8,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step96871 : Forces 14 118 13 [1,3,0,11,12,6,10,8,0,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step96872 : Forces 14 118 13 [1,3,0,11,0,6,10,8,12,5,0,7,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x366ad42d691e314824418820c2),(1,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step96873 : Forces 14 118 13 [1,3,0,11,0,6,10,8,0,5,12,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step56394 : Forces 14 118 12 [1,3,0,11,0,6,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96870⟩, True.intro⟩, step96871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96872⟩, True.intro⟩, step96873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96874 : Forces 14 118 13 [1,3,0,0,11,6,10,8,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step96875 : Forces 14 118 13 [1,3,12,0,11,6,10,8,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step96876 : Forces 14 118 13 [1,3,0,12,11,6,10,8,0,5,0,7,2] [] Required := by
  refine priced 9997 [(167,p 0xd9ab51b352816938a4984a4a34618830c2),(166,p 0xd9ab51b312814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step96877 : Forces 14 118 13 [1,3,0,0,11,6,10,8,12,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step96878 : Forces 14 118 13 [1,3,0,0,11,6,10,8,0,5,12,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step56395 : Forces 14 118 12 [1,3,0,0,11,6,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96875⟩, step96876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96877⟩, True.intro⟩, step96878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56396 : Forces 14 118 12 [1,3,0,0,0,6,10,8,11,5,0,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step56397 : Forces 14 118 12 [1,3,0,0,0,6,10,8,0,5,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step30490 : Forces 14 118 11 [1,3,0,0,0,6,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56393⟩, step56394⟩, step56395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56396⟩, True.intro⟩, step56397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30491 : Forces 14 118 11 [1,3,0,0,0,6,0,8,10,5,0,7,2] [] Required := by
  refine priced 10003 [(430,p 0x6cd5a86ad235682e51cc4cf34618830c2),(323,p 0x6cd5a86ad231682a51cc44d34518828c2),(215,p 0x1b2d6a2641cc34b24418820c2),(107,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step30492 : Forces 14 118 11 [1,3,0,0,0,6,0,8,0,5,10,7,2] [] Required := by
  refine priced 9998 [(161,p 0x1b35282e51cc4d134618830c2),(968,p 0x1729282241cc3cd24418820c2),(323,p 0x1529282241cc3cd24318818c2),(322,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step16514 : Forces 14 118 10 [1,3,0,0,0,6,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step30486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30487⟩, step30488⟩, step30489⟩, True.intro⟩, step30490⟩, True.intro⟩, step30491⟩, True.intro⟩, step30492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8028 : Forces 14 118 9 [1,3,0,0,0,6,0,8,0,5,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16514
  decide +kernel

theorem step8029 : Forces 14 118 9 [1,3,0,0,0,6,0,0,8,5,0,7,2] [] Required := by
  refine priced 10004 [(313,p 0xd9ab50d5a4caa51cc44f34618830c2),(312,p 0xd9ab50d5a4baa51cc44f34518828c2),(313,p 0xd9ab50d5a4aaa49cc3cd2c418820c2),(312,p 0x5cb5a889e39cc3491c318818c2)] ?_
  decide +kernel

theorem step8030 : Forces 14 118 9 [1,3,0,0,0,6,0,0,0,5,8,7,2] [] Required := by
  refine priced 10002 [(238,p 0x36aa241cc44d24418820c2),(238,p 0x2eaa241cc44d24418820c2),(953,p 0x2eaa241cc3cd24418820c2),(476,p 0x2eaa241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step3381 : Forces 14 118 8 [1,3,0,0,0,0,6,0,0,5,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db356a36b94839344f34518828c2),(2,p 0x6db356a2aa9283913cd24418820c2),(2,p 0x1b356b26990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3382 : Forces 14 118 8 [1,3,7,0,0,0,6,0,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x36d9ab51754a41c8a268a41852082902),(1,p 0x36d9ab51754941c89e58a41842082102),(1,p 0x365ad65484207962108),(1,p 0xd96b59321081e294a)] ?_
  decide +kernel

theorem step3383 : Forces 14 118 8 [1,3,0,7,0,0,6,0,0,5,0,0,2] [] Required := by
  refine priced 10001 [(122,p 0x36d9ab51b5ca41c9a239482c518828c2),(122,p 0x36d9ab5195ca41c9a239482c518828c2),(122,p 0x36d9ab51954a41c9a239482c518828c2),(244,p 0x36d9ab51754a41c99e39482c418820c2),(122,p 0x36d9ab51754a41c89e39482c418820c2),(488,p 0x36d9ab51754941c89e39482c418820c2),(121,p 0x36d9ab51554941c89a294824418820c2)] ?_
  decide +kernel

theorem step8031 : Forces 14 118 9 [1,3,0,0,7,0,6,0,0,5,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b5ca41c990628f34518828c2),(2,p 0x36d9ab51554941c88e628d24418820c2),(2,p 0xd9ab5934c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8032 : Forces 14 118 9 [1,3,8,0,7,0,6,0,0,5,0,0,2] [] Required := by
  refine priced 10003 [(395,p 0x1b6cd5a8daa520e44831478a41852082902),(658,p 0x1b6cd5a8baa520e44831468a41852082902),(131,p 0x1b6cb5a8aa2420e3c73142108),(132,p 0xdae5ad455121071e318a),(263,p 0x365ad6548420398c),(789,p 0x365ad64c8420318c)] ?_
  decide +kernel

theorem step8033 : Forces 14 118 9 [1,3,0,8,7,0,6,0,0,5,0,0,2] [] Required := by
  refine priced 10000 [(167,p 0x1b6cd5a8dae520e4c8314418834518828c2),(666,p 0x1b6cd5a8dae520e4c8314398834518828c2),(167,p 0x1b6cd5a8aaa4a0e448314398834518828c2)] ?_
  decide +kernel

theorem step8034 : Forces 14 118 9 [1,3,0,0,7,8,6,0,0,5,0,0,2] [] Required := by
  refine priced 10000 [(476,p 0x1b6cd5a8db65a0e29061482913c718838c2),(953,p 0x6db2d6a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step8035 : Forces 14 118 9 [1,3,0,0,7,0,6,8,0,5,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step8036 : Forces 14 118 9 [1,3,0,0,7,0,6,0,8,5,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd5a86ad25ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step8037 : Forces 14 118 9 [1,3,0,0,7,0,6,0,0,5,8,0,2] [] Required := by
  refine priced 10002 [(204,p 0x1b358b1ac51b5ca41c990628f34518828c2),(510,p 0x1b358b1ac51b5ca41c890628f2c518828c2),(306,p 0x1b358b1ac51754941c890628b2c418820c2),(409,p 0x1b358b1ac51544841c88e628b1c318818c2)] ?_
  decide +kernel

theorem step16515 : Forces 14 118 10 [1,3,0,0,7,0,6,0,0,5,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step56398 : Forces 14 118 12 [1,3,9,0,7,0,6,0,0,5,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step56399 : Forces 14 118 12 [1,3,9,11,7,0,6,0,0,5,0,8,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step56400 : Forces 14 118 12 [1,3,9,0,7,11,6,0,0,5,0,8,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad46d5290710830841478a41852082902),(454,p 0x366ad45d5290710830841468a41852082902),(1364,p 0xb96b51544841c2108)] ?_
  decide +kernel

theorem step56401 : Forces 14 118 12 [1,3,9,0,7,0,6,11,0,5,0,8,2] [] Required := by
  refine priced 9999 [(667,p 0x366ad45ca4a0524e44831468a41852082902),(666,p 0x366ad45ca4a0524e44831458a41842082102),(667,p 0x16b5894a4318c),(667,p 0x318c)] ?_
  decide +kernel

theorem step56402 : Forces 14 118 12 [1,3,9,0,7,0,6,0,11,5,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x366ad435692e520e4c831478c41852082902),(1,p 0x16b588420318c)] ?_
  decide +kernel

theorem step56403 : Forces 14 118 12 [1,3,9,0,7,0,6,0,0,5,11,8,2] [] Required := by
  refine priced 10000 [(714,p 0xdae520e44831458a41852082902),(1429,p 0x2a890838f1cc5162106)] ?_
  decide +kernel

theorem step30493 : Forces 14 118 11 [1,3,9,0,7,0,6,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step56398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56399⟩, True.intro⟩, step56400⟩, True.intro⟩, step56401⟩, step56402⟩, True.intro⟩, step56403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16516 : Forces 14 118 10 [1,3,9,0,7,0,6,0,0,5,0,8,2] [] Required := by
  refine advance 11 13 ?_ step30493
  decide +kernel

theorem step16517 : Forces 14 118 10 [1,3,0,9,7,0,6,0,0,5,0,8,2] [] Required := by
  refine priced 10000 [(847,p 0x6cd5a8dae520e4c8314398834518828c2),(170,p 0x6cd5a8ba6420e44831439882c518828c2),(169,p 0x16b588420318c)] ?_
  decide +kernel

theorem step56404 : Forces 14 118 12 [1,3,0,0,7,9,6,0,0,5,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step56405 : Forces 14 118 12 [1,3,11,0,7,9,6,0,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step56406 : Forces 14 118 12 [1,3,0,11,7,9,6,0,0,5,0,8,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46d72907148308414420834618830c2),(370,p 0x1b356a36a948389418420a2c518828c2),(371,p 0x1b356a2ea928388418420a24418820c2),(185,p 0xd9ab5174c841c420c24418820c2)] ?_
  decide +kernel

theorem step96879 : Forces 14 118 13 [1,3,0,0,7,9,6,11,0,5,0,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step96880 : Forces 14 118 13 [1,3,12,0,7,9,6,11,0,5,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step96881 : Forces 14 118 13 [1,3,0,12,7,9,6,11,0,5,0,8,2] [] Required := by
  refine priced 9998 [(278,p 0x6cd5a8d96940a49c4a4c34618830c2),(555,p 0x6cd5a8d96940a49c4a4c34518828c2),(278,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step96882 : Forces 14 118 13 [1,3,0,0,7,9,6,11,12,5,0,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step96883 : Forces 14 118 13 [1,3,0,0,7,9,6,11,0,5,12,8,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step56407 : Forces 14 118 12 [1,3,0,0,7,9,6,11,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96880⟩, step96881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96882⟩, True.intro⟩, step96883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56408 : Forces 14 118 12 [1,3,0,0,7,9,6,0,11,5,0,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step56409 : Forces 14 118 12 [1,3,0,0,7,9,6,0,0,5,11,8,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step30494 : Forces 14 118 11 [1,3,0,0,7,9,6,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step56404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56405⟩, step56406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56407⟩, step56408⟩, True.intro⟩, step56409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16518 : Forces 14 118 10 [1,3,0,0,7,9,6,0,0,5,0,8,2] [] Required := by
  refine advance 11 13 ?_ step30494
  decide +kernel

theorem step16519 : Forces 14 118 10 [1,3,0,0,7,0,6,9,0,5,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step16520 : Forces 14 118 10 [1,3,0,0,7,0,6,0,9,5,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step16521 : Forces 14 118 10 [1,3,0,0,7,0,6,0,0,5,9,8,2] [] Required := by
  refine priced 10001 [(605,p 0x1b5ca41c990628f2c518828c2),(80,p 0x1754a41c890628f2c518828c2),(81,p 0x1754a41c890628d2c518828c2),(81,p 0x1754941c890628d2c518828c2),(322,p 0x154c841c88e628b24318818c2),(41,p 0x154c841c88e628b1c318818c2),(322,p 0x1544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step8038 : Forces 14 118 9 [1,3,0,0,7,0,6,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step16515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16516⟩, step16517⟩, True.intro⟩, step16518⟩, True.intro⟩, step16519⟩, step16520⟩, True.intro⟩, step16521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3384 : Forces 14 118 8 [1,3,0,0,7,0,6,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step8031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8032⟩, step8033⟩, True.intro⟩, step8034⟩, True.intro⟩, step8035⟩, step8036⟩, True.intro⟩, step8037⟩, step8038⟩, True.intro⟩
  decide +kernel

end Pure14L118
