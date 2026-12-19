import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29029 : Forces 13 101 9 [1,4,0,6,0,7,0,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step29030 : Forces 13 101 9 [1,4,8,6,0,7,0,0,0,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step61691 : Forces 13 101 10 [1,4,0,6,8,7,0,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step61692 : Forces 13 101 10 [1,4,9,6,8,7,0,0,0,2,0,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step61693 : Forces 13 101 10 [1,4,0,6,8,7,9,0,0,2,0,3] [] Required := by
  refine priced 10000 [(294,p 0x3262d46592907148308414420834618830c2),(882,p 0x19316a32a908388418420a2c418820c2),(295,p 0xc98b51544841c18c6),(294,p 0x19316a2a4210)] ?_
  decide +kernel

theorem step61694 : Forces 13 101 10 [1,4,0,6,8,7,0,9,0,2,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step61695 : Forces 13 101 10 [1,4,0,6,8,7,0,0,9,2,0,3] [] Required := by
  refine priced 10003 [(345,p 0x3262d4316932a94730839439c834518828c2),(345,p 0x3262d431692aa90730739439c82c418820c2),(230,p 0x19316a18b49544739839ca2c418820c2),(632,p 0x19316a18b49544739839ca24318818c2)] ?_
  decide +kernel

theorem step61696 : Forces 13 101 10 [1,4,0,6,8,7,0,0,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step29031 : Forces 13 101 9 [1,4,0,6,8,7,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61693⟩, step61694⟩, step61695⟩, True.intro⟩, step61696⟩, True.intro⟩
  decide +kernel

theorem step61697 : Forces 13 101 10 [1,4,0,6,0,7,8,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step61698 : Forces 13 101 10 [1,4,9,6,0,7,8,0,0,2,0,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step61699 : Forces 13 101 10 [1,4,0,6,9,7,8,0,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step114455 : Forces 13 101 11 [1,4,0,6,0,7,8,9,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114456 : Forces 13 101 11 [1,4,10,6,0,7,8,9,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step114457 : Forces 13 101 11 [1,4,0,6,10,7,8,9,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step114458 : Forces 13 101 11 [1,4,0,6,0,7,8,9,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114459 : Forces 13 101 11 [1,4,0,6,0,7,8,9,0,2,10,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step61700 : Forces 13 101 10 [1,4,0,6,0,7,8,9,0,2,0,3] [] Required := by
  refine splitGap ?_ step114455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114456⟩, True.intro⟩, step114457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114458⟩, True.intro⟩, step114459⟩, True.intro⟩
  decide +kernel

theorem step61701 : Forces 13 101 10 [1,4,0,6,0,7,8,0,9,2,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e21061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step114460 : Forces 13 101 11 [1,4,0,6,0,7,8,0,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step114461 : Forces 13 101 11 [1,4,10,6,0,7,8,0,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step114462 : Forces 13 101 11 [1,4,0,6,10,7,8,0,0,2,9,3] [] Required := by
  refine priced 10002 [(1667,p 0x1954841c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step358941 : Forces 13 101 14 [1,4,0,6,0,7,8,10,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step358942 : Forces 13 101 14 [1,4,13,6,0,7,8,10,0,2,9,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step445208 : Forces 13 101 17 [1,4,0,6,13,7,8,10,0,2,9,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445209 : Forces 13 101 17 [1,4,16,6,13,7,8,10,0,2,9,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step445210 : Forces 13 101 17 [1,4,0,6,13,7,8,10,16,2,9,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step434203 : Forces 13 101 16 [1,4,0,6,13,7,8,10,0,2,9,3] [] Required := by
  refine splitGap ?_ step445208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408954 : Forces 13 101 15 [1,4,0,6,13,7,8,10,0,2,9,3] [] Required := by
  refine advance 5 7 ?_ step434203
  decide +kernel

theorem step358943 : Forces 13 101 14 [1,4,0,6,13,7,8,10,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step408954
  decide +kernel

theorem step358944 : Forces 13 101 14 [1,4,0,6,0,7,8,10,13,2,9,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step270422 : Forces 13 101 13 [1,4,0,6,0,7,8,10,0,2,9,3] [] Required := by
  refine splitGap ?_ step358941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358942⟩, True.intro⟩, step358943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182677 : Forces 13 101 12 [1,4,0,6,0,7,8,10,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270422
  decide +kernel

theorem step114463 : Forces 13 101 11 [1,4,0,6,0,7,8,10,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182677
  decide +kernel

theorem step114464 : Forces 13 101 11 [1,4,0,6,0,7,8,0,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61702 : Forces 13 101 10 [1,4,0,6,0,7,8,0,0,2,9,3] [] Required := by
  refine splitGap ?_ step114460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114461⟩, True.intro⟩, step114462⟩, True.intro⟩, True.intro⟩, step114463⟩, step114464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29032 : Forces 13 101 9 [1,4,0,6,0,7,8,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61698⟩, True.intro⟩, step61699⟩, True.intro⟩, True.intro⟩, step61700⟩, step61701⟩, True.intro⟩, step61702⟩, True.intro⟩
  decide +kernel

theorem step61703 : Forces 13 101 10 [1,4,0,6,0,7,0,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step61704 : Forces 13 101 10 [1,4,9,6,0,7,0,8,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step61705 : Forces 13 101 10 [1,4,0,6,9,7,0,8,0,2,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step114465 : Forces 13 101 11 [1,4,0,6,0,7,9,8,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114466 : Forces 13 101 11 [1,4,10,6,0,7,9,8,0,2,0,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step114467 : Forces 13 101 11 [1,4,0,6,10,7,9,8,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step114468 : Forces 13 101 11 [1,4,0,6,0,7,9,8,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step182678 : Forces 13 101 12 [1,4,0,6,0,7,9,8,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step182679 : Forces 13 101 12 [1,4,11,6,0,7,9,8,0,2,10,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step182680 : Forces 13 101 12 [1,4,0,6,11,7,9,8,0,2,10,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step182681 : Forces 13 101 12 [1,4,0,6,0,7,9,8,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114469 : Forces 13 101 11 [1,4,0,6,0,7,9,8,0,2,10,3] [] Required := by
  refine splitGap ?_ step182678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182679⟩, True.intro⟩, step182680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61706 : Forces 13 101 10 [1,4,0,6,0,7,9,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step114465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114466⟩, True.intro⟩, step114467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114468⟩, True.intro⟩, step114469⟩, True.intro⟩
  decide +kernel

theorem step61707 : Forces 13 101 10 [1,4,0,6,0,7,0,8,9,2,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step114470 : Forces 13 101 11 [1,4,0,6,0,7,0,8,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step114471 : Forces 13 101 11 [1,4,10,6,0,7,0,8,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step358945 : Forces 13 101 14 [1,4,0,6,10,7,0,8,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step358946 : Forces 13 101 14 [1,4,13,6,10,7,0,8,0,2,9,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step434204 : Forces 13 101 16 [1,4,0,6,10,7,13,8,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434205 : Forces 13 101 16 [1,4,15,6,10,7,13,8,0,2,9,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step434206 : Forces 13 101 16 [1,4,0,6,10,7,13,8,15,2,9,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step408955 : Forces 13 101 15 [1,4,0,6,10,7,13,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step434204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358947 : Forces 13 101 14 [1,4,0,6,10,7,13,8,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step408955
  decide +kernel

theorem step358948 : Forces 13 101 14 [1,4,0,6,10,7,0,8,13,2,9,3] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step270423 : Forces 13 101 13 [1,4,0,6,10,7,0,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step358945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358947⟩, True.intro⟩, step358948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182682 : Forces 13 101 12 [1,4,0,6,10,7,0,8,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270423
  decide +kernel

theorem step114472 : Forces 13 101 11 [1,4,0,6,10,7,0,8,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182682
  decide +kernel

theorem step358949 : Forces 13 101 14 [1,4,0,6,0,7,10,8,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step358950 : Forces 13 101 14 [1,4,13,6,0,7,10,8,0,2,9,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step434207 : Forces 13 101 16 [1,4,0,6,13,7,10,8,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434208 : Forces 13 101 16 [1,4,15,6,13,7,10,8,0,2,9,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step434209 : Forces 13 101 16 [1,4,0,6,13,7,10,8,15,2,9,3] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step408956 : Forces 13 101 15 [1,4,0,6,13,7,10,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step434207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358951 : Forces 13 101 14 [1,4,0,6,13,7,10,8,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step408956
  decide +kernel

theorem step358952 : Forces 13 101 14 [1,4,0,6,0,7,10,8,13,2,9,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step270424 : Forces 13 101 13 [1,4,0,6,0,7,10,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step358949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358950⟩, True.intro⟩, step358951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182683 : Forces 13 101 12 [1,4,0,6,0,7,10,8,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270424
  decide +kernel

theorem step114473 : Forces 13 101 11 [1,4,0,6,0,7,10,8,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182683
  decide +kernel

theorem step114474 : Forces 13 101 11 [1,4,0,6,0,7,0,8,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61708 : Forces 13 101 10 [1,4,0,6,0,7,0,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step114470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114471⟩, True.intro⟩, step114472⟩, True.intro⟩, step114473⟩, True.intro⟩, step114474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29033 : Forces 13 101 9 [1,4,0,6,0,7,0,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step61703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61704⟩, True.intro⟩, step61705⟩, True.intro⟩, step61706⟩, True.intro⟩, step61707⟩, True.intro⟩, step61708⟩, True.intro⟩
  decide +kernel

theorem step29034 : Forces 13 101 9 [1,4,0,6,0,7,0,0,8,2,0,3] [] Required := by
  refine priced 80 [(5,p 0x64c5a862d265524e61e394834518828c2),(1,p 0x64c5a862d265524e61e394824418820c2),(4,p 0x64c5a862d25531ce61e314824418820c2),(4,p 0x18b58739c294a)] ?_
  decide +kernel

theorem step29035 : Forces 13 101 9 [1,4,0,6,0,7,0,0,0,2,8,3] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step13340 : Forces 13 101 8 [1,4,0,6,0,7,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29030⟩, True.intro⟩, step29031⟩, True.intro⟩, step29032⟩, step29033⟩, step29034⟩, True.intro⟩, step29035⟩, True.intro⟩
  decide +kernel

theorem step29036 : Forces 13 101 9 [1,4,0,6,0,0,7,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step29037 : Forces 13 101 9 [1,4,8,6,0,0,7,0,0,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step61709 : Forces 13 101 10 [1,4,0,6,8,0,7,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step61710 : Forces 13 101 10 [1,4,9,6,8,0,7,0,0,2,0,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step114475 : Forces 13 101 11 [1,4,0,6,8,9,7,0,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step114476 : Forces 13 101 11 [1,4,10,6,8,9,7,0,0,2,0,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step114477 : Forces 13 101 11 [1,4,0,6,8,9,7,10,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step114478 : Forces 13 101 11 [1,4,0,6,8,9,7,0,10,2,0,3] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c420c2c418820c2)] ?_
  decide +kernel

theorem step182684 : Forces 13 101 12 [1,4,0,6,8,9,7,0,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step182685 : Forces 13 101 12 [1,4,11,6,8,9,7,0,0,2,10,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450895 : Forces 13 101 20 [1,4,0,6,8,9,7,11,0,2,10,3] [19] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450896 : Forces 13 101 20 [1,4,19,6,8,9,7,11,0,2,10,3] [] Required := by
  refine collision 0 3 4 7 24 ?_
  decide +kernel

theorem step450897 : Forces 13 101 20 [1,4,0,6,8,9,7,11,19,2,10,3] [] Required := by
  refine collision 3 7 7 9 30 ?_
  decide +kernel

theorem step450536 : Forces 13 101 19 [1,4,0,6,8,9,7,11,0,2,10,3] [] Required := by
  refine splitGap ?_ step450895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449411 : Forces 13 101 18 [1,4,0,6,8,9,7,11,0,2,10,3] [] Required := by
  refine advance 6 8 ?_ step450536
  decide +kernel

theorem step445211 : Forces 13 101 17 [1,4,0,6,8,9,7,11,0,2,10,3] [] Required := by
  refine advance 4 6 ?_ step449411
  decide +kernel

theorem step434210 : Forces 13 101 16 [1,4,0,6,8,9,7,11,0,2,10,3] [] Required := by
  refine advance 5 7 ?_ step445211
  decide +kernel

theorem step408957 : Forces 13 101 15 [1,4,0,6,8,9,7,11,0,2,10,3] [] Required := by
  refine advance 9 12 ?_ step434210
  decide +kernel

theorem step358953 : Forces 13 101 14 [1,4,0,6,8,9,7,11,0,2,10,3] [] Required := by
  refine advance 3 5 ?_ step408957
  decide +kernel

theorem step270425 : Forces 13 101 13 [1,4,0,6,8,9,7,11,0,2,10,3] [] Required := by
  refine advance 10 12 ?_ step358953
  decide +kernel

theorem step182686 : Forces 13 101 12 [1,4,0,6,8,9,7,11,0,2,10,3] [] Required := by
  refine advance 9 11 ?_ step270425
  decide +kernel

theorem step182687 : Forces 13 101 12 [1,4,0,6,8,9,7,0,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114479 : Forces 13 101 11 [1,4,0,6,8,9,7,0,0,2,10,3] [] Required := by
  refine splitGap ?_ step182684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182686⟩, step182687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61711 : Forces 13 101 10 [1,4,0,6,8,9,7,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step114475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114477⟩, step114478⟩, True.intro⟩, step114479⟩, True.intro⟩
  decide +kernel

theorem step61712 : Forces 13 101 10 [1,4,0,6,8,0,7,9,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step61713 : Forces 13 101 10 [1,4,0,6,8,0,7,0,9,2,0,3] [] Required := by
  refine priced 9999 [(317,p 0x3262d4316932520e4c831439882c518828c2),(477,p 0x3262d431692e520e44731439882c518828c2),(317,p 0x3262d431692e4a0e44731439882c518828c2),(476,p 0x3262d421081e318a)] ?_
  decide +kernel

theorem step61714 : Forces 13 101 10 [1,4,0,6,8,0,7,0,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step29038 : Forces 13 101 9 [1,4,0,6,8,0,7,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61710⟩, True.intro⟩, True.intro⟩, step61711⟩, True.intro⟩, step61712⟩, step61713⟩, True.intro⟩, step61714⟩, True.intro⟩
  decide +kernel

theorem step61715 : Forces 13 101 10 [1,4,0,6,0,8,7,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step61716 : Forces 13 101 10 [1,4,9,6,0,8,7,0,0,2,0,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step61717 : Forces 13 101 10 [1,4,0,6,9,8,7,0,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step114480 : Forces 13 101 11 [1,4,0,6,0,8,7,9,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114481 : Forces 13 101 11 [1,4,10,6,0,8,7,9,0,2,0,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step114482 : Forces 13 101 11 [1,4,0,6,10,8,7,9,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step114483 : Forces 13 101 11 [1,4,0,6,0,8,7,9,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114484 : Forces 13 101 11 [1,4,0,6,0,8,7,9,0,2,10,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step61718 : Forces 13 101 10 [1,4,0,6,0,8,7,9,0,2,0,3] [] Required := by
  refine splitGap ?_ step114480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114481⟩, True.intro⟩, step114482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114483⟩, True.intro⟩, step114484⟩, True.intro⟩
  decide +kernel

theorem step61719 : Forces 13 101 10 [1,4,0,6,0,8,7,0,9,2,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e21061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step114485 : Forces 13 101 11 [1,4,0,6,0,8,7,0,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step114486 : Forces 13 101 11 [1,4,10,6,0,8,7,0,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step358954 : Forces 13 101 14 [1,4,0,6,10,8,7,0,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step358955 : Forces 13 101 14 [1,4,13,6,10,8,7,0,0,2,9,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step449412 : Forces 13 101 18 [1,4,0,6,10,8,7,13,0,2,9,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449413 : Forces 13 101 18 [1,4,17,6,10,8,7,13,0,2,9,3] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step449414 : Forces 13 101 18 [1,4,0,6,10,8,7,13,17,2,9,3] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step445212 : Forces 13 101 17 [1,4,0,6,10,8,7,13,0,2,9,3] [] Required := by
  refine splitGap ?_ step449412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434211 : Forces 13 101 16 [1,4,0,6,10,8,7,13,0,2,9,3] [] Required := by
  refine advance 3 5 ?_ step445212
  decide +kernel

theorem step408958 : Forces 13 101 15 [1,4,0,6,10,8,7,13,0,2,9,3] [] Required := by
  refine advance 5 7 ?_ step434211
  decide +kernel

theorem step358956 : Forces 13 101 14 [1,4,0,6,10,8,7,13,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step408958
  decide +kernel

theorem step358957 : Forces 13 101 14 [1,4,0,6,10,8,7,0,13,2,9,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step270426 : Forces 13 101 13 [1,4,0,6,10,8,7,0,0,2,9,3] [] Required := by
  refine splitGap ?_ step358954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358956⟩, step358957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182688 : Forces 13 101 12 [1,4,0,6,10,8,7,0,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270426
  decide +kernel

theorem step114487 : Forces 13 101 11 [1,4,0,6,10,8,7,0,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182688
  decide +kernel

theorem step358958 : Forces 13 101 14 [1,4,0,6,0,8,7,10,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step358959 : Forces 13 101 14 [1,4,13,6,0,8,7,10,0,2,9,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step445213 : Forces 13 101 17 [1,4,0,6,13,8,7,10,0,2,9,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445214 : Forces 13 101 17 [1,4,16,6,13,8,7,10,0,2,9,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step445215 : Forces 13 101 17 [1,4,0,6,13,8,7,10,16,2,9,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step434212 : Forces 13 101 16 [1,4,0,6,13,8,7,10,0,2,9,3] [] Required := by
  refine splitGap ?_ step445213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408959 : Forces 13 101 15 [1,4,0,6,13,8,7,10,0,2,9,3] [] Required := by
  refine advance 5 7 ?_ step434212
  decide +kernel

theorem step358960 : Forces 13 101 14 [1,4,0,6,13,8,7,10,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step408959
  decide +kernel

theorem step358961 : Forces 13 101 14 [1,4,0,6,0,8,7,10,13,2,9,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step270427 : Forces 13 101 13 [1,4,0,6,0,8,7,10,0,2,9,3] [] Required := by
  refine splitGap ?_ step358958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358959⟩, True.intro⟩, step358960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182689 : Forces 13 101 12 [1,4,0,6,0,8,7,10,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270427
  decide +kernel

theorem step114488 : Forces 13 101 11 [1,4,0,6,0,8,7,10,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182689
  decide +kernel

theorem step114489 : Forces 13 101 11 [1,4,0,6,0,8,7,0,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61720 : Forces 13 101 10 [1,4,0,6,0,8,7,0,0,2,9,3] [] Required := by
  refine splitGap ?_ step114485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114486⟩, True.intro⟩, step114487⟩, True.intro⟩, True.intro⟩, step114488⟩, step114489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29039 : Forces 13 101 9 [1,4,0,6,0,8,7,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61716⟩, True.intro⟩, step61717⟩, True.intro⟩, True.intro⟩, step61718⟩, step61719⟩, True.intro⟩, step61720⟩, True.intro⟩
  decide +kernel

theorem step61721 : Forces 13 101 10 [1,4,0,6,0,0,7,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step61722 : Forces 13 101 10 [1,4,9,6,0,0,7,8,0,2,0,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step61723 : Forces 13 101 10 [1,4,0,6,9,0,7,8,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step114490 : Forces 13 101 11 [1,4,0,6,0,9,7,8,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114491 : Forces 13 101 11 [1,4,10,6,0,9,7,8,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step114492 : Forces 13 101 11 [1,4,0,6,10,9,7,8,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step114493 : Forces 13 101 11 [1,4,0,6,0,9,7,8,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114494 : Forces 13 101 11 [1,4,0,6,0,9,7,8,0,2,10,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step61724 : Forces 13 101 10 [1,4,0,6,0,9,7,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step114490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114491⟩, True.intro⟩, step114492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114493⟩, True.intro⟩, step114494⟩, True.intro⟩
  decide +kernel

theorem step61725 : Forces 13 101 10 [1,4,0,6,0,0,7,8,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step114495 : Forces 13 101 11 [1,4,0,6,0,0,7,8,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step114496 : Forces 13 101 11 [1,4,10,6,0,0,7,8,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step358962 : Forces 13 101 14 [1,4,0,6,10,0,7,8,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step358963 : Forces 13 101 14 [1,4,13,6,10,0,7,8,0,2,9,3] [] Required := by
  refine priced 9999 [(588,p 0x64c4a0524e4483143988),(588,p 0x2e52504473143188),(589,p 0x29291e318a)] ?_
  decide +kernel

theorem step449415 : Forces 13 101 18 [1,4,0,6,10,13,7,8,0,2,9,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449416 : Forces 13 101 18 [1,4,17,6,10,13,7,8,0,2,9,3] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step449417 : Forces 13 101 18 [1,4,0,6,10,13,7,8,17,2,9,3] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step445216 : Forces 13 101 17 [1,4,0,6,10,13,7,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step449415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434213 : Forces 13 101 16 [1,4,0,6,10,13,7,8,0,2,9,3] [] Required := by
  refine advance 3 5 ?_ step445216
  decide +kernel

theorem step408960 : Forces 13 101 15 [1,4,0,6,10,13,7,8,0,2,9,3] [] Required := by
  refine advance 6 8 ?_ step434213
  decide +kernel

theorem step358964 : Forces 13 101 14 [1,4,0,6,10,13,7,8,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step408960
  decide +kernel

theorem step358965 : Forces 13 101 14 [1,4,0,6,10,0,7,8,13,2,9,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step270428 : Forces 13 101 13 [1,4,0,6,10,0,7,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step358962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358963⟩, True.intro⟩, True.intro⟩, step358964⟩, True.intro⟩, True.intro⟩, step358965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182690 : Forces 13 101 12 [1,4,0,6,10,0,7,8,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270428
  decide +kernel

theorem step114497 : Forces 13 101 11 [1,4,0,6,10,0,7,8,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182690
  decide +kernel

theorem step358966 : Forces 13 101 14 [1,4,0,6,0,10,7,8,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step358967 : Forces 13 101 14 [1,4,13,6,0,10,7,8,0,2,9,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step445217 : Forces 13 101 17 [1,4,0,6,13,10,7,8,0,2,9,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450537 : Forces 13 101 19 [1,4,16,6,13,10,7,8,0,2,9,3] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450538 : Forces 13 101 19 [1,4,16,6,13,10,7,8,18,2,9,3] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step449418 : Forces 13 101 18 [1,4,16,6,13,10,7,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step450537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445218 : Forces 13 101 17 [1,4,16,6,13,10,7,8,0,2,9,3] [] Required := by
  refine advance 5 7 ?_ step449418
  decide +kernel

theorem step445219 : Forces 13 101 17 [1,4,0,6,13,10,7,8,16,2,9,3] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step434214 : Forces 13 101 16 [1,4,0,6,13,10,7,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step445217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408961 : Forces 13 101 15 [1,4,0,6,13,10,7,8,0,2,9,3] [] Required := by
  refine advance 6 8 ?_ step434214
  decide +kernel

theorem step358968 : Forces 13 101 14 [1,4,0,6,13,10,7,8,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step408961
  decide +kernel

theorem step358969 : Forces 13 101 14 [1,4,0,6,0,10,7,8,13,2,9,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step270429 : Forces 13 101 13 [1,4,0,6,0,10,7,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step358966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358967⟩, True.intro⟩, step358968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182691 : Forces 13 101 12 [1,4,0,6,0,10,7,8,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270429
  decide +kernel

theorem step114498 : Forces 13 101 11 [1,4,0,6,0,10,7,8,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182691
  decide +kernel

theorem step114499 : Forces 13 101 11 [1,4,0,6,0,0,7,8,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61726 : Forces 13 101 10 [1,4,0,6,0,0,7,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step114495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114496⟩, True.intro⟩, step114497⟩, step114498⟩, True.intro⟩, True.intro⟩, step114499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29040 : Forces 13 101 9 [1,4,0,6,0,0,7,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step61721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61722⟩, True.intro⟩, step61723⟩, step61724⟩, True.intro⟩, True.intro⟩, step61725⟩, True.intro⟩, step61726⟩, True.intro⟩
  decide +kernel

theorem step29041 : Forces 13 101 9 [1,4,0,6,0,0,7,0,8,2,0,3] [] Required := by
  refine priced 10000 [(244,p 0x64c5a862d264a41c89e39482c418820c2),(976,p 0x64c5a862d254a41c89e39482c418820c2),(243,p 0x64c5a862d254841c79e314824418820c2),(244,p 0x192d6a1a294a)] ?_
  decide +kernel

theorem step61727 : Forces 13 101 10 [1,4,0,6,0,0,7,0,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step61728 : Forces 13 101 10 [1,4,9,6,0,0,7,0,0,2,8,3] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step270430 : Forces 13 101 13 [1,4,0,6,9,0,7,0,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step270431 : Forces 13 101 13 [1,4,12,6,9,0,7,0,0,2,8,3] [] Required := by
  refine priced 20 [(2,p 0xcae520e4483143988),(1,p 0x55121071e398a)] ?_
  decide +kernel

theorem step408962 : Forces 13 101 15 [1,4,0,6,9,12,7,0,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step408963 : Forces 13 101 15 [1,4,14,6,9,12,7,0,0,2,8,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step408964 : Forces 13 101 15 [1,4,0,6,9,12,7,14,0,2,8,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step408965 : Forces 13 101 15 [1,4,0,6,9,12,7,0,14,2,8,3] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step358970 : Forces 13 101 14 [1,4,0,6,9,12,7,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step408962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408964⟩, step408965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270432 : Forces 13 101 13 [1,4,0,6,9,12,7,0,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step358970
  decide +kernel

theorem step408966 : Forces 13 101 15 [1,4,0,6,9,0,7,12,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408967 : Forces 13 101 15 [1,4,14,6,9,0,7,12,0,2,8,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step445220 : Forces 13 101 17 [1,4,0,6,9,14,7,12,0,2,8,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445221 : Forces 13 101 17 [1,4,16,6,9,14,7,12,0,2,8,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step445222 : Forces 13 101 17 [1,4,0,6,9,14,7,12,16,2,8,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step434215 : Forces 13 101 16 [1,4,0,6,9,14,7,12,0,2,8,3] [] Required := by
  refine splitGap ?_ step445220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408968 : Forces 13 101 15 [1,4,0,6,9,14,7,12,0,2,8,3] [] Required := by
  refine advance 3 5 ?_ step434215
  decide +kernel

theorem step408969 : Forces 13 101 15 [1,4,0,6,9,0,7,12,14,2,8,3] [] Required := by
  refine priced 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step358971 : Forces 13 101 14 [1,4,0,6,9,0,7,12,0,2,8,3] [] Required := by
  refine splitGap ?_ step408966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408967⟩, True.intro⟩, True.intro⟩, step408968⟩, True.intro⟩, True.intro⟩, step408969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270433 : Forces 13 101 13 [1,4,0,6,9,0,7,12,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step358971
  decide +kernel

theorem step270434 : Forces 13 101 13 [1,4,0,6,9,0,7,0,12,2,8,3] [] Required := by
  refine priced 10002 [(476,p 0x32520e44731439882c518828c2),(953,p 0x2a420e3c7314318824418820c2),(1904,p 0x8420318c)] ?_
  decide +kernel

theorem step182692 : Forces 13 101 12 [1,4,0,6,9,0,7,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step270430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270431⟩, True.intro⟩, True.intro⟩, step270432⟩, True.intro⟩, step270433⟩, step270434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114500 : Forces 13 101 11 [1,4,0,6,9,0,7,0,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182692
  decide +kernel

theorem step61729 : Forces 13 101 10 [1,4,0,6,9,0,7,0,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114500
  decide +kernel

theorem step270435 : Forces 13 101 13 [1,4,0,6,0,9,7,0,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step270436 : Forces 13 101 13 [1,4,12,6,0,9,7,0,0,2,8,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step408970 : Forces 13 101 15 [1,4,0,6,12,9,7,0,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step408971 : Forces 13 101 15 [1,4,14,6,12,9,7,0,0,2,8,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step408972 : Forces 13 101 15 [1,4,0,6,12,9,7,14,0,2,8,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step408973 : Forces 13 101 15 [1,4,0,6,12,9,7,0,14,2,8,3] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step358972 : Forces 13 101 14 [1,4,0,6,12,9,7,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step408970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408972⟩, step408973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270437 : Forces 13 101 13 [1,4,0,6,12,9,7,0,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step358972
  decide +kernel

theorem step408974 : Forces 13 101 15 [1,4,0,6,0,9,7,12,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step408975 : Forces 13 101 15 [1,4,14,6,0,9,7,12,0,2,8,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step434216 : Forces 13 101 16 [1,4,0,6,14,9,7,12,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434217 : Forces 13 101 16 [1,4,15,6,14,9,7,12,0,2,8,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step434218 : Forces 13 101 16 [1,4,0,6,14,9,7,12,15,2,8,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step408976 : Forces 13 101 15 [1,4,0,6,14,9,7,12,0,2,8,3] [] Required := by
  refine splitGap ?_ step434216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408977 : Forces 13 101 15 [1,4,0,6,0,9,7,12,14,2,8,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step358973 : Forces 13 101 14 [1,4,0,6,0,9,7,12,0,2,8,3] [] Required := by
  refine splitGap ?_ step408974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408975⟩, True.intro⟩, step408976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270438 : Forces 13 101 13 [1,4,0,6,0,9,7,12,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step358973
  decide +kernel

theorem step270439 : Forces 13 101 13 [1,4,0,6,0,9,7,0,12,2,8,3] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step182693 : Forces 13 101 12 [1,4,0,6,0,9,7,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step270435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270436⟩, True.intro⟩, step270437⟩, True.intro⟩, True.intro⟩, step270438⟩, step270439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114501 : Forces 13 101 11 [1,4,0,6,0,9,7,0,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182693
  decide +kernel

theorem step61730 : Forces 13 101 10 [1,4,0,6,0,9,7,0,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114501
  decide +kernel

theorem step270440 : Forces 13 101 13 [1,4,0,6,0,0,7,9,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step270441 : Forces 13 101 13 [1,4,12,6,0,0,7,9,0,2,8,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step408978 : Forces 13 101 15 [1,4,0,6,12,0,7,9,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408979 : Forces 13 101 15 [1,4,14,6,12,0,7,9,0,2,8,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step434219 : Forces 13 101 16 [1,4,0,6,12,14,7,9,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434220 : Forces 13 101 16 [1,4,15,6,12,14,7,9,0,2,8,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step434221 : Forces 13 101 16 [1,4,0,6,12,14,7,9,15,2,8,3] [] Required := by
  refine collision 4 6 7 10 26 ?_
  decide +kernel

theorem step408980 : Forces 13 101 15 [1,4,0,6,12,14,7,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step434219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408981 : Forces 13 101 15 [1,4,0,6,12,0,7,9,14,2,8,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step358974 : Forces 13 101 14 [1,4,0,6,12,0,7,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step408978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408979⟩, True.intro⟩, True.intro⟩, step408980⟩, True.intro⟩, True.intro⟩, step408981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270442 : Forces 13 101 13 [1,4,0,6,12,0,7,9,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step358974
  decide +kernel

theorem step408982 : Forces 13 101 15 [1,4,0,6,0,12,7,9,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step408983 : Forces 13 101 15 [1,4,14,6,0,12,7,9,0,2,8,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step434222 : Forces 13 101 16 [1,4,0,6,14,12,7,9,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434223 : Forces 13 101 16 [1,4,15,6,14,12,7,9,0,2,8,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step434224 : Forces 13 101 16 [1,4,0,6,14,12,7,9,15,2,8,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step408984 : Forces 13 101 15 [1,4,0,6,14,12,7,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step434222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408985 : Forces 13 101 15 [1,4,0,6,0,12,7,9,14,2,8,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step358975 : Forces 13 101 14 [1,4,0,6,0,12,7,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step408982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408983⟩, True.intro⟩, step408984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270443 : Forces 13 101 13 [1,4,0,6,0,12,7,9,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step358975
  decide +kernel

theorem step270444 : Forces 13 101 13 [1,4,0,6,0,0,7,9,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step182694 : Forces 13 101 12 [1,4,0,6,0,0,7,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step270440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270441⟩, True.intro⟩, step270442⟩, step270443⟩, True.intro⟩, True.intro⟩, step270444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114502 : Forces 13 101 11 [1,4,0,6,0,0,7,9,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182694
  decide +kernel

theorem step61731 : Forces 13 101 10 [1,4,0,6,0,0,7,9,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114502
  decide +kernel

theorem step61732 : Forces 13 101 10 [1,4,0,6,0,0,7,0,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29042 : Forces 13 101 9 [1,4,0,6,0,0,7,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step61727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61728⟩, True.intro⟩, step61729⟩, step61730⟩, True.intro⟩, step61731⟩, step61732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13341 : Forces 13 101 8 [1,4,0,6,0,0,7,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29037⟩, True.intro⟩, step29038⟩, step29039⟩, True.intro⟩, step29040⟩, step29041⟩, True.intro⟩, step29042⟩, True.intro⟩
  decide +kernel

end Pure13L101
