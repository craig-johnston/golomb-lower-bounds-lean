import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46375 : Forces 13 101 9 [3,1,0,7,0,5,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step46376 : Forces 13 101 9 [3,1,8,7,0,5,0,0,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step95115 : Forces 13 101 10 [3,1,0,7,8,5,0,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step95116 : Forces 13 101 10 [3,1,9,7,8,5,0,0,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step95117 : Forces 13 101 10 [3,1,0,7,8,5,9,0,0,6,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d46592907148308414420834618830c2),(588,p 0x19316a32a928388418420a2c518820c2),(294,p 0xc98b5194c941c420c24418820c2),(589,p 0x19316a264210)] ?_
  decide +kernel

theorem step95118 : Forces 13 101 10 [3,1,0,7,8,5,0,9,0,6,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step95119 : Forces 13 101 10 [3,1,0,7,8,5,0,0,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step95120 : Forces 13 101 10 [3,1,0,7,8,5,0,0,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step46377 : Forces 13 101 9 [3,1,0,7,8,5,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step95115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95117⟩, step95118⟩, step95119⟩, True.intro⟩, step95120⟩, True.intro⟩
  decide +kernel

theorem step95121 : Forces 13 101 10 [3,1,0,7,0,5,8,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step95122 : Forces 13 101 10 [3,1,9,7,0,5,8,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step95123 : Forces 13 101 10 [3,1,0,7,9,5,8,0,0,6,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d46592907148308414420834618830c2),(555,p 0xc98b51954841c420c24418820c2)] ?_
  decide +kernel

theorem step159495 : Forces 13 101 11 [3,1,0,7,0,5,8,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159496 : Forces 13 101 11 [3,1,10,7,0,5,8,9,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step159497 : Forces 13 101 11 [3,1,0,7,10,5,8,9,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step159498 : Forces 13 101 11 [3,1,0,7,0,5,8,9,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step243542 : Forces 13 101 12 [3,1,0,7,0,5,8,9,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step243543 : Forces 13 101 12 [3,1,11,7,0,5,8,9,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step243544 : Forces 13 101 12 [3,1,0,7,11,5,8,9,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step243545 : Forces 13 101 12 [3,1,0,7,0,5,8,9,11,6,10,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step159499 : Forces 13 101 11 [3,1,0,7,0,5,8,9,0,6,10,2] [] Required := by
  refine splitGap ?_ step243542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243543⟩, True.intro⟩, step243544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95124 : Forces 13 101 10 [3,1,0,7,0,5,8,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step159495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159496⟩, True.intro⟩, step159497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159498⟩, True.intro⟩, step159499⟩, True.intro⟩
  decide +kernel

theorem step95125 : Forces 13 101 10 [3,1,0,7,0,5,8,0,9,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step159500 : Forces 13 101 11 [3,1,0,7,0,5,8,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step159501 : Forces 13 101 11 [3,1,10,7,0,5,8,0,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159502 : Forces 13 101 11 [3,1,0,7,10,5,8,0,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step339424 : Forces 13 101 13 [3,1,0,7,0,5,8,10,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339425 : Forces 13 101 13 [3,1,12,7,0,5,8,10,0,6,9,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step339426 : Forces 13 101 13 [3,1,0,7,12,5,8,10,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step339427 : Forces 13 101 13 [3,1,0,7,0,5,8,10,12,6,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step243546 : Forces 13 101 12 [3,1,0,7,0,5,8,10,0,6,9,2] [] Required := by
  refine splitGap ?_ step339424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339425⟩, True.intro⟩, step339426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159503 : Forces 13 101 11 [3,1,0,7,0,5,8,10,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step243546
  decide +kernel

theorem step159504 : Forces 13 101 11 [3,1,0,7,0,5,8,0,10,6,9,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step95126 : Forces 13 101 10 [3,1,0,7,0,5,8,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step159500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159501⟩, True.intro⟩, step159502⟩, True.intro⟩, True.intro⟩, step159503⟩, step159504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46378 : Forces 13 101 9 [3,1,0,7,0,5,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step95121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95122⟩, True.intro⟩, step95123⟩, True.intro⟩, True.intro⟩, step95124⟩, step95125⟩, True.intro⟩, step95126⟩, True.intro⟩
  decide +kernel

theorem step95127 : Forces 13 101 10 [3,1,0,7,0,5,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step95128 : Forces 13 101 10 [3,1,9,7,0,5,0,8,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step95129 : Forces 13 101 10 [3,1,0,7,9,5,0,8,0,6,0,2] [] Required := by
  refine priced 9996 [(104,p 0x3262d464c4a0c98730a39449c834618830c2),(729,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step159505 : Forces 13 101 11 [3,1,0,7,0,5,9,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159506 : Forces 13 101 11 [3,1,10,7,0,5,9,8,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step159507 : Forces 13 101 11 [3,1,0,7,10,5,9,8,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step159508 : Forces 13 101 11 [3,1,0,7,0,5,9,8,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step243547 : Forces 13 101 12 [3,1,0,7,0,5,9,8,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step243548 : Forces 13 101 12 [3,1,11,7,0,5,9,8,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step243549 : Forces 13 101 12 [3,1,0,7,11,5,9,8,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step243550 : Forces 13 101 12 [3,1,0,7,0,5,9,8,11,6,10,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step159509 : Forces 13 101 11 [3,1,0,7,0,5,9,8,0,6,10,2] [] Required := by
  refine splitGap ?_ step243547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243548⟩, True.intro⟩, step243549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95130 : Forces 13 101 10 [3,1,0,7,0,5,9,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step159505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159506⟩, True.intro⟩, step159507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159508⟩, True.intro⟩, step159509⟩, True.intro⟩
  decide +kernel

theorem step95131 : Forces 13 101 10 [3,1,0,7,0,5,0,8,9,6,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step159510 : Forces 13 101 11 [3,1,0,7,0,5,0,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159511 : Forces 13 101 11 [3,1,10,7,0,5,0,8,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159512 : Forces 13 101 11 [3,1,0,7,10,5,0,8,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step159513 : Forces 13 101 11 [3,1,0,7,0,5,10,8,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step159514 : Forces 13 101 11 [3,1,0,7,0,5,0,8,10,6,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step95132 : Forces 13 101 10 [3,1,0,7,0,5,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step159510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159511⟩, True.intro⟩, step159512⟩, True.intro⟩, step159513⟩, True.intro⟩, step159514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46379 : Forces 13 101 9 [3,1,0,7,0,5,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step95127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95128⟩, True.intro⟩, step95129⟩, True.intro⟩, step95130⟩, True.intro⟩, step95131⟩, True.intro⟩, step95132⟩, True.intro⟩
  decide +kernel

theorem step46380 : Forces 13 101 9 [3,1,0,7,0,5,0,0,8,6,0,2] [] Required := by
  refine priced 10003 [(112,p 0x64c5a862d265528e622394834618830c2),(113,p 0x64c5a862d265524e622394834618828c2),(224,p 0x64c5a862d255320e61e394824418820c2),(1012,p 0x64c5a862d255320e61e314824418820c2),(786,p 0xb5ac294a)] ?_
  decide +kernel

theorem step95133 : Forces 13 101 10 [3,1,0,7,0,5,0,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step95134 : Forces 13 101 10 [3,1,9,7,0,5,0,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95135 : Forces 13 101 10 [3,1,0,7,9,5,0,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step95136 : Forces 13 101 10 [3,1,0,7,0,5,9,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step243551 : Forces 13 101 12 [3,1,0,7,0,5,0,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243552 : Forces 13 101 12 [3,1,11,7,0,5,0,9,0,6,8,2] [] Required := by
  refine priced 9999 [(588,p 0xc98941320e61a2948),(2353,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step243553 : Forces 13 101 12 [3,1,0,7,11,5,0,9,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step243554 : Forces 13 101 12 [3,1,0,7,0,5,11,9,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step243555 : Forces 13 101 12 [3,1,0,7,0,5,0,9,11,6,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step159515 : Forces 13 101 11 [3,1,0,7,0,5,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step243551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243552⟩, True.intro⟩, step243553⟩, True.intro⟩, step243554⟩, True.intro⟩, step243555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95137 : Forces 13 101 10 [3,1,0,7,0,5,0,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step159515
  decide +kernel

theorem step95138 : Forces 13 101 10 [3,1,0,7,0,5,0,0,9,6,8,2] [] Required := by
  refine priced 10002 [(333,p 0x5d320e61e394824418820c2),(334,p 0x55320e61e314824418820c2),(1000,p 0x55120e61e314824418820c2),(666,p 0x111ce7162948)] ?_
  decide +kernel

theorem step46381 : Forces 13 101 9 [3,1,0,7,0,5,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step95133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95134⟩, True.intro⟩, step95135⟩, True.intro⟩, step95136⟩, step95137⟩, step95138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20333 : Forces 13 101 8 [3,1,0,7,0,5,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step46375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46376⟩, True.intro⟩, step46377⟩, True.intro⟩, step46378⟩, step46379⟩, step46380⟩, True.intro⟩, step46381⟩, True.intro⟩
  decide +kernel

theorem step46382 : Forces 13 101 9 [3,1,0,0,7,5,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step46383 : Forces 13 101 9 [3,1,8,0,7,5,0,0,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step46384 : Forces 13 101 9 [3,1,0,8,7,5,0,0,0,6,0,2] [] Required := by
  refine priced 9998 [(769,p 0x64c5a8cb2a92730839441c834618830c2),(385,p 0xc98b51544f1ce60e18c4),(384,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step46385 : Forces 13 101 9 [3,1,0,0,7,5,8,0,0,6,0,2] [] Required := by
  refine priced 101 [(4,p 0x64c5a8cb2620e29061482913c718830c2),(1,p 0x19316a2e990838d1c318818c2),(5,p 0x19316a2a990838d1c318818c2),(1,p 0x19316a2a890838d1c318818c2),(5,p 0x19316a2a890838b1c318818c2),(3,p 0x64c5a8a90840b1c318818c2)] ?_
  decide +kernel

theorem step95139 : Forces 13 101 10 [3,1,0,0,7,5,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step95140 : Forces 13 101 10 [3,1,9,0,7,5,0,8,0,6,0,2] [] Required := by
  refine priced 9998 [(735,p 0x3262d464c4a0a92730839478c41862083102),(294,p 0xc5ac4a524473982108),(147,p 0x316b12948739c2108),(1471,p 0x18b5894a439ce),(147,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step95141 : Forces 13 101 10 [3,1,0,9,7,5,0,8,0,6,0,2] [] Required := by
  refine priced 9996 [(104,p 0x3262d464c4a0c98730a39449c834618830c2),(729,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step95142 : Forces 13 101 10 [3,1,0,0,7,5,9,8,0,6,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95143 : Forces 13 101 10 [3,1,0,0,7,5,0,8,9,6,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4316918b41528e612728f34618830c2),(555,p 0x19316a18b4911ce60e728d1c318818c2),(556,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step159516 : Forces 13 101 11 [3,1,0,0,7,5,0,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step159517 : Forces 13 101 11 [3,1,10,0,7,5,0,8,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159518 : Forces 13 101 11 [3,1,0,10,7,5,0,8,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step159519 : Forces 13 101 11 [3,1,0,0,7,5,10,8,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step159520 : Forces 13 101 11 [3,1,0,0,7,5,0,8,10,6,9,2] [] Required := by
  refine priced 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step95144 : Forces 13 101 10 [3,1,0,0,7,5,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step159516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159517⟩, step159518⟩, True.intro⟩, True.intro⟩, step159519⟩, True.intro⟩, step159520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46386 : Forces 13 101 9 [3,1,0,0,7,5,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step95139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95140⟩, step95141⟩, True.intro⟩, True.intro⟩, step95142⟩, True.intro⟩, step95143⟩, True.intro⟩, step95144⟩, True.intro⟩
  decide +kernel

theorem step95145 : Forces 13 101 10 [3,1,0,0,7,5,0,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step95146 : Forces 13 101 10 [3,1,9,0,7,5,0,0,8,6,0,2] [] Required := by
  refine priced 9999 [(588,p 0x3262d4316932a94730939478c41862083102),(98,p 0x3262d431692a990730739468c41862083102),(589,p 0xc96b5113c73982108),(588,p 0x325ad444739c2108),(588,p 0x316b2239ce)] ?_
  decide +kernel

theorem step95147 : Forces 13 101 10 [3,1,0,9,7,5,0,0,8,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d4316932a92730839439c834618830c2),(834,p 0x64c5a889e39cc)] ?_
  decide +kernel

theorem step95148 : Forces 13 101 10 [3,1,0,0,7,5,9,0,8,6,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step95149 : Forces 13 101 10 [3,1,0,0,7,5,0,9,8,6,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4316918b41528e612728f34618830c2),(555,p 0x19316a18b4911ce60e728d1c318818c2),(556,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step95150 : Forces 13 101 10 [3,1,0,0,7,5,0,0,8,6,9,2] [] Required := by
  refine priced 9 [(1,p 0x5511ce60e728d1c318818c2),(1,p 0x54f1ce60e728d1c318818c2),(1,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step46387 : Forces 13 101 9 [3,1,0,0,7,5,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step95145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95146⟩, step95147⟩, True.intro⟩, True.intro⟩, step95148⟩, step95149⟩, True.intro⟩, True.intro⟩, step95150⟩, True.intro⟩
  decide +kernel

theorem step95151 : Forces 13 101 10 [3,1,0,0,7,5,0,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step95152 : Forces 13 101 10 [3,1,9,0,7,5,0,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95153 : Forces 13 101 10 [3,1,0,9,7,5,0,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step95154 : Forces 13 101 10 [3,1,0,0,7,5,9,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step243556 : Forces 13 101 12 [3,1,0,0,7,5,0,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step243557 : Forces 13 101 12 [3,1,11,0,7,5,0,9,0,6,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step398656 : Forces 13 101 14 [3,1,0,11,7,5,0,9,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step398657 : Forces 13 101 14 [3,1,13,11,7,5,0,9,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step398658 : Forces 13 101 14 [3,1,0,11,7,5,13,9,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step443595 : Forces 13 101 16 [3,1,0,11,7,5,0,9,13,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step443596 : Forces 13 101 16 [3,1,15,11,7,5,0,9,13,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443597 : Forces 13 101 16 [3,1,0,11,7,5,15,9,13,6,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step430129 : Forces 13 101 15 [3,1,0,11,7,5,0,9,13,6,8,2] [] Required := by
  refine splitGap ?_ step443595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398659 : Forces 13 101 14 [3,1,0,11,7,5,0,9,13,6,8,2] [] Required := by
  refine advance 9 11 ?_ step430129
  decide +kernel

theorem step339428 : Forces 13 101 13 [3,1,0,11,7,5,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step398656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398658⟩, True.intro⟩, step398659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243558 : Forces 13 101 12 [3,1,0,11,7,5,0,9,0,6,8,2] [] Required := by
  refine advance 4 6 ?_ step339428
  decide +kernel

theorem step243559 : Forces 13 101 12 [3,1,0,0,7,5,11,9,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step243560 : Forces 13 101 12 [3,1,0,0,7,5,0,9,11,6,8,2] [] Required := by
  refine priced 3 [(1,p 0x88e730d1c318818c2)] ?_
  decide +kernel

theorem step159521 : Forces 13 101 11 [3,1,0,0,7,5,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step243556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243557⟩, step243558⟩, True.intro⟩, True.intro⟩, step243559⟩, True.intro⟩, step243560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95155 : Forces 13 101 10 [3,1,0,0,7,5,0,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step159521
  decide +kernel

theorem step95156 : Forces 13 101 10 [3,1,0,0,7,5,0,0,9,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x5511ce60e728d1c318818c2),(1,p 0x54f1ce60e728d1c318818c2),(1,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step46388 : Forces 13 101 9 [3,1,0,0,7,5,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step95151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95152⟩, step95153⟩, True.intro⟩, True.intro⟩, step95154⟩, step95155⟩, step95156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20334 : Forces 13 101 8 [3,1,0,0,7,5,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step46382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46383⟩, step46384⟩, True.intro⟩, True.intro⟩, step46385⟩, step46386⟩, step46387⟩, True.intro⟩, step46388⟩, True.intro⟩
  decide +kernel

theorem step46389 : Forces 13 101 9 [3,1,0,0,0,5,7,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step46390 : Forces 13 101 9 [3,1,8,0,0,5,7,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step95157 : Forces 13 101 10 [3,1,0,8,0,5,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step95158 : Forces 13 101 10 [3,1,9,8,0,5,7,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step95159 : Forces 13 101 10 [3,1,0,8,9,5,7,0,0,6,0,2] [] Required := by
  refine priced 10002 [(357,p 0x19316a32a928388418420a2c518820c2),(714,p 0x19316a32a928388418420a24418820c2),(358,p 0xc98b5194c841c420c24418818c2),(357,p 0xc98b51544841c420c1c318818c2)] ?_
  decide +kernel

theorem step159522 : Forces 13 101 11 [3,1,0,8,0,5,7,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159523 : Forces 13 101 11 [3,1,10,8,0,5,7,9,0,6,0,2] [] Required := by
  refine priced 10002 [(57,p 0x19316a326250312718931524a41051882884142),(852,p 0x3262d454a4a0524e25261e3148),(1477,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step159524 : Forces 13 101 11 [3,1,0,8,10,5,7,9,0,6,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step159525 : Forces 13 101 11 [3,1,0,8,0,5,7,9,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step159526 : Forces 13 101 11 [3,1,0,8,0,5,7,9,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step95160 : Forces 13 101 10 [3,1,0,8,0,5,7,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step159522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159523⟩, True.intro⟩, step159524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159525⟩, True.intro⟩, step159526⟩, True.intro⟩
  decide +kernel

theorem step95161 : Forces 13 101 10 [3,1,0,8,0,5,7,0,9,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step159527 : Forces 13 101 11 [3,1,0,8,0,5,7,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step159528 : Forces 13 101 11 [3,1,10,8,0,5,7,0,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159529 : Forces 13 101 11 [3,1,0,8,10,5,7,0,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step159530 : Forces 13 101 11 [3,1,0,8,0,5,7,10,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step159531 : Forces 13 101 11 [3,1,0,8,0,5,7,0,10,6,9,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step95162 : Forces 13 101 10 [3,1,0,8,0,5,7,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step159527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159528⟩, True.intro⟩, step159529⟩, True.intro⟩, True.intro⟩, step159530⟩, step159531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46391 : Forces 13 101 9 [3,1,0,8,0,5,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step95157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95158⟩, True.intro⟩, step95159⟩, True.intro⟩, True.intro⟩, step95160⟩, step95161⟩, True.intro⟩, step95162⟩, True.intro⟩
  decide +kernel

theorem step46392 : Forces 13 101 9 [3,1,0,0,8,5,7,0,0,6,0,2] [] Required := by
  refine priced 10000 [(351,p 0x64c5a8cb2620e2d061482913c718838c2),(175,p 0x3262d4655250710830f24418820c2),(176,p 0x19316a2e990838d1c318818c2),(175,p 0x19316a2a890838d1c318818c2),(877,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step95163 : Forces 13 101 10 [3,1,0,0,0,5,7,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step95164 : Forces 13 101 10 [3,1,9,0,0,5,7,8,0,6,0,2] [] Required := by
  refine priced 8 [(1,p 0x19316a2a525025271e58841842082102),(1,p 0x64c5a8a92940f24420c2104)] ?_
  decide +kernel

theorem step159532 : Forces 13 101 11 [3,1,0,9,0,5,7,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159533 : Forces 13 101 11 [3,1,10,9,0,5,7,8,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step159534 : Forces 13 101 11 [3,1,0,9,10,5,7,8,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step159535 : Forces 13 101 11 [3,1,0,9,0,5,7,8,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step159536 : Forces 13 101 11 [3,1,0,9,0,5,7,8,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step95165 : Forces 13 101 10 [3,1,0,9,0,5,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step159532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159533⟩, True.intro⟩, step159534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159535⟩, True.intro⟩, step159536⟩, True.intro⟩
  decide +kernel

theorem step95166 : Forces 13 101 10 [3,1,0,0,9,5,7,8,0,6,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95167 : Forces 13 101 10 [3,1,0,0,0,5,7,8,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step95168 : Forces 13 101 10 [3,1,0,0,0,5,7,8,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step46393 : Forces 13 101 9 [3,1,0,0,0,5,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step95163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95164⟩, step95165⟩, step95166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95167⟩, True.intro⟩, step95168⟩, True.intro⟩
  decide +kernel

theorem step95169 : Forces 13 101 10 [3,1,0,0,0,5,7,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step95170 : Forces 13 101 10 [3,1,9,0,0,5,7,0,8,6,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d431692a520e29062278c41862082902),(115,p 0x3262d431692a520e25062268841842082102),(1035,p 0x3262d431692a4a0e21061e68841842082102),(1034,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step95171 : Forces 13 101 10 [3,1,0,9,0,5,7,0,8,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step95172 : Forces 13 101 10 [3,1,0,0,9,5,7,0,8,6,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step95173 : Forces 13 101 10 [3,1,0,0,0,5,7,9,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step95174 : Forces 13 101 10 [3,1,0,0,0,5,7,0,8,6,9,2] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step46394 : Forces 13 101 9 [3,1,0,0,0,5,7,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step95169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95170⟩, step95171⟩, step95172⟩, True.intro⟩, True.intro⟩, step95173⟩, True.intro⟩, True.intro⟩, step95174⟩, True.intro⟩
  decide +kernel

theorem step95175 : Forces 13 101 10 [3,1,0,0,0,5,7,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step95176 : Forces 13 101 10 [3,1,9,0,0,5,7,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step243561 : Forces 13 101 12 [3,1,0,9,0,5,7,0,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step243562 : Forces 13 101 12 [3,1,11,9,0,5,7,0,0,6,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step243563 : Forces 13 101 12 [3,1,0,9,11,5,7,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step398660 : Forces 13 101 14 [3,1,0,9,0,5,7,11,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step398661 : Forces 13 101 14 [3,1,13,9,0,5,7,11,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step398662 : Forces 13 101 14 [3,1,0,9,13,5,7,11,0,6,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step398663 : Forces 13 101 14 [3,1,0,9,0,5,7,11,13,6,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step339429 : Forces 13 101 13 [3,1,0,9,0,5,7,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step398660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398661⟩, True.intro⟩, step398662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243564 : Forces 13 101 12 [3,1,0,9,0,5,7,11,0,6,8,2] [] Required := by
  refine advance 5 7 ?_ step339429
  decide +kernel

theorem step243565 : Forces 13 101 12 [3,1,0,9,0,5,7,0,11,6,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step159537 : Forces 13 101 11 [3,1,0,9,0,5,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step243561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243562⟩, True.intro⟩, step243563⟩, True.intro⟩, True.intro⟩, step243564⟩, step243565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95177 : Forces 13 101 10 [3,1,0,9,0,5,7,0,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step159537
  decide +kernel

theorem step95178 : Forces 13 101 10 [3,1,0,0,9,5,7,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step95179 : Forces 13 101 10 [3,1,0,0,0,5,7,9,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step95180 : Forces 13 101 10 [3,1,0,0,0,5,7,0,9,6,8,2] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step46395 : Forces 13 101 9 [3,1,0,0,0,5,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step95175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95176⟩, step95177⟩, step95178⟩, True.intro⟩, True.intro⟩, step95179⟩, step95180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20335 : Forces 13 101 8 [3,1,0,0,0,5,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step46389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46390⟩, step46391⟩, step46392⟩, True.intro⟩, True.intro⟩, step46393⟩, step46394⟩, True.intro⟩, step46395⟩, True.intro⟩
  decide +kernel

end Pure13L101
