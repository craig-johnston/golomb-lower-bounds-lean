import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47014 : Forces 13 101 9 [3,1,0,6,0,7,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step47015 : Forces 13 101 9 [3,1,8,6,0,7,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step96403 : Forces 13 101 10 [3,1,0,6,8,7,0,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step96404 : Forces 13 101 10 [3,1,9,6,8,7,0,0,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step161358 : Forces 13 101 11 [3,1,0,6,8,7,9,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step161359 : Forces 13 101 11 [3,1,10,6,8,7,9,0,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step161360 : Forces 13 101 11 [3,1,0,6,8,7,9,10,0,5,0,2] [] Required := by
  refine priced 11 [(1,p 0x64c5a8c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step161361 : Forces 13 101 11 [3,1,0,6,8,7,9,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step161362 : Forces 13 101 11 [3,1,0,6,8,7,9,0,0,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step96405 : Forces 13 101 10 [3,1,0,6,8,7,9,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step161358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161360⟩, step161361⟩, True.intro⟩, step161362⟩, True.intro⟩
  decide +kernel

theorem step96406 : Forces 13 101 10 [3,1,0,6,8,7,0,9,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step96407 : Forces 13 101 10 [3,1,0,6,8,7,0,0,9,5,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step96408 : Forces 13 101 10 [3,1,0,6,8,7,0,0,0,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step47016 : Forces 13 101 9 [3,1,0,6,8,7,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96405⟩, step96406⟩, step96407⟩, True.intro⟩, step96408⟩, True.intro⟩
  decide +kernel

theorem step96409 : Forces 13 101 10 [3,1,0,6,0,7,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step96410 : Forces 13 101 10 [3,1,9,6,0,7,8,0,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step96411 : Forces 13 101 10 [3,1,0,6,9,7,8,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step161363 : Forces 13 101 11 [3,1,0,6,0,7,8,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161364 : Forces 13 101 11 [3,1,10,6,0,7,8,9,0,5,0,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step161365 : Forces 13 101 11 [3,1,0,6,10,7,8,9,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step161366 : Forces 13 101 11 [3,1,0,6,0,7,8,9,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step161367 : Forces 13 101 11 [3,1,0,6,0,7,8,9,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step96412 : Forces 13 101 10 [3,1,0,6,0,7,8,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step161363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161364⟩, True.intro⟩, step161365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161366⟩, True.intro⟩, step161367⟩, True.intro⟩
  decide +kernel

theorem step96413 : Forces 13 101 10 [3,1,0,6,0,7,8,0,9,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step161368 : Forces 13 101 11 [3,1,0,6,0,7,8,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step161369 : Forces 13 101 11 [3,1,10,6,0,7,8,0,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161370 : Forces 13 101 11 [3,1,0,6,10,7,8,0,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step342675 : Forces 13 101 13 [3,1,0,6,0,7,8,10,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342676 : Forces 13 101 13 [3,1,12,6,0,7,8,10,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step342677 : Forces 13 101 13 [3,1,0,6,12,7,8,10,0,5,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step342678 : Forces 13 101 13 [3,1,0,6,0,7,8,10,12,5,9,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step246506 : Forces 13 101 12 [3,1,0,6,0,7,8,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step342675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342676⟩, True.intro⟩, step342677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161371 : Forces 13 101 11 [3,1,0,6,0,7,8,10,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246506
  decide +kernel

theorem step161372 : Forces 13 101 11 [3,1,0,6,0,7,8,0,10,5,9,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step96414 : Forces 13 101 10 [3,1,0,6,0,7,8,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step161368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161369⟩, True.intro⟩, step161370⟩, True.intro⟩, True.intro⟩, step161371⟩, step161372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47017 : Forces 13 101 9 [3,1,0,6,0,7,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96410⟩, True.intro⟩, step96411⟩, True.intro⟩, True.intro⟩, step96412⟩, step96413⟩, True.intro⟩, step96414⟩, True.intro⟩
  decide +kernel

theorem step96415 : Forces 13 101 10 [3,1,0,6,0,7,0,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step96416 : Forces 13 101 10 [3,1,9,6,0,7,0,8,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step96417 : Forces 13 101 10 [3,1,0,6,9,7,0,8,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step161373 : Forces 13 101 11 [3,1,0,6,0,7,9,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161374 : Forces 13 101 11 [3,1,10,6,0,7,9,8,0,5,0,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step161375 : Forces 13 101 11 [3,1,0,6,10,7,9,8,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step161376 : Forces 13 101 11 [3,1,0,6,0,7,9,8,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step161377 : Forces 13 101 11 [3,1,0,6,0,7,9,8,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step96418 : Forces 13 101 10 [3,1,0,6,0,7,9,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step161373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161374⟩, True.intro⟩, step161375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161376⟩, True.intro⟩, step161377⟩, True.intro⟩
  decide +kernel

theorem step96419 : Forces 13 101 10 [3,1,0,6,0,7,0,8,9,5,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step161378 : Forces 13 101 11 [3,1,0,6,0,7,0,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161379 : Forces 13 101 11 [3,1,10,6,0,7,0,8,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161380 : Forces 13 101 11 [3,1,0,6,10,7,0,8,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step342679 : Forces 13 101 13 [3,1,0,6,0,7,10,8,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342680 : Forces 13 101 13 [3,1,12,6,0,7,10,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step342681 : Forces 13 101 13 [3,1,0,6,12,7,10,8,0,5,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step342682 : Forces 13 101 13 [3,1,0,6,0,7,10,8,12,5,9,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step246507 : Forces 13 101 12 [3,1,0,6,0,7,10,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step342679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342680⟩, True.intro⟩, step342681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161381 : Forces 13 101 11 [3,1,0,6,0,7,10,8,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246507
  decide +kernel

theorem step161382 : Forces 13 101 11 [3,1,0,6,0,7,0,8,10,5,9,2] [] Required := by
  refine priced 10002 [(1111,p 0x1320e61e314824418820c2),(556,p 0x111ce61e314824418820c2),(1111,p 0x739c294a)] ?_
  decide +kernel

theorem step96420 : Forces 13 101 10 [3,1,0,6,0,7,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step161378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161379⟩, True.intro⟩, step161380⟩, True.intro⟩, step161381⟩, True.intro⟩, step161382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47018 : Forces 13 101 9 [3,1,0,6,0,7,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step96415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96416⟩, True.intro⟩, step96417⟩, True.intro⟩, step96418⟩, True.intro⟩, step96419⟩, True.intro⟩, step96420⟩, True.intro⟩
  decide +kernel

theorem step47019 : Forces 13 101 9 [3,1,0,6,0,7,0,0,8,5,0,2] [] Required := by
  refine priced 10003 [(112,p 0x64c5a862d265528e622394834618830c2),(113,p 0x64c5a862d265524e622394834618828c2),(224,p 0x64c5a862d255320e61e394824418820c2),(1012,p 0x64c5a862d255320e61e314824418820c2),(786,p 0xb5ac294a)] ?_
  decide +kernel

theorem step96421 : Forces 13 101 10 [3,1,0,6,0,7,0,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step96422 : Forces 13 101 10 [3,1,9,6,0,7,0,0,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step96423 : Forces 13 101 10 [3,1,0,6,9,7,0,0,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step246508 : Forces 13 101 12 [3,1,0,6,0,7,9,0,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step246509 : Forces 13 101 12 [3,1,11,6,0,7,9,0,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342683 : Forces 13 101 13 [3,1,0,6,11,7,9,0,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step342684 : Forces 13 101 13 [3,1,12,6,11,7,9,0,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430856 : Forces 13 101 15 [3,1,0,6,11,7,9,12,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430857 : Forces 13 101 15 [3,1,14,6,11,7,9,12,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430858 : Forces 13 101 15 [3,1,0,6,11,7,9,12,14,5,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step400698 : Forces 13 101 14 [3,1,0,6,11,7,9,12,0,5,8,2] [] Required := by
  refine splitGap ?_ step430856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342685 : Forces 13 101 13 [3,1,0,6,11,7,9,12,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400698
  decide +kernel

theorem step342686 : Forces 13 101 13 [3,1,0,6,11,7,9,0,12,5,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step246510 : Forces 13 101 12 [3,1,0,6,11,7,9,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step342683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342685⟩, step342686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342687 : Forces 13 101 13 [3,1,0,6,0,7,9,11,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342688 : Forces 13 101 13 [3,1,12,6,0,7,9,11,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430859 : Forces 13 101 15 [3,1,0,6,12,7,9,11,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430860 : Forces 13 101 15 [3,1,14,6,12,7,9,11,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430861 : Forces 13 101 15 [3,1,0,6,12,7,9,11,14,5,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step400699 : Forces 13 101 14 [3,1,0,6,12,7,9,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step430859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342689 : Forces 13 101 13 [3,1,0,6,12,7,9,11,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400699
  decide +kernel

theorem step342690 : Forces 13 101 13 [3,1,0,6,0,7,9,11,12,5,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step246511 : Forces 13 101 12 [3,1,0,6,0,7,9,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step342687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342688⟩, True.intro⟩, step342689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246512 : Forces 13 101 12 [3,1,0,6,0,7,9,0,11,5,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step161383 : Forces 13 101 11 [3,1,0,6,0,7,9,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step246508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246509⟩, True.intro⟩, step246510⟩, True.intro⟩, True.intro⟩, step246511⟩, step246512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96424 : Forces 13 101 10 [3,1,0,6,0,7,9,0,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161383
  decide +kernel

theorem step246513 : Forces 13 101 12 [3,1,0,6,0,7,0,9,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246514 : Forces 13 101 12 [3,1,11,6,0,7,0,9,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342691 : Forces 13 101 13 [3,1,0,6,11,7,0,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342692 : Forces 13 101 13 [3,1,12,6,11,7,0,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430862 : Forces 13 101 15 [3,1,0,6,11,7,12,9,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430863 : Forces 13 101 15 [3,1,14,6,11,7,12,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430864 : Forces 13 101 15 [3,1,0,6,11,7,12,9,14,5,8,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step400700 : Forces 13 101 14 [3,1,0,6,11,7,12,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step430862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342693 : Forces 13 101 13 [3,1,0,6,11,7,12,9,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400700
  decide +kernel

theorem step342694 : Forces 13 101 13 [3,1,0,6,11,7,0,9,12,5,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step246515 : Forces 13 101 12 [3,1,0,6,11,7,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step342691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342693⟩, True.intro⟩, step342694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342695 : Forces 13 101 13 [3,1,0,6,0,7,11,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342696 : Forces 13 101 13 [3,1,12,6,0,7,11,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step342697 : Forces 13 101 13 [3,1,0,6,12,7,11,9,0,5,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step342698 : Forces 13 101 13 [3,1,0,6,0,7,11,9,12,5,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step246516 : Forces 13 101 12 [3,1,0,6,0,7,11,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step342695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342696⟩, True.intro⟩, step342697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246517 : Forces 13 101 12 [3,1,0,6,0,7,0,9,11,5,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step161384 : Forces 13 101 11 [3,1,0,6,0,7,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step246513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246514⟩, True.intro⟩, step246515⟩, True.intro⟩, step246516⟩, True.intro⟩, step246517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96425 : Forces 13 101 10 [3,1,0,6,0,7,0,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161384
  decide +kernel

theorem step96426 : Forces 13 101 10 [3,1,0,6,0,7,0,0,9,5,8,2] [] Required := by
  refine priced 10001 [(179,p 0x65520e61e39482c518820c2),(1071,p 0x55320e61e314824418820c2),(357,p 0x4d11ce61a314824418820c2),(893,p 0x111ce7162948)] ?_
  decide +kernel

theorem step47020 : Forces 13 101 9 [3,1,0,6,0,7,0,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step96421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96422⟩, True.intro⟩, step96423⟩, True.intro⟩, step96424⟩, step96425⟩, step96426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20510 : Forces 13 101 8 [3,1,0,6,0,7,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step47014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47015⟩, True.intro⟩, step47016⟩, True.intro⟩, step47017⟩, step47018⟩, step47019⟩, True.intro⟩, step47020⟩, True.intro⟩
  decide +kernel

theorem step47021 : Forces 13 101 9 [3,1,0,6,0,0,7,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step47022 : Forces 13 101 9 [3,1,8,6,0,0,7,0,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step96427 : Forces 13 101 10 [3,1,0,6,8,0,7,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96428 : Forces 13 101 10 [3,1,9,6,8,0,7,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step161385 : Forces 13 101 11 [3,1,0,6,8,9,7,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step161386 : Forces 13 101 11 [3,1,10,6,8,9,7,0,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step161387 : Forces 13 101 11 [3,1,0,6,8,9,7,10,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step161388 : Forces 13 101 11 [3,1,0,6,8,9,7,0,10,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step161389 : Forces 13 101 11 [3,1,0,6,8,9,7,0,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step96429 : Forces 13 101 10 [3,1,0,6,8,9,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step161385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161387⟩, step161388⟩, True.intro⟩, step161389⟩, True.intro⟩
  decide +kernel

theorem step96430 : Forces 13 101 10 [3,1,0,6,8,0,7,9,0,5,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step96431 : Forces 13 101 10 [3,1,0,6,8,0,7,0,9,5,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step96432 : Forces 13 101 10 [3,1,0,6,8,0,7,0,0,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step47023 : Forces 13 101 9 [3,1,0,6,8,0,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96428⟩, True.intro⟩, True.intro⟩, step96429⟩, True.intro⟩, step96430⟩, step96431⟩, True.intro⟩, step96432⟩, True.intro⟩
  decide +kernel

theorem step96433 : Forces 13 101 10 [3,1,0,6,0,8,7,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step96434 : Forces 13 101 10 [3,1,9,6,0,8,7,0,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step96435 : Forces 13 101 10 [3,1,0,6,9,8,7,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step161390 : Forces 13 101 11 [3,1,0,6,0,8,7,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161391 : Forces 13 101 11 [3,1,10,6,0,8,7,9,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step161392 : Forces 13 101 11 [3,1,0,6,10,8,7,9,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step161393 : Forces 13 101 11 [3,1,0,6,0,8,7,9,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step161394 : Forces 13 101 11 [3,1,0,6,0,8,7,9,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step96436 : Forces 13 101 10 [3,1,0,6,0,8,7,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step161390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161391⟩, True.intro⟩, step161392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161393⟩, True.intro⟩, step161394⟩, True.intro⟩
  decide +kernel

theorem step96437 : Forces 13 101 10 [3,1,0,6,0,8,7,0,9,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step161395 : Forces 13 101 11 [3,1,0,6,0,8,7,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step161396 : Forces 13 101 11 [3,1,10,6,0,8,7,0,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161397 : Forces 13 101 11 [3,1,0,6,10,8,7,0,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step342699 : Forces 13 101 13 [3,1,0,6,0,8,7,10,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342700 : Forces 13 101 13 [3,1,12,6,0,8,7,10,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step400701 : Forces 13 101 14 [3,1,0,6,12,8,7,10,0,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step400702 : Forces 13 101 14 [3,1,13,6,12,8,7,10,0,5,9,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step400703 : Forces 13 101 14 [3,1,0,6,12,8,7,10,13,5,9,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step342701 : Forces 13 101 13 [3,1,0,6,12,8,7,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step400701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342702 : Forces 13 101 13 [3,1,0,6,0,8,7,10,12,5,9,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step246518 : Forces 13 101 12 [3,1,0,6,0,8,7,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step342699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342700⟩, True.intro⟩, step342701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161398 : Forces 13 101 11 [3,1,0,6,0,8,7,10,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246518
  decide +kernel

theorem step161399 : Forces 13 101 11 [3,1,0,6,0,8,7,0,10,5,9,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step96438 : Forces 13 101 10 [3,1,0,6,0,8,7,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step161395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161396⟩, True.intro⟩, step161397⟩, True.intro⟩, True.intro⟩, step161398⟩, step161399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47024 : Forces 13 101 9 [3,1,0,6,0,8,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96434⟩, True.intro⟩, step96435⟩, True.intro⟩, True.intro⟩, step96436⟩, step96437⟩, True.intro⟩, step96438⟩, True.intro⟩
  decide +kernel

theorem step96439 : Forces 13 101 10 [3,1,0,6,0,0,7,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step96440 : Forces 13 101 10 [3,1,9,6,0,0,7,8,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step96441 : Forces 13 101 10 [3,1,0,6,9,0,7,8,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step161400 : Forces 13 101 11 [3,1,0,6,0,9,7,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161401 : Forces 13 101 11 [3,1,10,6,0,9,7,8,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step161402 : Forces 13 101 11 [3,1,0,6,10,9,7,8,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step161403 : Forces 13 101 11 [3,1,0,6,0,9,7,8,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step161404 : Forces 13 101 11 [3,1,0,6,0,9,7,8,0,5,10,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step96442 : Forces 13 101 10 [3,1,0,6,0,9,7,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step161400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161401⟩, True.intro⟩, step161402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161403⟩, True.intro⟩, step161404⟩, True.intro⟩
  decide +kernel

theorem step96443 : Forces 13 101 10 [3,1,0,6,0,0,7,8,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step161405 : Forces 13 101 11 [3,1,0,6,0,0,7,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step161406 : Forces 13 101 11 [3,1,10,6,0,0,7,8,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161407 : Forces 13 101 11 [3,1,0,6,10,0,7,8,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step342703 : Forces 13 101 13 [3,1,0,6,0,10,7,8,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342704 : Forces 13 101 13 [3,1,12,6,0,10,7,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step400704 : Forces 13 101 14 [3,1,0,6,12,10,7,8,0,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step400705 : Forces 13 101 14 [3,1,13,6,12,10,7,8,0,5,9,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step400706 : Forces 13 101 14 [3,1,0,6,12,10,7,8,13,5,9,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step342705 : Forces 13 101 13 [3,1,0,6,12,10,7,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step400704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342706 : Forces 13 101 13 [3,1,0,6,0,10,7,8,12,5,9,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step246519 : Forces 13 101 12 [3,1,0,6,0,10,7,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step342703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342704⟩, True.intro⟩, step342705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161408 : Forces 13 101 11 [3,1,0,6,0,10,7,8,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246519
  decide +kernel

theorem step161409 : Forces 13 101 11 [3,1,0,6,0,0,7,8,10,5,9,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step96444 : Forces 13 101 10 [3,1,0,6,0,0,7,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step161405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161406⟩, True.intro⟩, step161407⟩, step161408⟩, True.intro⟩, True.intro⟩, step161409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47025 : Forces 13 101 9 [3,1,0,6,0,0,7,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step96439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96440⟩, True.intro⟩, step96441⟩, step96442⟩, True.intro⟩, True.intro⟩, step96443⟩, True.intro⟩, step96444⟩, True.intro⟩
  decide +kernel

theorem step47026 : Forces 13 101 9 [3,1,0,6,0,0,7,0,8,5,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step96445 : Forces 13 101 10 [3,1,0,6,0,0,7,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step96446 : Forces 13 101 10 [3,1,9,6,0,0,7,0,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step96447 : Forces 13 101 10 [3,1,0,6,9,0,7,0,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step246520 : Forces 13 101 12 [3,1,0,6,0,9,7,0,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step246521 : Forces 13 101 12 [3,1,11,6,0,9,7,0,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342707 : Forces 13 101 13 [3,1,0,6,11,9,7,0,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step342708 : Forces 13 101 13 [3,1,12,6,11,9,7,0,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430865 : Forces 13 101 15 [3,1,0,6,11,9,7,12,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430866 : Forces 13 101 15 [3,1,14,6,11,9,7,12,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430867 : Forces 13 101 15 [3,1,0,6,11,9,7,12,14,5,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step400707 : Forces 13 101 14 [3,1,0,6,11,9,7,12,0,5,8,2] [] Required := by
  refine splitGap ?_ step430865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342709 : Forces 13 101 13 [3,1,0,6,11,9,7,12,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400707
  decide +kernel

theorem step342710 : Forces 13 101 13 [3,1,0,6,11,9,7,0,12,5,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step246522 : Forces 13 101 12 [3,1,0,6,11,9,7,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step342707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342709⟩, step342710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342711 : Forces 13 101 13 [3,1,0,6,0,9,7,11,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342712 : Forces 13 101 13 [3,1,12,6,0,9,7,11,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step342713 : Forces 13 101 13 [3,1,0,6,12,9,7,11,0,5,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step342714 : Forces 13 101 13 [3,1,0,6,0,9,7,11,12,5,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step246523 : Forces 13 101 12 [3,1,0,6,0,9,7,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step342711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342712⟩, True.intro⟩, step342713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246524 : Forces 13 101 12 [3,1,0,6,0,9,7,0,11,5,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step161410 : Forces 13 101 11 [3,1,0,6,0,9,7,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step246520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246521⟩, True.intro⟩, step246522⟩, True.intro⟩, True.intro⟩, step246523⟩, step246524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96448 : Forces 13 101 10 [3,1,0,6,0,9,7,0,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161410
  decide +kernel

theorem step246525 : Forces 13 101 12 [3,1,0,6,0,0,7,9,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step246526 : Forces 13 101 12 [3,1,11,6,0,0,7,9,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342715 : Forces 13 101 13 [3,1,0,6,11,0,7,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step342716 : Forces 13 101 13 [3,1,12,6,11,0,7,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430868 : Forces 13 101 15 [3,1,0,6,11,12,7,9,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430869 : Forces 13 101 15 [3,1,14,6,11,12,7,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430870 : Forces 13 101 15 [3,1,0,6,11,12,7,9,14,5,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step400708 : Forces 13 101 14 [3,1,0,6,11,12,7,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step430868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342717 : Forces 13 101 13 [3,1,0,6,11,12,7,9,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400708
  decide +kernel

theorem step342718 : Forces 13 101 13 [3,1,0,6,11,0,7,9,12,5,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step246527 : Forces 13 101 12 [3,1,0,6,11,0,7,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step342715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342716⟩, True.intro⟩, True.intro⟩, step342717⟩, True.intro⟩, True.intro⟩, step342718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342719 : Forces 13 101 13 [3,1,0,6,0,11,7,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342720 : Forces 13 101 13 [3,1,12,6,0,11,7,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step342721 : Forces 13 101 13 [3,1,0,6,12,11,7,9,0,5,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step342722 : Forces 13 101 13 [3,1,0,6,0,11,7,9,12,5,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step246528 : Forces 13 101 12 [3,1,0,6,0,11,7,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step342719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342720⟩, True.intro⟩, step342721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246529 : Forces 13 101 12 [3,1,0,6,0,0,7,9,11,5,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161411 : Forces 13 101 11 [3,1,0,6,0,0,7,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step246525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246526⟩, True.intro⟩, step246527⟩, step246528⟩, True.intro⟩, True.intro⟩, step246529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96449 : Forces 13 101 10 [3,1,0,6,0,0,7,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161411
  decide +kernel

theorem step96450 : Forces 13 101 10 [3,1,0,6,0,0,7,0,9,5,8,2] [] Required := by
  refine priced 10001 [(179,p 0x64a41c89e39482c518820c2),(1071,p 0x54941c89e314824418820c2),(357,p 0x4c841c79a314824418820c2),(893,p 0x84206962948)] ?_
  decide +kernel

theorem step47027 : Forces 13 101 9 [3,1,0,6,0,0,7,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step96445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96446⟩, True.intro⟩, step96447⟩, step96448⟩, True.intro⟩, step96449⟩, step96450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20511 : Forces 13 101 8 [3,1,0,6,0,0,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step47021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47022⟩, True.intro⟩, step47023⟩, step47024⟩, True.intro⟩, step47025⟩, step47026⟩, True.intro⟩, step47027⟩, True.intro⟩
  decide +kernel

end Pure13L101
