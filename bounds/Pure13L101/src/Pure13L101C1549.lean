import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step148670 : Forces 13 101 11 [1,6,0,4,0,8,0,0,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step148671 : Forces 13 101 11 [1,6,10,4,0,8,0,0,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step148672 : Forces 13 101 11 [1,6,0,4,10,8,0,0,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step226424 : Forces 13 101 12 [1,6,0,4,0,8,10,0,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step226425 : Forces 13 101 12 [1,6,11,4,0,8,10,0,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step388099 : Forces 13 101 14 [1,6,0,4,11,8,10,0,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step388100 : Forces 13 101 14 [1,6,13,4,11,8,10,0,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step388101 : Forces 13 101 14 [1,6,0,4,11,8,10,13,0,9,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step388102 : Forces 13 101 14 [1,6,0,4,11,8,10,0,13,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x26420e24418820c2),(5000,p 0x4210)] ?_
  decide +kernel

theorem step319299 : Forces 13 101 13 [1,6,0,4,11,8,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step388099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388101⟩, step388102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226426 : Forces 13 101 12 [1,6,0,4,11,8,10,0,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319299
  decide +kernel

theorem step388103 : Forces 13 101 14 [1,6,0,4,0,8,10,11,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step388104 : Forces 13 101 14 [1,6,13,4,0,8,10,11,0,9,3,2] [] Required := by
  refine priced 11 [(2,p 0x1925281a3148),(1,p 0x25291a2948)] ?_
  decide +kernel

theorem step388105 : Forces 13 101 14 [1,6,0,4,13,8,10,11,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step441669 : Forces 13 101 16 [1,6,0,4,0,8,10,11,13,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step441670 : Forces 13 101 16 [1,6,15,4,0,8,10,11,13,9,3,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step441671 : Forces 13 101 16 [1,6,0,4,15,8,10,11,13,9,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step424806 : Forces 13 101 15 [1,6,0,4,0,8,10,11,13,9,3,2] [] Required := by
  refine splitGap ?_ step441669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441670⟩, True.intro⟩, step441671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388106 : Forces 13 101 14 [1,6,0,4,0,8,10,11,13,9,3,2] [] Required := by
  refine advance 9 12 ?_ step424806
  decide +kernel

theorem step319300 : Forces 13 101 13 [1,6,0,4,0,8,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step388103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388104⟩, True.intro⟩, step388105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226427 : Forces 13 101 12 [1,6,0,4,0,8,10,11,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319300
  decide +kernel

theorem step388107 : Forces 13 101 14 [1,6,0,4,0,8,10,0,11,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step388108 : Forces 13 101 14 [1,6,13,4,0,8,10,0,11,9,3,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step388109 : Forces 13 101 14 [1,6,0,4,13,8,10,0,11,9,3,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step388110 : Forces 13 101 14 [1,6,0,4,0,8,10,13,11,9,3,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step319301 : Forces 13 101 13 [1,6,0,4,0,8,10,0,11,9,3,2] [] Required := by
  refine splitGap ?_ step388107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388108⟩, True.intro⟩, step388109⟩, True.intro⟩, True.intro⟩, step388110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226428 : Forces 13 101 12 [1,6,0,4,0,8,10,0,11,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319301
  decide +kernel

theorem step148673 : Forces 13 101 11 [1,6,0,4,0,8,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step226424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226425⟩, True.intro⟩, step226426⟩, True.intro⟩, True.intro⟩, step226427⟩, step226428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226429 : Forces 13 101 12 [1,6,0,4,0,8,0,10,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226430 : Forces 13 101 12 [1,6,11,4,0,8,0,10,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x1929282239cc3462902946),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step388111 : Forces 13 101 14 [1,6,0,4,11,8,0,10,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step388112 : Forces 13 101 14 [1,6,13,4,11,8,0,10,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step388113 : Forces 13 101 14 [1,6,0,4,11,8,13,10,0,9,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step388114 : Forces 13 101 14 [1,6,0,4,11,8,0,10,13,9,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step319302 : Forces 13 101 13 [1,6,0,4,11,8,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step388111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388113⟩, True.intro⟩, step388114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226431 : Forces 13 101 12 [1,6,0,4,11,8,0,10,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319302
  decide +kernel

theorem step388115 : Forces 13 101 14 [1,6,0,4,0,8,11,10,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step388116 : Forces 13 101 14 [1,6,13,4,0,8,11,10,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step388117 : Forces 13 101 14 [1,6,0,4,13,8,11,10,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step441672 : Forces 13 101 16 [1,6,0,4,0,8,11,10,13,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step441673 : Forces 13 101 16 [1,6,15,4,0,8,11,10,13,9,3,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step441674 : Forces 13 101 16 [1,6,0,4,15,8,11,10,13,9,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step424807 : Forces 13 101 15 [1,6,0,4,0,8,11,10,13,9,3,2] [] Required := by
  refine splitGap ?_ step441672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441673⟩, True.intro⟩, step441674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388118 : Forces 13 101 14 [1,6,0,4,0,8,11,10,13,9,3,2] [] Required := by
  refine advance 9 12 ?_ step424807
  decide +kernel

theorem step319303 : Forces 13 101 13 [1,6,0,4,0,8,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step388115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388116⟩, True.intro⟩, step388117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226432 : Forces 13 101 12 [1,6,0,4,0,8,11,10,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319303
  decide +kernel

theorem step388119 : Forces 13 101 14 [1,6,0,4,0,8,0,10,11,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step388120 : Forces 13 101 14 [1,6,13,4,0,8,0,10,11,9,3,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step388121 : Forces 13 101 14 [1,6,0,4,13,8,0,10,11,9,3,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step388122 : Forces 13 101 14 [1,6,0,4,0,8,13,10,11,9,3,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step319304 : Forces 13 101 13 [1,6,0,4,0,8,0,10,11,9,3,2] [] Required := by
  refine splitGap ?_ step388119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388120⟩, True.intro⟩, step388121⟩, True.intro⟩, step388122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226433 : Forces 13 101 12 [1,6,0,4,0,8,0,10,11,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319304
  decide +kernel

theorem step148674 : Forces 13 101 11 [1,6,0,4,0,8,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step226429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226430⟩, True.intro⟩, step226431⟩, True.intro⟩, step226432⟩, True.intro⟩, step226433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226434 : Forces 13 101 12 [1,6,0,4,0,8,0,0,10,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226435 : Forces 13 101 12 [1,6,11,4,0,8,0,0,10,9,3,2] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step226436 : Forces 13 101 12 [1,6,0,4,11,8,0,0,10,9,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step226437 : Forces 13 101 12 [1,6,0,4,0,8,11,0,10,9,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step388123 : Forces 13 101 14 [1,6,0,4,0,8,0,11,10,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step388124 : Forces 13 101 14 [1,6,13,4,0,8,0,11,10,9,3,2] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step388125 : Forces 13 101 14 [1,6,0,4,13,8,0,11,10,9,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step388126 : Forces 13 101 14 [1,6,0,4,0,8,13,11,10,9,3,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step319305 : Forces 13 101 13 [1,6,0,4,0,8,0,11,10,9,3,2] [] Required := by
  refine splitGap ?_ step388123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388124⟩, True.intro⟩, step388125⟩, True.intro⟩, step388126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226438 : Forces 13 101 12 [1,6,0,4,0,8,0,11,10,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319305
  decide +kernel

theorem step148675 : Forces 13 101 11 [1,6,0,4,0,8,0,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step226434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226435⟩, True.intro⟩, step226436⟩, True.intro⟩, step226437⟩, step226438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86978 : Forces 13 101 10 [1,6,0,4,0,8,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step148670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148671⟩, True.intro⟩, step148672⟩, True.intro⟩, step148673⟩, step148674⟩, step148675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86979 : Forces 13 101 10 [1,6,0,4,0,0,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step86980 : Forces 13 101 10 [1,6,9,4,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step148676 : Forces 13 101 11 [1,6,0,4,9,0,8,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step148677 : Forces 13 101 11 [1,6,10,4,9,0,8,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step226439 : Forces 13 101 12 [1,6,0,4,9,10,8,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step226440 : Forces 13 101 12 [1,6,11,4,9,10,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step226441 : Forces 13 101 12 [1,6,0,4,9,10,8,11,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step319306 : Forces 13 101 13 [1,6,0,4,9,10,8,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319307 : Forces 13 101 13 [1,6,12,4,9,10,8,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step319308 : Forces 13 101 13 [1,6,0,4,9,10,8,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step319309 : Forces 13 101 13 [1,6,0,4,9,10,8,0,11,12,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step226442 : Forces 13 101 12 [1,6,0,4,9,10,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step319306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319308⟩, True.intro⟩, step319309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319310 : Forces 13 101 13 [1,6,0,4,9,10,8,0,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step319311 : Forces 13 101 13 [1,6,12,4,9,10,8,0,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step441675 : Forces 13 101 16 [1,6,0,4,9,10,8,12,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441676 : Forces 13 101 16 [1,6,15,4,9,10,8,12,0,11,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step441677 : Forces 13 101 16 [1,6,0,4,9,10,8,12,15,11,3,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step424808 : Forces 13 101 15 [1,6,0,4,9,10,8,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step441675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388127 : Forces 13 101 14 [1,6,0,4,9,10,8,12,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424808
  decide +kernel

theorem step319312 : Forces 13 101 13 [1,6,0,4,9,10,8,12,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step388127
  decide +kernel

theorem step319313 : Forces 13 101 13 [1,6,0,4,9,10,8,0,12,11,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step226443 : Forces 13 101 12 [1,6,0,4,9,10,8,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step319310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319312⟩, step319313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148678 : Forces 13 101 11 [1,6,0,4,9,10,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step226439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226441⟩, step226442⟩, step226443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226444 : Forces 13 101 12 [1,6,0,4,9,0,8,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step226445 : Forces 13 101 12 [1,6,11,4,9,0,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step319314 : Forces 13 101 13 [1,6,0,4,9,11,8,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step319315 : Forces 13 101 13 [1,6,12,4,9,11,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step424809 : Forces 13 101 15 [1,6,0,4,9,11,8,10,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424810 : Forces 13 101 15 [1,6,14,4,9,11,8,10,12,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step424811 : Forces 13 101 15 [1,6,0,4,9,11,8,10,12,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step388128 : Forces 13 101 14 [1,6,0,4,9,11,8,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step424809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319316 : Forces 13 101 13 [1,6,0,4,9,11,8,10,12,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388128
  decide +kernel

theorem step424812 : Forces 13 101 15 [1,6,0,4,9,11,8,10,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step424813 : Forces 13 101 15 [1,6,14,4,9,11,8,10,0,12,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step424814 : Forces 13 101 15 [1,6,0,4,9,11,8,10,14,12,3,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step388129 : Forces 13 101 14 [1,6,0,4,9,11,8,10,0,12,3,2] [] Required := by
  refine splitGap ?_ step424812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319317 : Forces 13 101 13 [1,6,0,4,9,11,8,10,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step388129
  decide +kernel

theorem step226446 : Forces 13 101 12 [1,6,0,4,9,11,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step319314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319316⟩, step319317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319318 : Forces 13 101 13 [1,6,0,4,9,0,8,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step319319 : Forces 13 101 13 [1,6,12,4,9,0,8,10,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step319320 : Forces 13 101 13 [1,6,0,4,9,12,8,10,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step424815 : Forces 13 101 15 [1,6,0,4,9,0,8,10,11,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424816 : Forces 13 101 15 [1,6,14,4,9,0,8,10,11,12,3,2] [] Required := by
  refine collision 1 5 7 10 33 ?_
  decide +kernel

theorem step424817 : Forces 13 101 15 [1,6,0,4,9,14,8,10,11,12,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step388130 : Forces 13 101 14 [1,6,0,4,9,0,8,10,11,12,3,2] [] Required := by
  refine splitGap ?_ step424815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424816⟩, True.intro⟩, True.intro⟩, step424817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319321 : Forces 13 101 13 [1,6,0,4,9,0,8,10,11,12,3,2] [] Required := by
  refine advance 3 5 ?_ step388130
  decide +kernel

theorem step226447 : Forces 13 101 12 [1,6,0,4,9,0,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step319318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319319⟩, True.intro⟩, True.intro⟩, step319320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319322 : Forces 13 101 13 [1,6,0,4,9,0,8,10,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step319323 : Forces 13 101 13 [1,6,12,4,9,0,8,10,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step441678 : Forces 13 101 16 [1,6,0,4,9,12,8,10,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441679 : Forces 13 101 16 [1,6,15,4,9,12,8,10,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step441680 : Forces 13 101 16 [1,6,0,4,9,12,8,10,15,11,3,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step424818 : Forces 13 101 15 [1,6,0,4,9,12,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step441678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388131 : Forces 13 101 14 [1,6,0,4,9,12,8,10,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424818
  decide +kernel

theorem step319324 : Forces 13 101 13 [1,6,0,4,9,12,8,10,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step388131
  decide +kernel

theorem step441681 : Forces 13 101 16 [1,6,0,4,9,0,8,10,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441682 : Forces 13 101 16 [1,6,15,4,9,0,8,10,12,11,3,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step441683 : Forces 13 101 16 [1,6,0,4,9,15,8,10,12,11,3,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step424819 : Forces 13 101 15 [1,6,0,4,9,0,8,10,12,11,3,2] [] Required := by
  refine splitGap ?_ step441681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441682⟩, True.intro⟩, True.intro⟩, step441683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388132 : Forces 13 101 14 [1,6,0,4,9,0,8,10,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424819
  decide +kernel

theorem step319325 : Forces 13 101 13 [1,6,0,4,9,0,8,10,12,11,3,2] [] Required := by
  refine advance 3 5 ?_ step388132
  decide +kernel

theorem step226448 : Forces 13 101 12 [1,6,0,4,9,0,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step319322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319323⟩, True.intro⟩, True.intro⟩, step319324⟩, True.intro⟩, True.intro⟩, step319325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148679 : Forces 13 101 11 [1,6,0,4,9,0,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step226444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226445⟩, True.intro⟩, True.intro⟩, step226446⟩, True.intro⟩, True.intro⟩, step226447⟩, step226448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226449 : Forces 13 101 12 [1,6,0,4,9,0,8,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step226450 : Forces 13 101 12 [1,6,11,4,9,0,8,0,10,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step319326 : Forces 13 101 13 [1,6,0,4,9,11,8,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319327 : Forces 13 101 13 [1,6,12,4,9,11,8,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step319328 : Forces 13 101 13 [1,6,0,4,9,11,8,12,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step424820 : Forces 13 101 15 [1,6,0,4,9,11,8,0,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step424821 : Forces 13 101 15 [1,6,14,4,9,11,8,0,10,12,3,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step424822 : Forces 13 101 15 [1,6,0,4,9,11,8,14,10,12,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step388133 : Forces 13 101 14 [1,6,0,4,9,11,8,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step424820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319329 : Forces 13 101 13 [1,6,0,4,9,11,8,0,10,12,3,2] [] Required := by
  refine advance 3 5 ?_ step388133
  decide +kernel

theorem step226451 : Forces 13 101 12 [1,6,0,4,9,11,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step319326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319328⟩, True.intro⟩, step319329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319330 : Forces 13 101 13 [1,6,0,4,9,0,8,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step319331 : Forces 13 101 13 [1,6,12,4,9,0,8,11,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step319332 : Forces 13 101 13 [1,6,0,4,9,12,8,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step424823 : Forces 13 101 15 [1,6,0,4,9,0,8,11,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424824 : Forces 13 101 15 [1,6,14,4,9,0,8,11,10,12,3,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step424825 : Forces 13 101 15 [1,6,0,4,9,14,8,11,10,12,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step388134 : Forces 13 101 14 [1,6,0,4,9,0,8,11,10,12,3,2] [] Required := by
  refine splitGap ?_ step424823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424824⟩, True.intro⟩, True.intro⟩, step424825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319333 : Forces 13 101 13 [1,6,0,4,9,0,8,11,10,12,3,2] [] Required := by
  refine advance 3 5 ?_ step388134
  decide +kernel

theorem step226452 : Forces 13 101 12 [1,6,0,4,9,0,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step319330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319331⟩, True.intro⟩, True.intro⟩, step319332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319334 : Forces 13 101 13 [1,6,0,4,9,0,8,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step319335 : Forces 13 101 13 [1,6,12,4,9,0,8,0,10,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319336 : Forces 13 101 13 [1,6,0,4,9,12,8,0,10,11,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step441684 : Forces 13 101 16 [1,6,0,4,9,0,8,12,10,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441685 : Forces 13 101 16 [1,6,15,4,9,0,8,12,10,11,3,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step441686 : Forces 13 101 16 [1,6,0,4,9,15,8,12,10,11,3,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step424826 : Forces 13 101 15 [1,6,0,4,9,0,8,12,10,11,3,2] [] Required := by
  refine splitGap ?_ step441684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441685⟩, True.intro⟩, True.intro⟩, step441686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388135 : Forces 13 101 14 [1,6,0,4,9,0,8,12,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424826
  decide +kernel

theorem step319337 : Forces 13 101 13 [1,6,0,4,9,0,8,12,10,11,3,2] [] Required := by
  refine advance 3 5 ?_ step388135
  decide +kernel

theorem step226453 : Forces 13 101 12 [1,6,0,4,9,0,8,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step319334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319335⟩, True.intro⟩, True.intro⟩, step319336⟩, True.intro⟩, step319337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148680 : Forces 13 101 11 [1,6,0,4,9,0,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step226449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226450⟩, True.intro⟩, True.intro⟩, step226451⟩, True.intro⟩, step226452⟩, True.intro⟩, step226453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148681 : Forces 13 101 11 [1,6,0,4,9,0,8,0,0,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step86981 : Forces 13 101 10 [1,6,0,4,9,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step148676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148677⟩, True.intro⟩, True.intro⟩, step148678⟩, True.intro⟩, step148679⟩, step148680⟩, step148681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148682 : Forces 13 101 11 [1,6,0,4,0,9,8,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step148683 : Forces 13 101 11 [1,6,10,4,0,9,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step226454 : Forces 13 101 12 [1,6,0,4,10,9,8,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step226455 : Forces 13 101 12 [1,6,11,4,10,9,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step226456 : Forces 13 101 12 [1,6,0,4,10,9,8,11,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step319338 : Forces 13 101 13 [1,6,0,4,10,9,8,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319339 : Forces 13 101 13 [1,6,12,4,10,9,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step319340 : Forces 13 101 13 [1,6,0,4,10,9,8,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step319341 : Forces 13 101 13 [1,6,0,4,10,9,8,0,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226457 : Forces 13 101 12 [1,6,0,4,10,9,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step319338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319340⟩, True.intro⟩, step319341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226458 : Forces 13 101 12 [1,6,0,4,10,9,8,0,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step148684 : Forces 13 101 11 [1,6,0,4,10,9,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step226454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226456⟩, step226457⟩, step226458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226459 : Forces 13 101 12 [1,6,0,4,0,9,8,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step226460 : Forces 13 101 12 [1,6,11,4,0,9,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step319342 : Forces 13 101 13 [1,6,0,4,11,9,8,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step319343 : Forces 13 101 13 [1,6,12,4,11,9,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step388136 : Forces 13 101 14 [1,6,0,4,11,9,8,10,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388137 : Forces 13 101 14 [1,6,13,4,11,9,8,10,12,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step388138 : Forces 13 101 14 [1,6,0,4,11,9,8,10,12,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step319344 : Forces 13 101 13 [1,6,0,4,11,9,8,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step388136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319345 : Forces 13 101 13 [1,6,0,4,11,9,8,10,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226461 : Forces 13 101 12 [1,6,0,4,11,9,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step319342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319344⟩, step319345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319346 : Forces 13 101 13 [1,6,0,4,0,9,8,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319347 : Forces 13 101 13 [1,6,12,4,0,9,8,10,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step319348 : Forces 13 101 13 [1,6,0,4,12,9,8,10,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step319349 : Forces 13 101 13 [1,6,0,4,0,9,8,10,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226462 : Forces 13 101 12 [1,6,0,4,0,9,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step319346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319347⟩, True.intro⟩, step319348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319350 : Forces 13 101 13 [1,6,0,4,0,9,8,10,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step319351 : Forces 13 101 13 [1,6,12,4,0,9,8,10,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319352 : Forces 13 101 13 [1,6,0,4,12,9,8,10,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step388139 : Forces 13 101 14 [1,6,0,4,0,9,8,10,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388140 : Forces 13 101 14 [1,6,13,4,0,9,8,10,12,11,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step388141 : Forces 13 101 14 [1,6,0,4,13,9,8,10,12,11,3,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step319353 : Forces 13 101 13 [1,6,0,4,0,9,8,10,12,11,3,2] [] Required := by
  refine splitGap ?_ step388139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388140⟩, True.intro⟩, step388141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226463 : Forces 13 101 12 [1,6,0,4,0,9,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step319350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319351⟩, True.intro⟩, step319352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148685 : Forces 13 101 11 [1,6,0,4,0,9,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step226459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226460⟩, True.intro⟩, step226461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226462⟩, step226463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226464 : Forces 13 101 12 [1,6,0,4,0,9,8,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step226465 : Forces 13 101 12 [1,6,11,4,0,9,8,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step319354 : Forces 13 101 13 [1,6,0,4,11,9,8,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319355 : Forces 13 101 13 [1,6,12,4,11,9,8,0,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step319356 : Forces 13 101 13 [1,6,0,4,11,9,8,12,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step319357 : Forces 13 101 13 [1,6,0,4,11,9,8,0,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226466 : Forces 13 101 12 [1,6,0,4,11,9,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step319354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319356⟩, True.intro⟩, step319357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319358 : Forces 13 101 13 [1,6,0,4,0,9,8,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319359 : Forces 13 101 13 [1,6,12,4,0,9,8,11,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step319360 : Forces 13 101 13 [1,6,0,4,12,9,8,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step319361 : Forces 13 101 13 [1,6,0,4,0,9,8,11,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226467 : Forces 13 101 12 [1,6,0,4,0,9,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step319358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319359⟩, True.intro⟩, step319360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319362 : Forces 13 101 13 [1,6,0,4,0,9,8,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step319363 : Forces 13 101 13 [1,6,12,4,0,9,8,0,10,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319364 : Forces 13 101 13 [1,6,0,4,12,9,8,0,10,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step388142 : Forces 13 101 14 [1,6,0,4,0,9,8,12,10,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388143 : Forces 13 101 14 [1,6,13,4,0,9,8,12,10,11,3,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step388144 : Forces 13 101 14 [1,6,0,4,13,9,8,12,10,11,3,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step319365 : Forces 13 101 13 [1,6,0,4,0,9,8,12,10,11,3,2] [] Required := by
  refine splitGap ?_ step388142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388143⟩, True.intro⟩, step388144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226468 : Forces 13 101 12 [1,6,0,4,0,9,8,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step319362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319363⟩, True.intro⟩, step319364⟩, True.intro⟩, True.intro⟩, step319365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148686 : Forces 13 101 11 [1,6,0,4,0,9,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step226464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226465⟩, True.intro⟩, step226466⟩, True.intro⟩, True.intro⟩, step226467⟩, True.intro⟩, step226468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226469 : Forces 13 101 12 [1,6,0,4,0,9,8,0,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step226470 : Forces 13 101 12 [1,6,11,4,0,9,8,0,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step226471 : Forces 13 101 12 [1,6,0,4,11,9,8,0,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step319366 : Forces 13 101 13 [1,6,0,4,0,9,8,11,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step319367 : Forces 13 101 13 [1,6,12,4,0,9,8,11,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step424827 : Forces 13 101 15 [1,6,0,4,12,9,8,11,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step424828 : Forces 13 101 15 [1,6,14,4,12,9,8,11,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step424829 : Forces 13 101 15 [1,6,0,4,12,9,8,11,14,10,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step388145 : Forces 13 101 14 [1,6,0,4,12,9,8,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step424827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319368 : Forces 13 101 13 [1,6,0,4,12,9,8,11,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388145
  decide +kernel

theorem step424830 : Forces 13 101 15 [1,6,0,4,0,9,8,11,12,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step424831 : Forces 13 101 15 [1,6,14,4,0,9,8,11,12,10,3,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step424832 : Forces 13 101 15 [1,6,0,4,14,9,8,11,12,10,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step388146 : Forces 13 101 14 [1,6,0,4,0,9,8,11,12,10,3,2] [] Required := by
  refine splitGap ?_ step424830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424831⟩, True.intro⟩, step424832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319369 : Forces 13 101 13 [1,6,0,4,0,9,8,11,12,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388146
  decide +kernel

theorem step226472 : Forces 13 101 12 [1,6,0,4,0,9,8,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step319366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319367⟩, True.intro⟩, step319368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319370 : Forces 13 101 13 [1,6,0,4,0,9,8,0,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step319371 : Forces 13 101 13 [1,6,12,4,0,9,8,0,11,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step319372 : Forces 13 101 13 [1,6,0,4,12,9,8,0,11,10,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step424833 : Forces 13 101 15 [1,6,0,4,0,9,8,12,11,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step424834 : Forces 13 101 15 [1,6,14,4,0,9,8,12,11,10,3,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step424835 : Forces 13 101 15 [1,6,0,4,14,9,8,12,11,10,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step388147 : Forces 13 101 14 [1,6,0,4,0,9,8,12,11,10,3,2] [] Required := by
  refine splitGap ?_ step424833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424834⟩, True.intro⟩, step424835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319373 : Forces 13 101 13 [1,6,0,4,0,9,8,12,11,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388147
  decide +kernel

theorem step226473 : Forces 13 101 12 [1,6,0,4,0,9,8,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step319370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319371⟩, True.intro⟩, step319372⟩, True.intro⟩, True.intro⟩, step319373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148687 : Forces 13 101 11 [1,6,0,4,0,9,8,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step226469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226470⟩, True.intro⟩, step226471⟩, True.intro⟩, True.intro⟩, step226472⟩, step226473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86982 : Forces 13 101 10 [1,6,0,4,0,9,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step148682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148683⟩, True.intro⟩, step148684⟩, True.intro⟩, True.intro⟩, step148685⟩, step148686⟩, step148687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148688 : Forces 13 101 11 [1,6,0,4,0,0,8,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step148689 : Forces 13 101 11 [1,6,10,4,0,0,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step226474 : Forces 13 101 12 [1,6,0,4,10,0,8,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step226475 : Forces 13 101 12 [1,6,11,4,10,0,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step319374 : Forces 13 101 13 [1,6,0,4,10,11,8,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step319375 : Forces 13 101 13 [1,6,12,4,10,11,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step319376 : Forces 13 101 13 [1,6,0,4,10,11,8,9,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step319377 : Forces 13 101 13 [1,6,0,4,10,11,8,9,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226476 : Forces 13 101 12 [1,6,0,4,10,11,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step319374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319376⟩, step319377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319378 : Forces 13 101 13 [1,6,0,4,10,0,8,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388148 : Forces 13 101 14 [1,6,12,4,10,0,8,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step388149 : Forces 13 101 14 [1,6,12,4,10,13,8,9,11,0,3,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step388150 : Forces 13 101 14 [1,6,12,4,10,0,8,9,11,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step319379 : Forces 13 101 13 [1,6,12,4,10,0,8,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step388148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319380 : Forces 13 101 13 [1,6,0,4,10,12,8,9,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step319381 : Forces 13 101 13 [1,6,0,4,10,0,8,9,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226477 : Forces 13 101 12 [1,6,0,4,10,0,8,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step319378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319379⟩, True.intro⟩, True.intro⟩, step319380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226478 : Forces 13 101 12 [1,6,0,4,10,0,8,9,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step148690 : Forces 13 101 11 [1,6,0,4,10,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step226474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226475⟩, True.intro⟩, True.intro⟩, step226476⟩, True.intro⟩, True.intro⟩, step226477⟩, step226478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226479 : Forces 13 101 12 [1,6,0,4,0,10,8,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step226480 : Forces 13 101 12 [1,6,11,4,0,10,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step319382 : Forces 13 101 13 [1,6,0,4,11,10,8,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step319383 : Forces 13 101 13 [1,6,12,4,11,10,8,9,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step319384 : Forces 13 101 13 [1,6,0,4,11,10,8,9,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step319385 : Forces 13 101 13 [1,6,0,4,11,10,8,9,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226481 : Forces 13 101 12 [1,6,0,4,11,10,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step319382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319384⟩, step319385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319386 : Forces 13 101 13 [1,6,0,4,0,10,8,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319387 : Forces 13 101 13 [1,6,12,4,0,10,8,9,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step388151 : Forces 13 101 14 [1,6,0,4,12,10,8,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388152 : Forces 13 101 14 [1,6,13,4,12,10,8,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step388153 : Forces 13 101 14 [1,6,0,4,12,10,8,9,11,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step319388 : Forces 13 101 13 [1,6,0,4,12,10,8,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step388151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319389 : Forces 13 101 13 [1,6,0,4,0,10,8,9,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226482 : Forces 13 101 12 [1,6,0,4,0,10,8,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step319386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319387⟩, True.intro⟩, step319388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319390 : Forces 13 101 13 [1,6,0,4,0,10,8,9,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step319391 : Forces 13 101 13 [1,6,12,4,0,10,8,9,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319392 : Forces 13 101 13 [1,6,0,4,12,10,8,9,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step388154 : Forces 13 101 14 [1,6,0,4,0,10,8,9,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388155 : Forces 13 101 14 [1,6,13,4,0,10,8,9,12,11,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step388156 : Forces 13 101 14 [1,6,0,4,13,10,8,9,12,11,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step319393 : Forces 13 101 13 [1,6,0,4,0,10,8,9,12,11,3,2] [] Required := by
  refine splitGap ?_ step388154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388155⟩, True.intro⟩, step388156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226483 : Forces 13 101 12 [1,6,0,4,0,10,8,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step319390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319391⟩, True.intro⟩, step319392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148691 : Forces 13 101 11 [1,6,0,4,0,10,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step226479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226480⟩, True.intro⟩, step226481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226482⟩, step226483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226484 : Forces 13 101 12 [1,6,0,4,0,0,8,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step226485 : Forces 13 101 12 [1,6,11,4,0,0,8,9,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step319394 : Forces 13 101 13 [1,6,0,4,11,0,8,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step319395 : Forces 13 101 13 [1,6,12,4,11,0,8,9,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step319396 : Forces 13 101 13 [1,6,0,4,11,12,8,9,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step319397 : Forces 13 101 13 [1,6,0,4,11,0,8,9,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226486 : Forces 13 101 12 [1,6,0,4,11,0,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step319394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319395⟩, True.intro⟩, True.intro⟩, step319396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226487 : Forces 13 101 12 [1,6,0,4,0,11,8,9,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step319398 : Forces 13 101 13 [1,6,0,4,0,0,8,9,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step319399 : Forces 13 101 13 [1,6,12,4,0,0,8,9,10,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319400 : Forces 13 101 13 [1,6,0,4,12,0,8,9,10,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step388157 : Forces 13 101 14 [1,6,0,4,0,12,8,9,10,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388158 : Forces 13 101 14 [1,6,13,4,0,12,8,9,10,11,3,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step388159 : Forces 13 101 14 [1,6,0,4,13,12,8,9,10,11,3,2] [] Required := by
  refine collision 4 7 7 11 33 ?_
  decide +kernel

theorem step319401 : Forces 13 101 13 [1,6,0,4,0,12,8,9,10,11,3,2] [] Required := by
  refine splitGap ?_ step388157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388158⟩, True.intro⟩, step388159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226488 : Forces 13 101 12 [1,6,0,4,0,0,8,9,10,11,3,2] [] Required := by
  refine splitGap ?_ step319398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319399⟩, True.intro⟩, step319400⟩, step319401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148692 : Forces 13 101 11 [1,6,0,4,0,0,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step226484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226485⟩, True.intro⟩, step226486⟩, step226487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226489 : Forces 13 101 12 [1,6,0,4,0,0,8,9,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step226490 : Forces 13 101 12 [1,6,11,4,0,0,8,9,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step226491 : Forces 13 101 12 [1,6,0,4,11,0,8,9,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step319402 : Forces 13 101 13 [1,6,0,4,0,11,8,9,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step319403 : Forces 13 101 13 [1,6,12,4,0,11,8,9,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step424836 : Forces 13 101 15 [1,6,0,4,12,11,8,9,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step424837 : Forces 13 101 15 [1,6,14,4,12,11,8,9,0,10,3,2] [] Required := by
  refine priced 2 [(2,p 0x4a52)] ?_
  decide +kernel

theorem step424838 : Forces 13 101 15 [1,6,0,4,12,11,8,9,14,10,3,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step388160 : Forces 13 101 14 [1,6,0,4,12,11,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step424836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319404 : Forces 13 101 13 [1,6,0,4,12,11,8,9,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388160
  decide +kernel

theorem step424839 : Forces 13 101 15 [1,6,0,4,0,11,8,9,12,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step424840 : Forces 13 101 15 [1,6,14,4,0,11,8,9,12,10,3,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step424841 : Forces 13 101 15 [1,6,0,4,14,11,8,9,12,10,3,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step388161 : Forces 13 101 14 [1,6,0,4,0,11,8,9,12,10,3,2] [] Required := by
  refine splitGap ?_ step424839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424840⟩, True.intro⟩, step424841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319405 : Forces 13 101 13 [1,6,0,4,0,11,8,9,12,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388161
  decide +kernel

theorem step226492 : Forces 13 101 12 [1,6,0,4,0,11,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step319402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319403⟩, True.intro⟩, step319404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319406 : Forces 13 101 13 [1,6,0,4,0,0,8,9,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step319407 : Forces 13 101 13 [1,6,12,4,0,0,8,9,11,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x4d11ca40a51852882942),(1,p 0x89e3148),(1,p 0x79a2948)] ?_
  decide +kernel

theorem step424842 : Forces 13 101 15 [1,6,0,4,12,0,8,9,11,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424843 : Forces 13 101 15 [1,6,14,4,12,0,8,9,11,10,3,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step424844 : Forces 13 101 15 [1,6,0,4,12,14,8,9,11,10,3,2] [] Required := by
  refine collision 4 6 8 12 26 ?_
  decide +kernel

theorem step388162 : Forces 13 101 14 [1,6,0,4,12,0,8,9,11,10,3,2] [] Required := by
  refine splitGap ?_ step424842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424843⟩, True.intro⟩, True.intro⟩, step424844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319408 : Forces 13 101 13 [1,6,0,4,12,0,8,9,11,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388162
  decide +kernel

theorem step319409 : Forces 13 101 13 [1,6,0,4,0,12,8,9,11,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step226493 : Forces 13 101 12 [1,6,0,4,0,0,8,9,11,10,3,2] [] Required := by
  refine splitGap ?_ step319406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319407⟩, True.intro⟩, step319408⟩, step319409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148693 : Forces 13 101 11 [1,6,0,4,0,0,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step226489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226490⟩, True.intro⟩, step226491⟩, step226492⟩, True.intro⟩, True.intro⟩, step226493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86983 : Forces 13 101 10 [1,6,0,4,0,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step148688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148689⟩, True.intro⟩, step148690⟩, step148691⟩, True.intro⟩, True.intro⟩, step148692⟩, step148693⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
