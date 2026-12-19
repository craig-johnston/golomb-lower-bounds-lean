import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88908 : Forces 13 101 10 [1,7,0,6,0,0,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step151483 : Forces 13 101 11 [1,7,9,6,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step151484 : Forces 13 101 11 [1,7,9,6,10,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step231377 : Forces 13 101 12 [1,7,9,6,0,10,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step231378 : Forces 13 101 12 [1,7,9,6,11,10,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step231379 : Forces 13 101 12 [1,7,9,6,0,10,4,11,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step325694 : Forces 13 101 13 [1,7,9,6,0,10,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325695 : Forces 13 101 13 [1,7,9,6,12,10,4,0,11,0,3,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step325696 : Forces 13 101 13 [1,7,9,6,0,10,4,12,11,0,3,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step325697 : Forces 13 101 13 [1,7,9,6,0,10,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231380 : Forces 13 101 12 [1,7,9,6,0,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325695⟩, True.intro⟩, True.intro⟩, step325696⟩, True.intro⟩, step325697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231381 : Forces 13 101 12 [1,7,9,6,0,10,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151485 : Forces 13 101 11 [1,7,9,6,0,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231378⟩, True.intro⟩, True.intro⟩, step231379⟩, step231380⟩, step231381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151486 : Forces 13 101 11 [1,7,9,6,0,0,4,10,0,0,3,2] [] Required := by
  refine priced 10000 [(1667,p 0x65325281293913452902946),(1666,p 0x32992940949c7962948)] ?_
  decide +kernel

theorem step231382 : Forces 13 101 12 [1,7,9,6,0,0,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step231383 : Forces 13 101 12 [1,7,9,6,11,0,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step231384 : Forces 13 101 12 [1,7,9,6,0,11,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step231385 : Forces 13 101 12 [1,7,9,6,0,0,4,11,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step231386 : Forces 13 101 12 [1,7,9,6,0,0,4,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151487 : Forces 13 101 11 [1,7,9,6,0,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step231382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231383⟩, step231384⟩, True.intro⟩, step231385⟩, True.intro⟩, step231386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151488 : Forces 13 101 11 [1,7,9,6,0,0,4,0,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step88909 : Forces 13 101 10 [1,7,9,6,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151484⟩, step151485⟩, True.intro⟩, step151486⟩, step151487⟩, step151488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151489 : Forces 13 101 11 [1,7,0,6,9,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step151490 : Forces 13 101 11 [1,7,10,6,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step231387 : Forces 13 101 12 [1,7,0,6,9,10,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step231388 : Forces 13 101 12 [1,7,11,6,9,10,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step231389 : Forces 13 101 12 [1,7,0,6,9,10,4,11,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step325698 : Forces 13 101 13 [1,7,0,6,9,10,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325699 : Forces 13 101 13 [1,7,12,6,9,10,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step325700 : Forces 13 101 13 [1,7,0,6,9,10,4,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step325701 : Forces 13 101 13 [1,7,0,6,9,10,4,0,11,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step231390 : Forces 13 101 12 [1,7,0,6,9,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325700⟩, True.intro⟩, step325701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231391 : Forces 13 101 12 [1,7,0,6,9,10,4,0,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151491 : Forces 13 101 11 [1,7,0,6,9,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231389⟩, step231390⟩, step231391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231392 : Forces 13 101 12 [1,7,0,6,9,0,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step325702 : Forces 13 101 13 [1,7,11,6,9,0,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step325703 : Forces 13 101 13 [1,7,11,6,9,12,4,10,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step325704 : Forces 13 101 13 [1,7,11,6,9,0,4,10,12,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step325705 : Forces 13 101 13 [1,7,11,6,9,0,4,10,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231393 : Forces 13 101 12 [1,7,11,6,9,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step325702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325703⟩, True.intro⟩, True.intro⟩, step325704⟩, step325705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231394 : Forces 13 101 12 [1,7,0,6,9,11,4,10,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step325706 : Forces 13 101 13 [1,7,0,6,9,0,4,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step325707 : Forces 13 101 13 [1,7,12,6,9,0,4,10,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step325708 : Forces 13 101 13 [1,7,0,6,9,12,4,10,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step325709 : Forces 13 101 13 [1,7,0,6,9,0,4,10,11,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step231395 : Forces 13 101 12 [1,7,0,6,9,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step325706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325707⟩, True.intro⟩, True.intro⟩, step325708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231396 : Forces 13 101 12 [1,7,0,6,9,0,4,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151492 : Forces 13 101 11 [1,7,0,6,9,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step231392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231393⟩, True.intro⟩, True.intro⟩, step231394⟩, True.intro⟩, True.intro⟩, step231395⟩, step231396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231397 : Forces 13 101 12 [1,7,0,6,9,0,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325710 : Forces 13 101 13 [1,7,11,6,9,0,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325711 : Forces 13 101 13 [1,7,11,6,9,12,4,0,10,0,3,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step325712 : Forces 13 101 13 [1,7,11,6,9,0,4,12,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step325713 : Forces 13 101 13 [1,7,11,6,9,0,4,0,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231398 : Forces 13 101 12 [1,7,11,6,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325711⟩, True.intro⟩, step325712⟩, True.intro⟩, step325713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231399 : Forces 13 101 12 [1,7,0,6,9,11,4,0,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step231400 : Forces 13 101 12 [1,7,0,6,9,0,4,11,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step325714 : Forces 13 101 13 [1,7,0,6,9,0,4,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325715 : Forces 13 101 13 [1,7,12,6,9,0,4,0,10,11,3,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step325716 : Forces 13 101 13 [1,7,0,6,9,12,4,0,10,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step325717 : Forces 13 101 13 [1,7,0,6,9,0,4,12,10,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step231401 : Forces 13 101 12 [1,7,0,6,9,0,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step325714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325715⟩, True.intro⟩, True.intro⟩, step325716⟩, True.intro⟩, step325717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151493 : Forces 13 101 11 [1,7,0,6,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step231397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231398⟩, True.intro⟩, True.intro⟩, step231399⟩, True.intro⟩, step231400⟩, True.intro⟩, step231401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151494 : Forces 13 101 11 [1,7,0,6,9,0,4,0,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step88910 : Forces 13 101 10 [1,7,0,6,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151490⟩, True.intro⟩, True.intro⟩, step151491⟩, True.intro⟩, step151492⟩, step151493⟩, step151494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151495 : Forces 13 101 11 [1,7,0,6,0,9,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step231402 : Forces 13 101 12 [1,7,10,6,0,9,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step231403 : Forces 13 101 12 [1,7,10,6,11,9,4,0,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step231404 : Forces 13 101 12 [1,7,10,6,0,9,4,11,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step325718 : Forces 13 101 13 [1,7,10,6,0,9,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325719 : Forces 13 101 13 [1,7,10,6,12,9,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step325720 : Forces 13 101 13 [1,7,10,6,0,9,4,12,11,0,3,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step325721 : Forces 13 101 13 [1,7,10,6,0,9,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231405 : Forces 13 101 12 [1,7,10,6,0,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325719⟩, True.intro⟩, True.intro⟩, step325720⟩, True.intro⟩, step325721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231406 : Forces 13 101 12 [1,7,10,6,0,9,4,0,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step151496 : Forces 13 101 11 [1,7,10,6,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231403⟩, True.intro⟩, True.intro⟩, step231404⟩, step231405⟩, step231406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231407 : Forces 13 101 12 [1,7,0,6,10,9,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step231408 : Forces 13 101 12 [1,7,11,6,10,9,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step325722 : Forces 13 101 13 [1,7,0,6,10,9,4,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325723 : Forces 13 101 13 [1,7,12,6,10,9,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step325724 : Forces 13 101 13 [1,7,0,6,10,9,4,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step325725 : Forces 13 101 13 [1,7,0,6,10,9,4,11,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231409 : Forces 13 101 12 [1,7,0,6,10,9,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step325722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325724⟩, step325725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325726 : Forces 13 101 13 [1,7,0,6,10,9,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325727 : Forces 13 101 13 [1,7,12,6,10,9,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step325728 : Forces 13 101 13 [1,7,0,6,10,9,4,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step325729 : Forces 13 101 13 [1,7,0,6,10,9,4,0,11,12,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step231410 : Forces 13 101 12 [1,7,0,6,10,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325728⟩, True.intro⟩, step325729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231411 : Forces 13 101 12 [1,7,0,6,10,9,4,0,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step151497 : Forces 13 101 11 [1,7,0,6,10,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231409⟩, step231410⟩, step231411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231412 : Forces 13 101 12 [1,7,0,6,0,9,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step325730 : Forces 13 101 13 [1,7,11,6,0,9,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step325731 : Forces 13 101 13 [1,7,11,6,12,9,4,10,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step442551 : Forces 13 101 16 [1,7,11,6,0,9,4,10,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step442552 : Forces 13 101 16 [1,7,11,6,15,9,4,10,12,0,3,2] [] Required := by
  refine collision 1 4 4 6 24 ?_
  decide +kernel

theorem step442553 : Forces 13 101 16 [1,7,11,6,0,9,4,10,12,15,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step427114 : Forces 13 101 15 [1,7,11,6,0,9,4,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step442551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392155 : Forces 13 101 14 [1,7,11,6,0,9,4,10,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step427114
  decide +kernel

theorem step325732 : Forces 13 101 13 [1,7,11,6,0,9,4,10,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392155
  decide +kernel

theorem step325733 : Forces 13 101 13 [1,7,11,6,0,9,4,10,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231413 : Forces 13 101 12 [1,7,11,6,0,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step325730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325732⟩, step325733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325734 : Forces 13 101 13 [1,7,0,6,11,9,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325735 : Forces 13 101 13 [1,7,12,6,11,9,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step325736 : Forces 13 101 13 [1,7,0,6,11,9,4,10,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step325737 : Forces 13 101 13 [1,7,0,6,11,9,4,10,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231414 : Forces 13 101 12 [1,7,0,6,11,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step325734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325736⟩, step325737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325738 : Forces 13 101 13 [1,7,0,6,0,9,4,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325739 : Forces 13 101 13 [1,7,12,6,0,9,4,10,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step325740 : Forces 13 101 13 [1,7,0,6,12,9,4,10,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step325741 : Forces 13 101 13 [1,7,0,6,0,9,4,10,11,12,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step231415 : Forces 13 101 12 [1,7,0,6,0,9,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step325738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325739⟩, True.intro⟩, step325740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231416 : Forces 13 101 12 [1,7,0,6,0,9,4,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151498 : Forces 13 101 11 [1,7,0,6,0,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step231412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231413⟩, True.intro⟩, step231414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231415⟩, step231416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231417 : Forces 13 101 12 [1,7,0,6,0,9,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step325742 : Forces 13 101 13 [1,7,11,6,0,9,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325743 : Forces 13 101 13 [1,7,11,6,12,9,4,0,10,0,3,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step325744 : Forces 13 101 13 [1,7,11,6,0,9,4,12,10,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step325745 : Forces 13 101 13 [1,7,11,6,0,9,4,0,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231418 : Forces 13 101 12 [1,7,11,6,0,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325743⟩, True.intro⟩, True.intro⟩, step325744⟩, True.intro⟩, step325745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325746 : Forces 13 101 13 [1,7,0,6,11,9,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325747 : Forces 13 101 13 [1,7,12,6,11,9,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step325748 : Forces 13 101 13 [1,7,0,6,11,9,4,12,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step325749 : Forces 13 101 13 [1,7,0,6,11,9,4,0,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231419 : Forces 13 101 12 [1,7,0,6,11,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325748⟩, True.intro⟩, step325749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325750 : Forces 13 101 13 [1,7,0,6,0,9,4,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325751 : Forces 13 101 13 [1,7,12,6,0,9,4,11,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step325752 : Forces 13 101 13 [1,7,0,6,12,9,4,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step325753 : Forces 13 101 13 [1,7,0,6,0,9,4,11,10,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231420 : Forces 13 101 12 [1,7,0,6,0,9,4,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step325750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325751⟩, True.intro⟩, step325752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325754 : Forces 13 101 13 [1,7,0,6,0,9,4,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step325755 : Forces 13 101 13 [1,7,12,6,0,9,4,0,10,11,3,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step325756 : Forces 13 101 13 [1,7,0,6,12,9,4,0,10,11,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step325757 : Forces 13 101 13 [1,7,0,6,0,9,4,12,10,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step231421 : Forces 13 101 12 [1,7,0,6,0,9,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step325754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325755⟩, True.intro⟩, step325756⟩, True.intro⟩, True.intro⟩, step325757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151499 : Forces 13 101 11 [1,7,0,6,0,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step231417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231418⟩, True.intro⟩, step231419⟩, True.intro⟩, True.intro⟩, step231420⟩, True.intro⟩, step231421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151500 : Forces 13 101 11 [1,7,0,6,0,9,4,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88911 : Forces 13 101 10 [1,7,0,6,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151496⟩, True.intro⟩, step151497⟩, True.intro⟩, True.intro⟩, step151498⟩, step151499⟩, step151500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151501 : Forces 13 101 11 [1,7,0,6,0,0,4,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step231422 : Forces 13 101 12 [1,7,10,6,0,0,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step231423 : Forces 13 101 12 [1,7,10,6,11,0,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step231424 : Forces 13 101 12 [1,7,10,6,0,11,4,9,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step231425 : Forces 13 101 12 [1,7,10,6,0,0,4,9,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step231426 : Forces 13 101 12 [1,7,10,6,0,0,4,9,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step151502 : Forces 13 101 11 [1,7,10,6,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step231422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231423⟩, step231424⟩, True.intro⟩, True.intro⟩, step231425⟩, step231426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231427 : Forces 13 101 12 [1,7,0,6,10,0,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step325758 : Forces 13 101 13 [1,7,11,6,10,0,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step325759 : Forces 13 101 13 [1,7,11,6,10,12,4,9,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step325760 : Forces 13 101 13 [1,7,11,6,10,0,4,9,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step325761 : Forces 13 101 13 [1,7,11,6,10,0,4,9,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231428 : Forces 13 101 12 [1,7,11,6,10,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step325758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325759⟩, True.intro⟩, True.intro⟩, step325760⟩, step325761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325762 : Forces 13 101 13 [1,7,0,6,10,11,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325763 : Forces 13 101 13 [1,7,12,6,10,11,4,9,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step325764 : Forces 13 101 13 [1,7,0,6,10,11,4,9,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step325765 : Forces 13 101 13 [1,7,0,6,10,11,4,9,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231429 : Forces 13 101 12 [1,7,0,6,10,11,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step325762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325764⟩, step325765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325766 : Forces 13 101 13 [1,7,0,6,10,0,4,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step325767 : Forces 13 101 13 [1,7,12,6,10,0,4,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step325768 : Forces 13 101 13 [1,7,0,6,10,12,4,9,11,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step325769 : Forces 13 101 13 [1,7,0,6,10,0,4,9,11,12,3,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step231430 : Forces 13 101 12 [1,7,0,6,10,0,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step325766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325767⟩, True.intro⟩, True.intro⟩, step325768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231431 : Forces 13 101 12 [1,7,0,6,10,0,4,9,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step151503 : Forces 13 101 11 [1,7,0,6,10,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step231427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231428⟩, True.intro⟩, True.intro⟩, step231429⟩, True.intro⟩, True.intro⟩, step231430⟩, step231431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231432 : Forces 13 101 12 [1,7,0,6,0,10,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step325770 : Forces 13 101 13 [1,7,11,6,0,10,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step325771 : Forces 13 101 13 [1,7,11,6,12,10,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step325772 : Forces 13 101 13 [1,7,11,6,0,10,4,9,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step325773 : Forces 13 101 13 [1,7,11,6,0,10,4,9,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231433 : Forces 13 101 12 [1,7,11,6,0,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step325770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325772⟩, step325773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325774 : Forces 13 101 13 [1,7,0,6,11,10,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325775 : Forces 13 101 13 [1,7,12,6,11,10,4,9,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step325776 : Forces 13 101 13 [1,7,0,6,11,10,4,9,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step325777 : Forces 13 101 13 [1,7,0,6,11,10,4,9,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231434 : Forces 13 101 12 [1,7,0,6,11,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step325774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325776⟩, step325777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325778 : Forces 13 101 13 [1,7,0,6,0,10,4,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325779 : Forces 13 101 13 [1,7,12,6,0,10,4,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step442554 : Forces 13 101 16 [1,7,0,6,12,10,4,9,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442555 : Forces 13 101 16 [1,7,15,6,12,10,4,9,11,0,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step442556 : Forces 13 101 16 [1,7,0,6,12,10,4,9,11,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step427115 : Forces 13 101 15 [1,7,0,6,12,10,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step442554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392156 : Forces 13 101 14 [1,7,0,6,12,10,4,9,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step427115
  decide +kernel

theorem step325780 : Forces 13 101 13 [1,7,0,6,12,10,4,9,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step392156
  decide +kernel

theorem step325781 : Forces 13 101 13 [1,7,0,6,0,10,4,9,11,12,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step231435 : Forces 13 101 12 [1,7,0,6,0,10,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step325778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325779⟩, True.intro⟩, step325780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231436 : Forces 13 101 12 [1,7,0,6,0,10,4,9,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151504 : Forces 13 101 11 [1,7,0,6,0,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step231432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231433⟩, True.intro⟩, step231434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231435⟩, step231436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231437 : Forces 13 101 12 [1,7,0,6,0,0,4,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step231438 : Forces 13 101 12 [1,7,11,6,0,0,4,9,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step325782 : Forces 13 101 13 [1,7,0,6,11,0,4,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step325783 : Forces 13 101 13 [1,7,12,6,11,0,4,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step325784 : Forces 13 101 13 [1,7,0,6,11,12,4,9,10,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step325785 : Forces 13 101 13 [1,7,0,6,11,0,4,9,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231439 : Forces 13 101 12 [1,7,0,6,11,0,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step325782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325783⟩, True.intro⟩, True.intro⟩, step325784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325786 : Forces 13 101 13 [1,7,0,6,0,11,4,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325787 : Forces 13 101 13 [1,7,12,6,0,11,4,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step325788 : Forces 13 101 13 [1,7,0,6,12,11,4,9,10,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step325789 : Forces 13 101 13 [1,7,0,6,0,11,4,9,10,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231440 : Forces 13 101 12 [1,7,0,6,0,11,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step325786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325787⟩, True.intro⟩, step325788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231441 : Forces 13 101 12 [1,7,0,6,0,0,4,9,10,11,3,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step151505 : Forces 13 101 11 [1,7,0,6,0,0,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step231437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231438⟩, True.intro⟩, step231439⟩, step231440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151506 : Forces 13 101 11 [1,7,0,6,0,0,4,9,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step88912 : Forces 13 101 10 [1,7,0,6,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step151501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151502⟩, True.intro⟩, step151503⟩, step151504⟩, True.intro⟩, True.intro⟩, step151505⟩, step151506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151507 : Forces 13 101 11 [1,7,0,6,0,0,4,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step231442 : Forces 13 101 12 [1,7,10,6,0,0,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step231443 : Forces 13 101 12 [1,7,10,6,11,0,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step325790 : Forces 13 101 13 [1,7,10,6,0,11,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325791 : Forces 13 101 13 [1,7,10,6,12,11,4,0,9,0,3,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step325792 : Forces 13 101 13 [1,7,10,6,0,11,4,12,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step325793 : Forces 13 101 13 [1,7,10,6,0,11,4,0,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231444 : Forces 13 101 12 [1,7,10,6,0,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325791⟩, True.intro⟩, True.intro⟩, step325792⟩, True.intro⟩, step325793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231445 : Forces 13 101 12 [1,7,10,6,0,0,4,11,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step231446 : Forces 13 101 12 [1,7,10,6,0,0,4,0,9,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step151508 : Forces 13 101 11 [1,7,10,6,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step231442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231443⟩, step231444⟩, True.intro⟩, step231445⟩, True.intro⟩, step231446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231447 : Forces 13 101 12 [1,7,0,6,10,0,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325794 : Forces 13 101 13 [1,7,11,6,10,0,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325795 : Forces 13 101 13 [1,7,11,6,10,12,4,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step325796 : Forces 13 101 13 [1,7,11,6,10,0,4,12,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step325797 : Forces 13 101 13 [1,7,11,6,10,0,4,0,9,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231448 : Forces 13 101 12 [1,7,11,6,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325795⟩, True.intro⟩, step325796⟩, True.intro⟩, step325797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325798 : Forces 13 101 13 [1,7,0,6,10,11,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325799 : Forces 13 101 13 [1,7,12,6,10,11,4,0,9,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step325800 : Forces 13 101 13 [1,7,0,6,10,11,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step325801 : Forces 13 101 13 [1,7,0,6,10,11,4,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231449 : Forces 13 101 12 [1,7,0,6,10,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325800⟩, True.intro⟩, step325801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325802 : Forces 13 101 13 [1,7,0,6,10,0,4,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step325803 : Forces 13 101 13 [1,7,12,6,10,0,4,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step325804 : Forces 13 101 13 [1,7,0,6,10,12,4,11,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step325805 : Forces 13 101 13 [1,7,0,6,10,0,4,11,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231450 : Forces 13 101 12 [1,7,0,6,10,0,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step325802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325803⟩, True.intro⟩, True.intro⟩, step325804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231451 : Forces 13 101 12 [1,7,0,6,10,0,4,0,9,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step151509 : Forces 13 101 11 [1,7,0,6,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step231447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231448⟩, True.intro⟩, True.intro⟩, step231449⟩, True.intro⟩, step231450⟩, True.intro⟩, step231451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231452 : Forces 13 101 12 [1,7,0,6,0,10,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step325806 : Forces 13 101 13 [1,7,11,6,0,10,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325807 : Forces 13 101 13 [1,7,11,6,12,10,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step325808 : Forces 13 101 13 [1,7,11,6,0,10,4,12,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step325809 : Forces 13 101 13 [1,7,11,6,0,10,4,0,9,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231453 : Forces 13 101 12 [1,7,11,6,0,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325807⟩, True.intro⟩, True.intro⟩, step325808⟩, True.intro⟩, step325809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325810 : Forces 13 101 13 [1,7,0,6,11,10,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325811 : Forces 13 101 13 [1,7,12,6,11,10,4,0,9,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step325812 : Forces 13 101 13 [1,7,0,6,11,10,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step325813 : Forces 13 101 13 [1,7,0,6,11,10,4,0,9,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231454 : Forces 13 101 12 [1,7,0,6,11,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325812⟩, True.intro⟩, step325813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325814 : Forces 13 101 13 [1,7,0,6,0,10,4,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325815 : Forces 13 101 13 [1,7,12,6,0,10,4,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step392157 : Forces 13 101 14 [1,7,0,6,12,10,4,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392158 : Forces 13 101 14 [1,7,13,6,12,10,4,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step392159 : Forces 13 101 14 [1,7,0,6,12,10,4,11,9,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step325816 : Forces 13 101 13 [1,7,0,6,12,10,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step392157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325817 : Forces 13 101 13 [1,7,0,6,0,10,4,11,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231455 : Forces 13 101 12 [1,7,0,6,0,10,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step325814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325815⟩, True.intro⟩, step325816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231456 : Forces 13 101 12 [1,7,0,6,0,10,4,0,9,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151510 : Forces 13 101 11 [1,7,0,6,0,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step231452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231453⟩, True.intro⟩, step231454⟩, True.intro⟩, True.intro⟩, step231455⟩, True.intro⟩, step231456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231457 : Forces 13 101 12 [1,7,0,6,0,0,4,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step231458 : Forces 13 101 12 [1,7,11,6,0,0,4,10,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step325818 : Forces 13 101 13 [1,7,0,6,11,0,4,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step325819 : Forces 13 101 13 [1,7,12,6,11,0,4,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step325820 : Forces 13 101 13 [1,7,0,6,11,12,4,10,9,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step325821 : Forces 13 101 13 [1,7,0,6,11,0,4,10,9,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231459 : Forces 13 101 12 [1,7,0,6,11,0,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step325818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325819⟩, True.intro⟩, True.intro⟩, step325820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325822 : Forces 13 101 13 [1,7,0,6,0,11,4,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325823 : Forces 13 101 13 [1,7,12,6,0,11,4,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step325824 : Forces 13 101 13 [1,7,0,6,12,11,4,10,9,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step325825 : Forces 13 101 13 [1,7,0,6,0,11,4,10,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231460 : Forces 13 101 12 [1,7,0,6,0,11,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step325822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325823⟩, True.intro⟩, step325824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231461 : Forces 13 101 12 [1,7,0,6,0,0,4,10,9,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151511 : Forces 13 101 11 [1,7,0,6,0,0,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step231457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231458⟩, True.intro⟩, step231459⟩, step231460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231462 : Forces 13 101 12 [1,7,0,6,0,0,4,0,9,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step231463 : Forces 13 101 12 [1,7,11,6,0,0,4,0,9,10,3,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step325826 : Forces 13 101 13 [1,7,0,6,11,0,4,0,9,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325827 : Forces 13 101 13 [1,7,12,6,11,0,4,0,9,10,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step427116 : Forces 13 101 15 [1,7,0,6,11,12,4,0,9,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step427117 : Forces 13 101 15 [1,7,14,6,11,12,4,0,9,10,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step427118 : Forces 13 101 15 [1,7,0,6,11,12,4,14,9,10,3,2] [] Required := by
  refine collision 3 7 7 10 33 ?_
  decide +kernel

theorem step392160 : Forces 13 101 14 [1,7,0,6,11,12,4,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step427116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325828 : Forces 13 101 13 [1,7,0,6,11,12,4,0,9,10,3,2] [] Required := by
  refine advance 9 11 ?_ step392160
  decide +kernel

theorem step325829 : Forces 13 101 13 [1,7,0,6,11,0,4,12,9,10,3,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step231464 : Forces 13 101 12 [1,7,0,6,11,0,4,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step325826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325827⟩, True.intro⟩, True.intro⟩, step325828⟩, True.intro⟩, step325829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231465 : Forces 13 101 12 [1,7,0,6,0,11,4,0,9,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step231466 : Forces 13 101 12 [1,7,0,6,0,0,4,11,9,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step151512 : Forces 13 101 11 [1,7,0,6,0,0,4,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step231462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231463⟩, True.intro⟩, step231464⟩, step231465⟩, True.intro⟩, step231466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88913 : Forces 13 101 10 [1,7,0,6,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step151507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151508⟩, True.intro⟩, step151509⟩, step151510⟩, True.intro⟩, step151511⟩, True.intro⟩, step151512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151513 : Forces 13 101 11 [1,7,0,6,0,0,4,0,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step151514 : Forces 13 101 11 [1,7,10,6,0,0,4,0,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x1544841c7962948)] ?_
  decide +kernel

theorem step231467 : Forces 13 101 12 [1,7,0,6,10,0,4,0,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step231468 : Forces 13 101 12 [1,7,11,6,10,0,4,0,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x65325071e398a),(2,p 0x1344841c398c)] ?_
  decide +kernel

theorem step231469 : Forces 13 101 12 [1,7,0,6,10,11,4,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step231470 : Forces 13 101 12 [1,7,0,6,10,0,4,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step392161 : Forces 13 101 14 [1,7,0,6,10,0,4,0,11,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step392162 : Forces 13 101 14 [1,7,13,6,10,0,4,0,11,9,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step392163 : Forces 13 101 14 [1,7,0,6,10,13,4,0,11,9,3,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step442557 : Forces 13 101 16 [1,7,0,6,10,0,4,13,11,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442558 : Forces 13 101 16 [1,7,15,6,10,0,4,13,11,9,3,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step442559 : Forces 13 101 16 [1,7,0,6,10,15,4,13,11,9,3,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step427119 : Forces 13 101 15 [1,7,0,6,10,0,4,13,11,9,3,2] [] Required := by
  refine splitGap ?_ step442557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442558⟩, True.intro⟩, True.intro⟩, step442559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392164 : Forces 13 101 14 [1,7,0,6,10,0,4,13,11,9,3,2] [] Required := by
  refine advance 9 12 ?_ step427119
  decide +kernel

theorem step325830 : Forces 13 101 13 [1,7,0,6,10,0,4,0,11,9,3,2] [] Required := by
  refine splitGap ?_ step392161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392162⟩, True.intro⟩, True.intro⟩, step392163⟩, True.intro⟩, step392164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231471 : Forces 13 101 12 [1,7,0,6,10,0,4,0,11,9,3,2] [] Required := by
  refine advance 9 11 ?_ step325830
  decide +kernel

theorem step151515 : Forces 13 101 11 [1,7,0,6,10,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step231467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231468⟩, True.intro⟩, True.intro⟩, step231469⟩, True.intro⟩, step231470⟩, step231471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151516 : Forces 13 101 11 [1,7,0,6,0,10,4,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step151517 : Forces 13 101 11 [1,7,0,6,0,0,4,10,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step231472 : Forces 13 101 12 [1,7,0,6,0,0,4,0,10,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step231473 : Forces 13 101 12 [1,7,11,6,0,0,4,0,10,9,3,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step392165 : Forces 13 101 14 [1,7,0,6,11,0,4,0,10,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step392166 : Forces 13 101 14 [1,7,13,6,11,0,4,0,10,9,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step392167 : Forces 13 101 14 [1,7,0,6,11,13,4,0,10,9,3,2] [] Required := by
  refine collision 4 6 8 12 24 ?_
  decide +kernel

theorem step392168 : Forces 13 101 14 [1,7,0,6,11,0,4,13,10,9,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step325831 : Forces 13 101 13 [1,7,0,6,11,0,4,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step392165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392166⟩, True.intro⟩, True.intro⟩, step392167⟩, True.intro⟩, step392168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231474 : Forces 13 101 12 [1,7,0,6,11,0,4,0,10,9,3,2] [] Required := by
  refine advance 9 11 ?_ step325831
  decide +kernel

theorem step392169 : Forces 13 101 14 [1,7,0,6,0,11,4,0,10,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step392170 : Forces 13 101 14 [1,7,13,6,0,11,4,0,10,9,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step392171 : Forces 13 101 14 [1,7,0,6,13,11,4,0,10,9,3,2] [] Required := by
  refine collision 4 6 8 12 24 ?_
  decide +kernel

theorem step392172 : Forces 13 101 14 [1,7,0,6,0,11,4,13,10,9,3,2] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step325832 : Forces 13 101 13 [1,7,0,6,0,11,4,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step392169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392170⟩, True.intro⟩, step392171⟩, True.intro⟩, True.intro⟩, step392172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231475 : Forces 13 101 12 [1,7,0,6,0,11,4,0,10,9,3,2] [] Required := by
  refine advance 9 11 ?_ step325832
  decide +kernel

theorem step231476 : Forces 13 101 12 [1,7,0,6,0,0,4,11,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step151518 : Forces 13 101 11 [1,7,0,6,0,0,4,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step231472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231473⟩, True.intro⟩, step231474⟩, step231475⟩, True.intro⟩, step231476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88914 : Forces 13 101 10 [1,7,0,6,0,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step151513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151514⟩, True.intro⟩, step151515⟩, step151516⟩, True.intro⟩, step151517⟩, step151518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42836 : Forces 13 101 9 [1,7,0,6,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88909⟩, True.intro⟩, step88910⟩, step88911⟩, True.intro⟩, step88912⟩, step88913⟩, step88914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19254 : Forces 13 101 8 [1,7,0,6,0,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42836
  decide +kernel

end Pure13L101
