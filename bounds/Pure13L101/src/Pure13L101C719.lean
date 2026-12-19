import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65996 : Forces 13 101 10 [1,7,0,6,0,0,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step121149 : Forces 13 101 11 [1,7,9,6,0,0,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step121150 : Forces 13 101 11 [1,7,9,6,10,0,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step121151 : Forces 13 101 11 [1,7,9,6,0,10,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0x6594c941c420c3c62902946),(667,p 0x329a64a0e21061a2948)] ?_
  decide +kernel

theorem step121152 : Forces 13 101 11 [1,7,9,6,0,0,4,10,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x65325281293913452902946),(1666,p 0x194c94a07962948)] ?_
  decide +kernel

theorem step193093 : Forces 13 101 12 [1,7,9,6,0,0,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step193094 : Forces 13 101 12 [1,7,9,6,11,0,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step193095 : Forces 13 101 12 [1,7,9,6,0,11,4,0,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step193096 : Forces 13 101 12 [1,7,9,6,0,0,4,11,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step193097 : Forces 13 101 12 [1,7,9,6,0,0,4,0,10,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121153 : Forces 13 101 11 [1,7,9,6,0,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step193093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193094⟩, step193095⟩, True.intro⟩, step193096⟩, True.intro⟩, step193097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121154 : Forces 13 101 11 [1,7,9,6,0,0,4,0,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step65997 : Forces 13 101 10 [1,7,9,6,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step121149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121150⟩, step121151⟩, True.intro⟩, step121152⟩, step121153⟩, step121154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121155 : Forces 13 101 11 [1,7,0,6,9,0,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step121156 : Forces 13 101 11 [1,7,10,6,9,0,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step193098 : Forces 13 101 12 [1,7,0,6,9,10,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step193099 : Forces 13 101 12 [1,7,11,6,9,10,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step193100 : Forces 13 101 12 [1,7,0,6,9,10,4,11,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step281451 : Forces 13 101 13 [1,7,0,6,9,10,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281452 : Forces 13 101 13 [1,7,12,6,9,10,4,0,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step281453 : Forces 13 101 13 [1,7,0,6,9,10,4,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step281454 : Forces 13 101 13 [1,7,0,6,9,10,4,0,11,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step193101 : Forces 13 101 12 [1,7,0,6,9,10,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step281451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281453⟩, True.intro⟩, step281454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193102 : Forces 13 101 12 [1,7,0,6,9,10,4,0,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x194c941c420c2c418820c2),(1,p 0x1344841c18c6),(1,p 0x264210)] ?_
  decide +kernel

theorem step121157 : Forces 13 101 11 [1,7,0,6,9,10,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step193098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193100⟩, step193101⟩, step193102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193103 : Forces 13 101 12 [1,7,0,6,9,0,4,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step281455 : Forces 13 101 13 [1,7,11,6,9,0,4,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step281456 : Forces 13 101 13 [1,7,11,6,9,12,4,10,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step281457 : Forces 13 101 13 [1,7,11,6,9,0,4,10,12,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step281458 : Forces 13 101 13 [1,7,11,6,9,0,4,10,0,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193104 : Forces 13 101 12 [1,7,11,6,9,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step281455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281456⟩, True.intro⟩, True.intro⟩, step281457⟩, step281458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193105 : Forces 13 101 12 [1,7,0,6,9,11,4,10,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step281459 : Forces 13 101 13 [1,7,0,6,9,0,4,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281460 : Forces 13 101 13 [1,7,12,6,9,0,4,10,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step281461 : Forces 13 101 13 [1,7,0,6,9,12,4,10,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step281462 : Forces 13 101 13 [1,7,0,6,9,0,4,10,11,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193106 : Forces 13 101 12 [1,7,0,6,9,0,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step281459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281460⟩, True.intro⟩, True.intro⟩, step281461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281463 : Forces 13 101 13 [1,7,0,6,9,0,4,10,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step281464 : Forces 13 101 13 [1,7,12,6,9,0,4,10,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step281465 : Forces 13 101 13 [1,7,0,6,9,12,4,10,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step281466 : Forces 13 101 13 [1,7,0,6,9,0,4,10,12,11,2,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step193107 : Forces 13 101 12 [1,7,0,6,9,0,4,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step281463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281464⟩, True.intro⟩, True.intro⟩, step281465⟩, True.intro⟩, True.intro⟩, step281466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121158 : Forces 13 101 11 [1,7,0,6,9,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step193103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193104⟩, True.intro⟩, True.intro⟩, step193105⟩, True.intro⟩, True.intro⟩, step193106⟩, step193107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193108 : Forces 13 101 12 [1,7,0,6,9,0,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step193109 : Forces 13 101 12 [1,7,11,6,9,0,4,0,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step193110 : Forces 13 101 12 [1,7,0,6,9,11,4,0,10,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step193111 : Forces 13 101 12 [1,7,0,6,9,0,4,11,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step281467 : Forces 13 101 13 [1,7,0,6,9,0,4,0,10,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281468 : Forces 13 101 13 [1,7,12,6,9,0,4,0,10,11,2,3] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step281469 : Forces 13 101 13 [1,7,0,6,9,12,4,0,10,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step281470 : Forces 13 101 13 [1,7,0,6,9,0,4,12,10,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step193112 : Forces 13 101 12 [1,7,0,6,9,0,4,0,10,11,2,3] [] Required := by
  refine splitGap ?_ step281467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281468⟩, True.intro⟩, True.intro⟩, step281469⟩, True.intro⟩, step281470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121159 : Forces 13 101 11 [1,7,0,6,9,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step193108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193109⟩, True.intro⟩, True.intro⟩, step193110⟩, True.intro⟩, step193111⟩, True.intro⟩, step193112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121160 : Forces 13 101 11 [1,7,0,6,9,0,4,0,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step65998 : Forces 13 101 10 [1,7,0,6,9,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step121155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121156⟩, True.intro⟩, True.intro⟩, step121157⟩, True.intro⟩, step121158⟩, step121159⟩, step121160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121161 : Forces 13 101 11 [1,7,0,6,0,9,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step193113 : Forces 13 101 12 [1,7,10,6,0,9,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step193114 : Forces 13 101 12 [1,7,10,6,11,9,4,0,0,0,2,3] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step193115 : Forces 13 101 12 [1,7,10,6,0,9,4,11,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step281471 : Forces 13 101 13 [1,7,10,6,0,9,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step281472 : Forces 13 101 13 [1,7,10,6,12,9,4,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step281473 : Forces 13 101 13 [1,7,10,6,0,9,4,12,11,0,2,3] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step281474 : Forces 13 101 13 [1,7,10,6,0,9,4,0,11,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193116 : Forces 13 101 12 [1,7,10,6,0,9,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step281471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281472⟩, True.intro⟩, True.intro⟩, step281473⟩, True.intro⟩, step281474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193117 : Forces 13 101 12 [1,7,10,6,0,9,4,0,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step121162 : Forces 13 101 11 [1,7,10,6,0,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step193113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193114⟩, True.intro⟩, True.intro⟩, step193115⟩, step193116⟩, step193117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193118 : Forces 13 101 12 [1,7,0,6,10,9,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step193119 : Forces 13 101 12 [1,7,11,6,10,9,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step281475 : Forces 13 101 13 [1,7,0,6,10,9,4,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step281476 : Forces 13 101 13 [1,7,12,6,10,9,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step281477 : Forces 13 101 13 [1,7,0,6,10,9,4,11,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step281478 : Forces 13 101 13 [1,7,0,6,10,9,4,11,0,12,2,3] [] Required := by
  refine priced 2 [(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step193120 : Forces 13 101 12 [1,7,0,6,10,9,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step281475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281477⟩, step281478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281479 : Forces 13 101 13 [1,7,0,6,10,9,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281480 : Forces 13 101 13 [1,7,12,6,10,9,4,0,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step281481 : Forces 13 101 13 [1,7,0,6,10,9,4,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step281482 : Forces 13 101 13 [1,7,0,6,10,9,4,0,11,12,2,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step193121 : Forces 13 101 12 [1,7,0,6,10,9,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step281479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281481⟩, True.intro⟩, step281482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193122 : Forces 13 101 12 [1,7,0,6,10,9,4,0,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step121163 : Forces 13 101 11 [1,7,0,6,10,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step193118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193120⟩, step193121⟩, step193122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193123 : Forces 13 101 12 [1,7,0,6,0,9,4,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step281483 : Forces 13 101 13 [1,7,11,6,0,9,4,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step281484 : Forces 13 101 13 [1,7,11,6,12,9,4,10,0,0,2,3] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step435724 : Forces 13 101 16 [1,7,11,6,0,9,4,10,12,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step435725 : Forces 13 101 16 [1,7,11,6,15,9,4,10,12,0,2,3] [] Required := by
  refine collision 1 4 4 6 24 ?_
  decide +kernel

theorem step435726 : Forces 13 101 16 [1,7,11,6,0,9,4,10,12,15,2,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step411941 : Forces 13 101 15 [1,7,11,6,0,9,4,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step435724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364630 : Forces 13 101 14 [1,7,11,6,0,9,4,10,12,0,2,3] [] Required := by
  refine advance 6 8 ?_ step411941
  decide +kernel

theorem step281485 : Forces 13 101 13 [1,7,11,6,0,9,4,10,12,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364630
  decide +kernel

theorem step281486 : Forces 13 101 13 [1,7,11,6,0,9,4,10,0,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193124 : Forces 13 101 12 [1,7,11,6,0,9,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step281483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281485⟩, step281486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281487 : Forces 13 101 13 [1,7,0,6,11,9,4,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step281488 : Forces 13 101 13 [1,7,12,6,11,9,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step281489 : Forces 13 101 13 [1,7,0,6,11,9,4,10,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step281490 : Forces 13 101 13 [1,7,0,6,11,9,4,10,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193125 : Forces 13 101 12 [1,7,0,6,11,9,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step281487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281489⟩, step281490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281491 : Forces 13 101 13 [1,7,0,6,0,9,4,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step281492 : Forces 13 101 13 [1,7,12,6,0,9,4,10,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step281493 : Forces 13 101 13 [1,7,0,6,12,9,4,10,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step281494 : Forces 13 101 13 [1,7,0,6,0,9,4,10,11,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193126 : Forces 13 101 12 [1,7,0,6,0,9,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step281491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281492⟩, True.intro⟩, step281493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193127 : Forces 13 101 12 [1,7,0,6,0,9,4,10,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step121164 : Forces 13 101 11 [1,7,0,6,0,9,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step193123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193124⟩, True.intro⟩, step193125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193126⟩, step193127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193128 : Forces 13 101 12 [1,7,0,6,0,9,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step281495 : Forces 13 101 13 [1,7,11,6,0,9,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step281496 : Forces 13 101 13 [1,7,11,6,12,9,4,0,10,0,2,3] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step281497 : Forces 13 101 13 [1,7,11,6,0,9,4,12,10,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step281498 : Forces 13 101 13 [1,7,11,6,0,9,4,0,10,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193129 : Forces 13 101 12 [1,7,11,6,0,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step281495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281496⟩, True.intro⟩, True.intro⟩, step281497⟩, True.intro⟩, step281498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281499 : Forces 13 101 13 [1,7,0,6,11,9,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281500 : Forces 13 101 13 [1,7,12,6,11,9,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step281501 : Forces 13 101 13 [1,7,0,6,11,9,4,12,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step281502 : Forces 13 101 13 [1,7,0,6,11,9,4,0,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193130 : Forces 13 101 12 [1,7,0,6,11,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step281499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281501⟩, True.intro⟩, step281502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281503 : Forces 13 101 13 [1,7,0,6,0,9,4,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step281504 : Forces 13 101 13 [1,7,12,6,0,9,4,11,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step281505 : Forces 13 101 13 [1,7,0,6,12,9,4,11,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step281506 : Forces 13 101 13 [1,7,0,6,0,9,4,11,10,12,2,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step193131 : Forces 13 101 12 [1,7,0,6,0,9,4,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step281503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281504⟩, True.intro⟩, step281505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193132 : Forces 13 101 12 [1,7,0,6,0,9,4,0,10,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step121165 : Forces 13 101 11 [1,7,0,6,0,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step193128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193129⟩, True.intro⟩, step193130⟩, True.intro⟩, True.intro⟩, step193131⟩, True.intro⟩, step193132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193133 : Forces 13 101 12 [1,7,0,6,0,9,4,0,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step193134 : Forces 13 101 12 [1,7,11,6,0,9,4,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4c8420294a)] ?_
  decide +kernel

theorem step193135 : Forces 13 101 12 [1,7,0,6,11,9,4,0,0,10,2,3] [] Required := by
  refine priced 8 [(1,p 0x194c941c420c2c418820c2),(1,p 0x1344841c18c6),(1,p 0x264210)] ?_
  decide +kernel

theorem step193136 : Forces 13 101 12 [1,7,0,6,0,9,4,11,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step411942 : Forces 13 101 15 [1,7,0,6,0,9,4,0,11,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step411943 : Forces 13 101 15 [1,7,14,6,0,9,4,0,11,10,2,3] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step411944 : Forces 13 101 15 [1,7,0,6,14,9,4,0,11,10,2,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step445715 : Forces 13 101 17 [1,7,0,6,0,9,4,14,11,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step445716 : Forces 13 101 17 [1,7,16,6,0,9,4,14,11,10,2,3] [] Required := by
  refine collision 1 3 8 11 23 ?_
  decide +kernel

theorem step445717 : Forces 13 101 17 [1,7,0,6,16,9,4,14,11,10,2,3] [] Required := by
  refine collision 3 7 7 10 35 ?_
  decide +kernel

theorem step435727 : Forces 13 101 16 [1,7,0,6,0,9,4,14,11,10,2,3] [] Required := by
  refine splitGap ?_ step445715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445716⟩, True.intro⟩, step445717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411945 : Forces 13 101 15 [1,7,0,6,0,9,4,14,11,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435727
  decide +kernel

theorem step364631 : Forces 13 101 14 [1,7,0,6,0,9,4,0,11,10,2,3] [] Required := by
  refine splitGap ?_ step411942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411943⟩, True.intro⟩, step411944⟩, True.intro⟩, True.intro⟩, step411945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281507 : Forces 13 101 13 [1,7,0,6,0,9,4,0,11,10,2,3] [] Required := by
  refine advance 5 7 ?_ step364631
  decide +kernel

theorem step193137 : Forces 13 101 12 [1,7,0,6,0,9,4,0,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step281507
  decide +kernel

theorem step121166 : Forces 13 101 11 [1,7,0,6,0,9,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step193133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193134⟩, True.intro⟩, step193135⟩, True.intro⟩, True.intro⟩, step193136⟩, step193137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65999 : Forces 13 101 10 [1,7,0,6,0,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step121161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121162⟩, True.intro⟩, step121163⟩, True.intro⟩, True.intro⟩, step121164⟩, step121165⟩, step121166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121167 : Forces 13 101 11 [1,7,0,6,0,0,4,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step193138 : Forces 13 101 12 [1,7,10,6,0,0,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step193139 : Forces 13 101 12 [1,7,10,6,11,0,4,9,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step193140 : Forces 13 101 12 [1,7,10,6,0,11,4,9,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step193141 : Forces 13 101 12 [1,7,10,6,0,0,4,9,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step193142 : Forces 13 101 12 [1,7,10,6,0,0,4,9,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step121168 : Forces 13 101 11 [1,7,10,6,0,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step193138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193139⟩, step193140⟩, True.intro⟩, True.intro⟩, step193141⟩, step193142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193143 : Forces 13 101 12 [1,7,0,6,10,0,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step281508 : Forces 13 101 13 [1,7,11,6,10,0,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step281509 : Forces 13 101 13 [1,7,11,6,10,12,4,9,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step281510 : Forces 13 101 13 [1,7,11,6,10,0,4,9,12,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step281511 : Forces 13 101 13 [1,7,11,6,10,0,4,9,0,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193144 : Forces 13 101 12 [1,7,11,6,10,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step281508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281509⟩, True.intro⟩, True.intro⟩, step281510⟩, step281511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281512 : Forces 13 101 13 [1,7,0,6,10,11,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step281513 : Forces 13 101 13 [1,7,12,6,10,11,4,9,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step281514 : Forces 13 101 13 [1,7,0,6,10,11,4,9,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step281515 : Forces 13 101 13 [1,7,0,6,10,11,4,9,0,12,2,3] [] Required := by
  refine priced 2 [(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step193145 : Forces 13 101 12 [1,7,0,6,10,11,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step281512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281514⟩, step281515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281516 : Forces 13 101 13 [1,7,0,6,10,0,4,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281517 : Forces 13 101 13 [1,7,12,6,10,0,4,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step281518 : Forces 13 101 13 [1,7,0,6,10,12,4,9,11,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step281519 : Forces 13 101 13 [1,7,0,6,10,0,4,9,11,12,2,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step193146 : Forces 13 101 12 [1,7,0,6,10,0,4,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step281516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281517⟩, True.intro⟩, True.intro⟩, step281518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193147 : Forces 13 101 12 [1,7,0,6,10,0,4,9,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step121169 : Forces 13 101 11 [1,7,0,6,10,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step193143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193144⟩, True.intro⟩, True.intro⟩, step193145⟩, True.intro⟩, True.intro⟩, step193146⟩, step193147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193148 : Forces 13 101 12 [1,7,0,6,0,10,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step193149 : Forces 13 101 12 [1,7,11,6,0,10,4,9,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step281520 : Forces 13 101 13 [1,7,0,6,11,10,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step281521 : Forces 13 101 13 [1,7,12,6,11,10,4,9,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step281522 : Forces 13 101 13 [1,7,0,6,11,10,4,9,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step281523 : Forces 13 101 13 [1,7,0,6,11,10,4,9,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193150 : Forces 13 101 12 [1,7,0,6,11,10,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step281520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281522⟩, step281523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281524 : Forces 13 101 13 [1,7,0,6,0,10,4,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step281525 : Forces 13 101 13 [1,7,12,6,0,10,4,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step435728 : Forces 13 101 16 [1,7,0,6,12,10,4,9,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435729 : Forces 13 101 16 [1,7,15,6,12,10,4,9,11,0,2,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step435730 : Forces 13 101 16 [1,7,0,6,12,10,4,9,11,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step411946 : Forces 13 101 15 [1,7,0,6,12,10,4,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step435728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364632 : Forces 13 101 14 [1,7,0,6,12,10,4,9,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step411946
  decide +kernel

theorem step281526 : Forces 13 101 13 [1,7,0,6,12,10,4,9,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step364632
  decide +kernel

theorem step281527 : Forces 13 101 13 [1,7,0,6,0,10,4,9,11,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step193151 : Forces 13 101 12 [1,7,0,6,0,10,4,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step281524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281525⟩, True.intro⟩, step281526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193152 : Forces 13 101 12 [1,7,0,6,0,10,4,9,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121170 : Forces 13 101 11 [1,7,0,6,0,10,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step193148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193149⟩, True.intro⟩, step193150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193151⟩, step193152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193153 : Forces 13 101 12 [1,7,0,6,0,0,4,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step193154 : Forces 13 101 12 [1,7,11,6,0,0,4,9,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step281528 : Forces 13 101 13 [1,7,0,6,11,0,4,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281529 : Forces 13 101 13 [1,7,12,6,11,0,4,9,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step281530 : Forces 13 101 13 [1,7,0,6,11,12,4,9,10,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step281531 : Forces 13 101 13 [1,7,0,6,11,0,4,9,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193155 : Forces 13 101 12 [1,7,0,6,11,0,4,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step281528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281529⟩, True.intro⟩, True.intro⟩, step281530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281532 : Forces 13 101 13 [1,7,0,6,0,11,4,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step281533 : Forces 13 101 13 [1,7,12,6,0,11,4,9,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step281534 : Forces 13 101 13 [1,7,0,6,12,11,4,9,10,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step281535 : Forces 13 101 13 [1,7,0,6,0,11,4,9,10,12,2,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step193156 : Forces 13 101 12 [1,7,0,6,0,11,4,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step281532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281533⟩, True.intro⟩, step281534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193157 : Forces 13 101 12 [1,7,0,6,0,0,4,9,10,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121171 : Forces 13 101 11 [1,7,0,6,0,0,4,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step193153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193154⟩, True.intro⟩, step193155⟩, step193156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193158 : Forces 13 101 12 [1,7,0,6,0,0,4,9,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step193159 : Forces 13 101 12 [1,7,11,6,0,0,4,9,0,10,2,3] [] Required := by
  refine priced 10000 [(714,p 0xc92940949c7962948),(2857,p 0x94a47962948),(2858,p 0x25291a294a)] ?_
  decide +kernel

theorem step193160 : Forces 13 101 12 [1,7,0,6,11,0,4,9,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step193161 : Forces 13 101 12 [1,7,0,6,0,11,4,9,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step193162 : Forces 13 101 12 [1,7,0,6,0,0,4,9,11,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step121172 : Forces 13 101 11 [1,7,0,6,0,0,4,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step193158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193159⟩, True.intro⟩, step193160⟩, step193161⟩, True.intro⟩, True.intro⟩, step193162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66000 : Forces 13 101 10 [1,7,0,6,0,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step121167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121168⟩, True.intro⟩, step121169⟩, step121170⟩, True.intro⟩, True.intro⟩, step121171⟩, step121172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121173 : Forces 13 101 11 [1,7,0,6,0,0,4,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step193163 : Forces 13 101 12 [1,7,10,6,0,0,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step193164 : Forces 13 101 12 [1,7,10,6,11,0,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step281536 : Forces 13 101 13 [1,7,10,6,0,11,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step281537 : Forces 13 101 13 [1,7,10,6,12,11,4,0,9,0,2,3] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step281538 : Forces 13 101 13 [1,7,10,6,0,11,4,12,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step281539 : Forces 13 101 13 [1,7,10,6,0,11,4,0,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193165 : Forces 13 101 12 [1,7,10,6,0,11,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281537⟩, True.intro⟩, True.intro⟩, step281538⟩, True.intro⟩, step281539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193166 : Forces 13 101 12 [1,7,10,6,0,0,4,11,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step193167 : Forces 13 101 12 [1,7,10,6,0,0,4,0,9,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step121174 : Forces 13 101 11 [1,7,10,6,0,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step193163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193164⟩, step193165⟩, True.intro⟩, step193166⟩, True.intro⟩, step193167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193168 : Forces 13 101 12 [1,7,0,6,10,0,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281540 : Forces 13 101 13 [1,7,11,6,10,0,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281541 : Forces 13 101 13 [1,7,11,6,10,12,4,0,9,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step281542 : Forces 13 101 13 [1,7,11,6,10,0,4,12,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step281543 : Forces 13 101 13 [1,7,11,6,10,0,4,0,9,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193169 : Forces 13 101 12 [1,7,11,6,10,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281541⟩, True.intro⟩, step281542⟩, True.intro⟩, step281543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281544 : Forces 13 101 13 [1,7,0,6,10,11,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281545 : Forces 13 101 13 [1,7,12,6,10,11,4,0,9,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step281546 : Forces 13 101 13 [1,7,0,6,10,11,4,12,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step281547 : Forces 13 101 13 [1,7,0,6,10,11,4,0,9,12,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step193170 : Forces 13 101 12 [1,7,0,6,10,11,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281546⟩, True.intro⟩, step281547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281548 : Forces 13 101 13 [1,7,0,6,10,0,4,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281549 : Forces 13 101 13 [1,7,12,6,10,0,4,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step281550 : Forces 13 101 13 [1,7,0,6,10,12,4,11,9,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step281551 : Forces 13 101 13 [1,7,0,6,10,0,4,11,9,12,2,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step193171 : Forces 13 101 12 [1,7,0,6,10,0,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step281548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281549⟩, True.intro⟩, True.intro⟩, step281550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193172 : Forces 13 101 12 [1,7,0,6,10,0,4,0,9,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step121175 : Forces 13 101 11 [1,7,0,6,10,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step193168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193169⟩, True.intro⟩, True.intro⟩, step193170⟩, True.intro⟩, step193171⟩, True.intro⟩, step193172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193173 : Forces 13 101 12 [1,7,0,6,0,10,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step281552 : Forces 13 101 13 [1,7,11,6,0,10,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step281553 : Forces 13 101 13 [1,7,11,6,12,10,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step281554 : Forces 13 101 13 [1,7,11,6,0,10,4,12,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step281555 : Forces 13 101 13 [1,7,11,6,0,10,4,0,9,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193174 : Forces 13 101 12 [1,7,11,6,0,10,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281553⟩, True.intro⟩, True.intro⟩, step281554⟩, True.intro⟩, step281555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281556 : Forces 13 101 13 [1,7,0,6,11,10,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281557 : Forces 13 101 13 [1,7,12,6,11,10,4,0,9,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step281558 : Forces 13 101 13 [1,7,0,6,11,10,4,12,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step281559 : Forces 13 101 13 [1,7,0,6,11,10,4,0,9,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193175 : Forces 13 101 12 [1,7,0,6,11,10,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281558⟩, True.intro⟩, step281559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281560 : Forces 13 101 13 [1,7,0,6,0,10,4,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step281561 : Forces 13 101 13 [1,7,12,6,0,10,4,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step364633 : Forces 13 101 14 [1,7,0,6,12,10,4,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364634 : Forces 13 101 14 [1,7,13,6,12,10,4,11,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step364635 : Forces 13 101 14 [1,7,0,6,12,10,4,11,9,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step281562 : Forces 13 101 13 [1,7,0,6,12,10,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step364633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281563 : Forces 13 101 13 [1,7,0,6,0,10,4,11,9,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step193176 : Forces 13 101 12 [1,7,0,6,0,10,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step281560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281561⟩, True.intro⟩, step281562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281564 : Forces 13 101 13 [1,7,0,6,0,10,4,0,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step281565 : Forces 13 101 13 [1,7,12,6,0,10,4,0,9,11,2,3] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step281566 : Forces 13 101 13 [1,7,0,6,12,10,4,0,9,11,2,3] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step281567 : Forces 13 101 13 [1,7,0,6,0,10,4,12,9,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step193177 : Forces 13 101 12 [1,7,0,6,0,10,4,0,9,11,2,3] [] Required := by
  refine splitGap ?_ step281564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281565⟩, True.intro⟩, step281566⟩, True.intro⟩, True.intro⟩, step281567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121176 : Forces 13 101 11 [1,7,0,6,0,10,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step193173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193174⟩, True.intro⟩, step193175⟩, True.intro⟩, True.intro⟩, step193176⟩, True.intro⟩, step193177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193178 : Forces 13 101 12 [1,7,0,6,0,0,4,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step193179 : Forces 13 101 12 [1,7,11,6,0,0,4,10,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step281568 : Forces 13 101 13 [1,7,0,6,11,0,4,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281569 : Forces 13 101 13 [1,7,12,6,11,0,4,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step281570 : Forces 13 101 13 [1,7,0,6,11,12,4,10,9,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step281571 : Forces 13 101 13 [1,7,0,6,11,0,4,10,9,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193180 : Forces 13 101 12 [1,7,0,6,11,0,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step281568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281569⟩, True.intro⟩, True.intro⟩, step281570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281572 : Forces 13 101 13 [1,7,0,6,0,11,4,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step281573 : Forces 13 101 13 [1,7,12,6,0,11,4,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step281574 : Forces 13 101 13 [1,7,0,6,12,11,4,10,9,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step281575 : Forces 13 101 13 [1,7,0,6,0,11,4,10,9,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193181 : Forces 13 101 12 [1,7,0,6,0,11,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step281572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281573⟩, True.intro⟩, step281574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193182 : Forces 13 101 12 [1,7,0,6,0,0,4,10,9,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step121177 : Forces 13 101 11 [1,7,0,6,0,0,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step193178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193179⟩, True.intro⟩, step193180⟩, step193181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193183 : Forces 13 101 12 [1,7,0,6,0,0,4,0,9,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step193184 : Forces 13 101 12 [1,7,11,6,0,0,4,0,9,10,2,3] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step364636 : Forces 13 101 14 [1,7,0,6,11,0,4,0,9,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step364637 : Forces 13 101 14 [1,7,13,6,11,0,4,0,9,10,2,3] [] Required := by
  refine collision 0 3 8 11 21 ?_
  decide +kernel

theorem step364638 : Forces 13 101 14 [1,7,0,6,11,13,4,0,9,10,2,3] [] Required := by
  refine collision 4 6 8 12 24 ?_
  decide +kernel

theorem step364639 : Forces 13 101 14 [1,7,0,6,11,0,4,13,9,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step281576 : Forces 13 101 13 [1,7,0,6,11,0,4,0,9,10,2,3] [] Required := by
  refine splitGap ?_ step364636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364637⟩, True.intro⟩, True.intro⟩, step364638⟩, True.intro⟩, step364639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193185 : Forces 13 101 12 [1,7,0,6,11,0,4,0,9,10,2,3] [] Required := by
  refine advance 9 11 ?_ step281576
  decide +kernel

theorem step193186 : Forces 13 101 12 [1,7,0,6,0,11,4,0,9,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step193187 : Forces 13 101 12 [1,7,0,6,0,0,4,11,9,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step121178 : Forces 13 101 11 [1,7,0,6,0,0,4,0,9,10,2,3] [] Required := by
  refine splitGap ?_ step193183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193184⟩, True.intro⟩, step193185⟩, step193186⟩, True.intro⟩, step193187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66001 : Forces 13 101 10 [1,7,0,6,0,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step121173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121174⟩, True.intro⟩, step121175⟩, step121176⟩, True.intro⟩, step121177⟩, True.intro⟩, step121178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121179 : Forces 13 101 11 [1,7,0,6,0,0,4,0,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step121180 : Forces 13 101 11 [1,7,10,6,0,0,4,0,0,9,2,3] [] Required := by
  refine priced 10000 [(833,p 0x32992838f3452902946),(834,p 0x1744841c7962948),(2500,p 0x1344841c7962948)] ?_
  decide +kernel

theorem step281577 : Forces 13 101 13 [1,7,0,6,10,0,4,0,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281578 : Forces 13 101 13 [1,7,12,6,10,0,4,0,0,9,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x65321071e398a),(714,p 0x4d121071e318a),(2143,p 0x1344841c318c)] ?_
  decide +kernel

theorem step281579 : Forces 13 101 13 [1,7,0,6,10,12,4,0,0,9,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step281580 : Forces 13 101 13 [1,7,0,6,10,0,4,12,0,9,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step364640 : Forces 13 101 14 [1,7,0,6,10,0,4,0,12,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step364641 : Forces 13 101 14 [1,7,13,6,10,0,4,0,12,9,2,3] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step364642 : Forces 13 101 14 [1,7,0,6,10,13,4,0,12,9,2,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step435731 : Forces 13 101 16 [1,7,0,6,10,0,4,13,12,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435732 : Forces 13 101 16 [1,7,15,6,10,0,4,13,12,9,2,3] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step435733 : Forces 13 101 16 [1,7,0,6,10,15,4,13,12,9,2,3] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step411947 : Forces 13 101 15 [1,7,0,6,10,0,4,13,12,9,2,3] [] Required := by
  refine splitGap ?_ step435731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435732⟩, True.intro⟩, True.intro⟩, step435733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364643 : Forces 13 101 14 [1,7,0,6,10,0,4,13,12,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411947
  decide +kernel

theorem step281581 : Forces 13 101 13 [1,7,0,6,10,0,4,0,12,9,2,3] [] Required := by
  refine splitGap ?_ step364640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364641⟩, True.intro⟩, True.intro⟩, step364642⟩, True.intro⟩, step364643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193188 : Forces 13 101 12 [1,7,0,6,10,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step281577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281578⟩, True.intro⟩, True.intro⟩, step281579⟩, True.intro⟩, step281580⟩, step281581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121181 : Forces 13 101 11 [1,7,0,6,10,0,4,0,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step193188
  decide +kernel

theorem step121182 : Forces 13 101 11 [1,7,0,6,0,10,4,0,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step121183 : Forces 13 101 11 [1,7,0,6,0,0,4,10,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step281582 : Forces 13 101 13 [1,7,0,6,0,0,4,0,10,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step281583 : Forces 13 101 13 [1,7,12,6,0,0,4,0,10,9,2,3] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step364644 : Forces 13 101 14 [1,7,0,6,12,0,4,0,10,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step364645 : Forces 13 101 14 [1,7,13,6,12,0,4,0,10,9,2,3] [] Required := by
  refine collision 0 3 8 11 21 ?_
  decide +kernel

theorem step435734 : Forces 13 101 16 [1,7,0,6,12,13,4,0,10,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step435735 : Forces 13 101 16 [1,7,15,6,12,13,4,0,10,9,2,3] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step435736 : Forces 13 101 16 [1,7,0,6,12,13,4,15,10,9,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step411948 : Forces 13 101 15 [1,7,0,6,12,13,4,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step435734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364646 : Forces 13 101 14 [1,7,0,6,12,13,4,0,10,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411948
  decide +kernel

theorem step364647 : Forces 13 101 14 [1,7,0,6,12,0,4,13,10,9,2,3] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step281584 : Forces 13 101 13 [1,7,0,6,12,0,4,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step364644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364645⟩, True.intro⟩, True.intro⟩, step364646⟩, True.intro⟩, step364647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364648 : Forces 13 101 14 [1,7,0,6,0,12,4,0,10,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step364649 : Forces 13 101 14 [1,7,13,6,0,12,4,0,10,9,2,3] [] Required := by
  refine collision 0 3 8 11 21 ?_
  decide +kernel

theorem step364650 : Forces 13 101 14 [1,7,0,6,13,12,4,0,10,9,2,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step364651 : Forces 13 101 14 [1,7,0,6,0,12,4,13,10,9,2,3] [] Required := by
  refine priced 10000 [(667,p 0x2239482c518828c2),(666,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step281585 : Forces 13 101 13 [1,7,0,6,0,12,4,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step364648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364649⟩, True.intro⟩, step364650⟩, True.intro⟩, True.intro⟩, step364651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281586 : Forces 13 101 13 [1,7,0,6,0,0,4,12,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step193189 : Forces 13 101 12 [1,7,0,6,0,0,4,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step281582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281583⟩, True.intro⟩, step281584⟩, step281585⟩, True.intro⟩, step281586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121184 : Forces 13 101 11 [1,7,0,6,0,0,4,0,10,9,2,3] [] Required := by
  refine advance 9 11 ?_ step193189
  decide +kernel

theorem step66002 : Forces 13 101 10 [1,7,0,6,0,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step121179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121180⟩, True.intro⟩, step121181⟩, step121182⟩, True.intro⟩, step121183⟩, step121184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31152 : Forces 13 101 9 [1,7,0,6,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65997⟩, True.intro⟩, step65998⟩, step65999⟩, True.intro⟩, step66000⟩, step66001⟩, step66002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14170 : Forces 13 101 8 [1,7,0,6,0,0,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step31152
  decide +kernel

end Pure13L101
