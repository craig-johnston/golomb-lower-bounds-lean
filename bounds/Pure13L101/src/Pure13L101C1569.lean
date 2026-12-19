import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42224 : Forces 13 101 9 [1,0,0,4,0,0,7,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step149179 : Forces 13 101 11 [1,8,0,4,0,0,7,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step149180 : Forces 13 101 11 [1,8,10,4,0,0,7,6,0,0,3,2] [] Required := by
  refine priced 10000 [(1667,p 0x65325281293913452902946),(1666,p 0x32992940949c7962948)] ?_
  decide +kernel

theorem step227429 : Forces 13 101 12 [1,8,0,4,10,0,7,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step320696 : Forces 13 101 13 [1,8,11,4,10,0,7,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step320697 : Forces 13 101 13 [1,8,11,4,10,12,7,6,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step320698 : Forces 13 101 13 [1,8,11,4,10,0,7,6,12,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step320699 : Forces 13 101 13 [1,8,11,4,10,0,7,6,0,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227430 : Forces 13 101 12 [1,8,11,4,10,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step320696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320697⟩, True.intro⟩, True.intro⟩, step320698⟩, step320699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320700 : Forces 13 101 13 [1,8,0,4,10,11,7,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320701 : Forces 13 101 13 [1,8,12,4,10,11,7,6,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step320702 : Forces 13 101 13 [1,8,0,4,10,11,7,6,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step448487 : Forces 13 101 17 [1,8,0,4,10,11,7,6,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448488 : Forces 13 101 17 [1,8,16,4,10,11,7,6,0,12,3,2] [] Required := by
  refine collision 1 3 5 8 24 ?_
  decide +kernel

theorem step448489 : Forces 13 101 17 [1,8,0,4,10,11,7,6,16,12,3,2] [] Required := by
  refine collision 4 7 8 10 28 ?_
  decide +kernel

theorem step441856 : Forces 13 101 16 [1,8,0,4,10,11,7,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step448487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425249 : Forces 13 101 15 [1,8,0,4,10,11,7,6,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step441856
  decide +kernel

theorem step388785 : Forces 13 101 14 [1,8,0,4,10,11,7,6,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step425249
  decide +kernel

theorem step320703 : Forces 13 101 13 [1,8,0,4,10,11,7,6,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step388785
  decide +kernel

theorem step227431 : Forces 13 101 12 [1,8,0,4,10,11,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step320700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320702⟩, step320703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320704 : Forces 13 101 13 [1,8,0,4,10,0,7,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320705 : Forces 13 101 13 [1,8,12,4,10,0,7,6,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step320706 : Forces 13 101 13 [1,8,0,4,10,12,7,6,11,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e3c618830c2),(277,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step320707 : Forces 13 101 13 [1,8,0,4,10,0,7,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227432 : Forces 13 101 12 [1,8,0,4,10,0,7,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step320704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320705⟩, True.intro⟩, True.intro⟩, step320706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227433 : Forces 13 101 12 [1,8,0,4,10,0,7,6,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149181 : Forces 13 101 11 [1,8,0,4,10,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step227429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227430⟩, True.intro⟩, True.intro⟩, step227431⟩, True.intro⟩, True.intro⟩, step227432⟩, step227433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227434 : Forces 13 101 12 [1,8,0,4,0,10,7,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step227435 : Forces 13 101 12 [1,8,11,4,0,10,7,6,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step320708 : Forces 13 101 13 [1,8,0,4,11,10,7,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320709 : Forces 13 101 13 [1,8,12,4,11,10,7,6,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step320710 : Forces 13 101 13 [1,8,0,4,11,10,7,6,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step320711 : Forces 13 101 13 [1,8,0,4,11,10,7,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227436 : Forces 13 101 12 [1,8,0,4,11,10,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step320708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320710⟩, step320711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227437 : Forces 13 101 12 [1,8,0,4,0,10,7,6,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step320712 : Forces 13 101 13 [1,8,0,4,0,10,7,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step320713 : Forces 13 101 13 [1,8,12,4,0,10,7,6,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step320714 : Forces 13 101 13 [1,8,0,4,12,10,7,6,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step320715 : Forces 13 101 13 [1,8,0,4,0,10,7,6,12,11,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step227438 : Forces 13 101 12 [1,8,0,4,0,10,7,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step320712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320713⟩, True.intro⟩, step320714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149182 : Forces 13 101 11 [1,8,0,4,0,10,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step227434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227435⟩, True.intro⟩, step227436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227437⟩, step227438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227439 : Forces 13 101 12 [1,8,0,4,0,0,7,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227440 : Forces 13 101 12 [1,8,11,4,0,0,7,6,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step320716 : Forces 13 101 13 [1,8,0,4,11,0,7,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320717 : Forces 13 101 13 [1,8,12,4,11,0,7,6,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step320718 : Forces 13 101 13 [1,8,0,4,11,12,7,6,10,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step320719 : Forces 13 101 13 [1,8,0,4,11,0,7,6,10,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227441 : Forces 13 101 12 [1,8,0,4,11,0,7,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step320716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320717⟩, True.intro⟩, True.intro⟩, step320718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320720 : Forces 13 101 13 [1,8,0,4,0,11,7,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320721 : Forces 13 101 13 [1,8,12,4,0,11,7,6,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step320722 : Forces 13 101 13 [1,8,0,4,12,11,7,6,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320723 : Forces 13 101 13 [1,8,0,4,0,11,7,6,10,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step227442 : Forces 13 101 12 [1,8,0,4,0,11,7,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step320720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320721⟩, True.intro⟩, step320722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227443 : Forces 13 101 12 [1,8,0,4,0,0,7,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149183 : Forces 13 101 11 [1,8,0,4,0,0,7,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step227439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227440⟩, True.intro⟩, step227441⟩, step227442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149184 : Forces 13 101 11 [1,8,0,4,0,0,7,6,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step87337 : Forces 13 101 10 [1,8,0,4,0,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149180⟩, True.intro⟩, step149181⟩, step149182⟩, True.intro⟩, True.intro⟩, step149183⟩, step149184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42225 : Forces 13 101 9 [1,8,0,4,0,0,7,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87337
  decide +kernel

theorem step87338 : Forces 13 101 10 [1,0,8,4,0,0,7,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step87339 : Forces 13 101 10 [1,9,8,4,0,0,7,6,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32992940949c89a2948),(1,p 0x32992940949c8962948),(1,p 0x194c94a07962948),(1,p 0x2529162948)] ?_
  decide +kernel

theorem step87340 : Forces 13 101 10 [1,0,8,4,9,0,7,6,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step149185 : Forces 13 101 11 [1,0,8,4,0,9,7,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step149186 : Forces 13 101 11 [1,10,8,4,0,9,7,6,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step149187 : Forces 13 101 11 [1,0,8,4,10,9,7,6,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step149188 : Forces 13 101 11 [1,0,8,4,0,9,7,6,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step149189 : Forces 13 101 11 [1,0,8,4,0,9,7,6,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step87341 : Forces 13 101 10 [1,0,8,4,0,9,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149186⟩, True.intro⟩, True.intro⟩, step149187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149188⟩, step149189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149190 : Forces 13 101 11 [1,0,8,4,0,0,7,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step149191 : Forces 13 101 11 [1,10,8,4,0,0,7,6,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step149192 : Forces 13 101 11 [1,0,8,4,10,0,7,6,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step227444 : Forces 13 101 12 [1,0,8,4,0,10,7,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step227445 : Forces 13 101 12 [1,11,8,4,0,10,7,6,9,0,3,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step227446 : Forces 13 101 12 [1,0,8,4,11,10,7,6,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step227447 : Forces 13 101 12 [1,0,8,4,0,10,7,6,9,11,3,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step149193 : Forces 13 101 11 [1,0,8,4,0,10,7,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step227444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227445⟩, True.intro⟩, True.intro⟩, step227446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149194 : Forces 13 101 11 [1,0,8,4,0,0,7,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87342 : Forces 13 101 10 [1,0,8,4,0,0,7,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step149190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149191⟩, True.intro⟩, True.intro⟩, step149192⟩, step149193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87343 : Forces 13 101 10 [1,0,8,4,0,0,7,6,0,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step42226 : Forces 13 101 9 [1,0,8,4,0,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step87338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87339⟩, True.intro⟩, True.intro⟩, step87340⟩, step87341⟩, True.intro⟩, True.intro⟩, step87342⟩, step87343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87344 : Forces 13 101 10 [1,0,0,4,8,0,7,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step227448 : Forces 13 101 12 [1,9,0,4,8,0,7,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step425250 : Forces 13 101 15 [1,9,11,4,8,0,7,6,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step425251 : Forces 13 101 15 [1,9,11,4,8,14,7,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step425252 : Forces 13 101 15 [1,9,11,4,8,0,7,6,14,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step448490 : Forces 13 101 17 [1,9,11,4,8,0,7,6,0,14,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448491 : Forces 13 101 17 [1,9,11,4,8,16,7,6,0,14,3,2] [] Required := by
  refine collision 2 5 5 7 23 ?_
  decide +kernel

theorem step448492 : Forces 13 101 17 [1,9,11,4,8,0,7,6,16,14,3,2] [] Required := by
  refine collision 0 5 8 11 33 ?_
  decide +kernel

theorem step441857 : Forces 13 101 16 [1,9,11,4,8,0,7,6,0,14,3,2] [] Required := by
  refine splitGap ?_ step448490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448491⟩, True.intro⟩, True.intro⟩, step448492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425253 : Forces 13 101 15 [1,9,11,4,8,0,7,6,0,14,3,2] [] Required := by
  refine advance 2 4 ?_ step441857
  decide +kernel

theorem step388786 : Forces 13 101 14 [1,9,11,4,8,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step425250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425251⟩, True.intro⟩, True.intro⟩, step425252⟩, step425253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320724 : Forces 13 101 13 [1,9,11,4,8,0,7,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step388786
  decide +kernel

theorem step227449 : Forces 13 101 12 [1,9,11,4,8,0,7,6,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step320724
  decide +kernel

theorem step227450 : Forces 13 101 12 [1,9,0,4,8,11,7,6,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c3c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step227451 : Forces 13 101 12 [1,9,0,4,8,0,7,6,11,0,3,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c8314418834518828c2)] ?_
  decide +kernel

theorem step227452 : Forces 13 101 12 [1,9,0,4,8,0,7,6,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step149195 : Forces 13 101 11 [1,9,0,4,8,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step227448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227449⟩, True.intro⟩, True.intro⟩, step227450⟩, True.intro⟩, True.intro⟩, step227451⟩, step227452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87345 : Forces 13 101 10 [1,9,0,4,8,0,7,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149195
  decide +kernel

theorem step87346 : Forces 13 101 10 [1,0,9,4,8,0,7,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step87347 : Forces 13 101 10 [1,0,0,4,8,9,7,6,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step87348 : Forces 13 101 10 [1,0,0,4,8,0,7,6,9,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step87349 : Forces 13 101 10 [1,0,0,4,8,0,7,6,0,9,3,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step42227 : Forces 13 101 9 [1,0,0,4,8,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step87344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87345⟩, step87346⟩, True.intro⟩, True.intro⟩, step87347⟩, True.intro⟩, True.intro⟩, step87348⟩, step87349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87350 : Forces 13 101 10 [1,0,0,4,0,8,7,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step227453 : Forces 13 101 12 [1,9,0,4,0,8,7,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step227454 : Forces 13 101 12 [1,9,11,4,0,8,7,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step227455 : Forces 13 101 12 [1,9,0,4,11,8,7,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step320725 : Forces 13 101 13 [1,9,0,4,0,8,7,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320726 : Forces 13 101 13 [1,9,12,4,0,8,7,6,11,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step320727 : Forces 13 101 13 [1,9,0,4,12,8,7,6,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step320728 : Forces 13 101 13 [1,9,0,4,0,8,7,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227456 : Forces 13 101 12 [1,9,0,4,0,8,7,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step320725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320726⟩, True.intro⟩, step320727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320729 : Forces 13 101 13 [1,9,0,4,0,8,7,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step320730 : Forces 13 101 13 [1,9,12,4,0,8,7,6,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step320731 : Forces 13 101 13 [1,9,0,4,12,8,7,6,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step320732 : Forces 13 101 13 [1,9,0,4,0,8,7,6,12,11,3,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step227457 : Forces 13 101 12 [1,9,0,4,0,8,7,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step320729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320730⟩, True.intro⟩, step320731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149196 : Forces 13 101 11 [1,9,0,4,0,8,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step227453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227454⟩, True.intro⟩, step227455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227456⟩, step227457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87351 : Forces 13 101 10 [1,9,0,4,0,8,7,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149196
  decide +kernel

theorem step87352 : Forces 13 101 10 [1,0,9,4,0,8,7,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step87353 : Forces 13 101 10 [1,0,0,4,9,8,7,6,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step87354 : Forces 13 101 10 [1,0,0,4,0,8,7,6,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step149197 : Forces 13 101 11 [1,0,0,4,0,8,7,6,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step149198 : Forces 13 101 11 [1,10,0,4,0,8,7,6,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step149199 : Forces 13 101 11 [1,0,10,4,0,8,7,6,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step149200 : Forces 13 101 11 [1,0,0,4,10,8,7,6,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step149201 : Forces 13 101 11 [1,0,0,4,0,8,7,6,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x4472905962882),(1,p 0x3c62904922082),(1,p 0x34529038e1882)] ?_
  decide +kernel

theorem step87355 : Forces 13 101 10 [1,0,0,4,0,8,7,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step149197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149198⟩, step149199⟩, True.intro⟩, step149200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42228 : Forces 13 101 9 [1,0,0,4,0,8,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step87350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87351⟩, step87352⟩, True.intro⟩, step87353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87354⟩, step87355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87356 : Forces 13 101 10 [1,0,0,4,0,0,7,6,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step227458 : Forces 13 101 12 [1,9,0,4,0,0,7,6,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227459 : Forces 13 101 12 [1,9,11,4,0,0,7,6,8,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step227460 : Forces 13 101 12 [1,9,0,4,11,0,7,6,8,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c9314498834518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2)] ?_
  decide +kernel

theorem step320733 : Forces 13 101 13 [1,9,0,4,0,11,7,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320734 : Forces 13 101 13 [1,9,12,4,0,11,7,6,8,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step320735 : Forces 13 101 13 [1,9,0,4,12,11,7,6,8,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x64c524629034518828c2),(370,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step320736 : Forces 13 101 13 [1,9,0,4,0,11,7,6,8,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step227461 : Forces 13 101 12 [1,9,0,4,0,11,7,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step320733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320734⟩, True.intro⟩, step320735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227462 : Forces 13 101 12 [1,9,0,4,0,0,7,6,8,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step149202 : Forces 13 101 11 [1,9,0,4,0,0,7,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step227458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227459⟩, True.intro⟩, step227460⟩, step227461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87357 : Forces 13 101 10 [1,9,0,4,0,0,7,6,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149202
  decide +kernel

theorem step87358 : Forces 13 101 10 [1,0,9,4,0,0,7,6,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step87359 : Forces 13 101 10 [1,0,0,4,9,0,7,6,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step149203 : Forces 13 101 11 [1,0,0,4,0,9,7,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step320737 : Forces 13 101 13 [1,10,0,4,0,9,7,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320738 : Forces 13 101 13 [1,10,12,4,0,9,7,6,8,0,3,2] [] Required := by
  refine collision 1 3 5 8 22 ?_
  decide +kernel

theorem step320739 : Forces 13 101 13 [1,10,0,4,12,9,7,6,8,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step320740 : Forces 13 101 13 [1,10,0,4,0,9,7,6,8,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step227463 : Forces 13 101 12 [1,10,0,4,0,9,7,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step320737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320738⟩, True.intro⟩, step320739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149204 : Forces 13 101 11 [1,10,0,4,0,9,7,6,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227463
  decide +kernel

theorem step149205 : Forces 13 101 11 [1,0,10,4,0,9,7,6,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step149206 : Forces 13 101 11 [1,0,0,4,10,9,7,6,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step149207 : Forces 13 101 11 [1,0,0,4,0,9,7,6,8,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step87360 : Forces 13 101 10 [1,0,0,4,0,9,7,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step149203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149204⟩, step149205⟩, True.intro⟩, step149206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87361 : Forces 13 101 10 [1,0,0,4,0,0,7,6,8,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42229 : Forces 13 101 9 [1,0,0,4,0,0,7,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step87356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87357⟩, step87358⟩, True.intro⟩, step87359⟩, step87360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42230 : Forces 13 101 9 [1,0,0,4,0,0,7,6,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step19111 : Forces 13 101 8 [1,0,0,4,0,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step42224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42225⟩, step42226⟩, True.intro⟩, step42227⟩, step42228⟩, True.intro⟩, True.intro⟩, step42229⟩, step42230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42231 : Forces 13 101 9 [1,0,0,4,0,0,0,6,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d34472905962882),(1,p 0x3262924d13c62904922082),(1,p 0x629444f34529038e1882)] ?_
  decide +kernel

theorem step149208 : Forces 13 101 11 [1,8,0,4,0,0,0,6,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step227464 : Forces 13 101 12 [1,8,10,4,0,0,0,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step227465 : Forces 13 101 12 [1,8,10,4,11,0,0,6,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x32629231482699062873103186),(1,p 0x19314914a4134473143188)] ?_
  decide +kernel

theorem step320741 : Forces 13 101 13 [1,8,10,4,0,11,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320742 : Forces 13 101 13 [1,8,10,4,12,11,0,6,7,0,3,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step320743 : Forces 13 101 13 [1,8,10,4,0,11,12,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step320744 : Forces 13 101 13 [1,8,10,4,0,11,0,6,7,12,3,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step227466 : Forces 13 101 12 [1,8,10,4,0,11,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step320741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320742⟩, True.intro⟩, step320743⟩, True.intro⟩, True.intro⟩, step320744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320745 : Forces 13 101 13 [1,8,10,4,0,0,11,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step441858 : Forces 13 101 16 [1,8,10,4,12,0,11,6,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step441859 : Forces 13 101 16 [1,8,10,4,12,15,11,6,7,0,3,2] [] Required := by
  refine collision 2 5 5 7 26 ?_
  decide +kernel

theorem step441860 : Forces 13 101 16 [1,8,10,4,12,0,11,6,7,15,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step425254 : Forces 13 101 15 [1,8,10,4,12,0,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step441858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388787 : Forces 13 101 14 [1,8,10,4,12,0,11,6,7,0,3,2] [] Required := by
  refine advance 2 4 ?_ step425254
  decide +kernel

theorem step320746 : Forces 13 101 13 [1,8,10,4,12,0,11,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step388787
  decide +kernel

theorem step320747 : Forces 13 101 13 [1,8,10,4,0,12,11,6,7,0,3,2] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step320748 : Forces 13 101 13 [1,8,10,4,0,0,11,6,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227467 : Forces 13 101 12 [1,8,10,4,0,0,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step320745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320746⟩, step320747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227468 : Forces 13 101 12 [1,8,10,4,0,0,0,6,7,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step149209 : Forces 13 101 11 [1,8,10,4,0,0,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step227464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227465⟩, step227466⟩, step227467⟩, True.intro⟩, True.intro⟩, step227468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227469 : Forces 13 101 12 [1,8,0,4,10,0,0,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step227470 : Forces 13 101 12 [1,8,11,4,10,0,0,6,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x32629231482699062873103186),(1,p 0x19314914a4134473143188)] ?_
  decide +kernel

theorem step320749 : Forces 13 101 13 [1,8,0,4,10,11,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step320750 : Forces 13 101 13 [1,8,12,4,10,11,0,6,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step320751 : Forces 13 101 13 [1,8,0,4,10,11,12,6,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step320752 : Forces 13 101 13 [1,8,0,4,10,11,0,6,7,12,3,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step227471 : Forces 13 101 12 [1,8,0,4,10,11,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step320749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320751⟩, True.intro⟩, True.intro⟩, step320752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320753 : Forces 13 101 13 [1,8,0,4,10,0,11,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320754 : Forces 13 101 13 [1,8,12,4,10,0,11,6,7,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step320755 : Forces 13 101 13 [1,8,0,4,10,12,11,6,7,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step320756 : Forces 13 101 13 [1,8,0,4,10,0,11,6,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227472 : Forces 13 101 12 [1,8,0,4,10,0,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step320753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320754⟩, True.intro⟩, True.intro⟩, step320755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227473 : Forces 13 101 12 [1,8,0,4,10,0,0,6,7,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149210 : Forces 13 101 11 [1,8,0,4,10,0,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step227469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227470⟩, True.intro⟩, True.intro⟩, step227471⟩, step227472⟩, True.intro⟩, True.intro⟩, step227473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227474 : Forces 13 101 12 [1,8,0,4,0,10,0,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step320757 : Forces 13 101 13 [1,8,11,4,0,10,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320758 : Forces 13 101 13 [1,8,11,4,12,10,0,6,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step425255 : Forces 13 101 15 [1,8,11,4,0,10,12,6,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step425256 : Forces 13 101 15 [1,8,11,4,14,10,12,6,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step425257 : Forces 13 101 15 [1,8,11,4,0,10,12,6,7,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step388788 : Forces 13 101 14 [1,8,11,4,0,10,12,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step425255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320759 : Forces 13 101 13 [1,8,11,4,0,10,12,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step388788
  decide +kernel

theorem step320760 : Forces 13 101 13 [1,8,11,4,0,10,0,6,7,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227475 : Forces 13 101 12 [1,8,11,4,0,10,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step320757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320758⟩, True.intro⟩, step320759⟩, True.intro⟩, True.intro⟩, step320760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320761 : Forces 13 101 13 [1,8,0,4,11,10,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step320762 : Forces 13 101 13 [1,8,12,4,11,10,0,6,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step320763 : Forces 13 101 13 [1,8,0,4,11,10,12,6,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step320764 : Forces 13 101 13 [1,8,0,4,11,10,0,6,7,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227476 : Forces 13 101 12 [1,8,0,4,11,10,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step320761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320763⟩, True.intro⟩, True.intro⟩, step320764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320765 : Forces 13 101 13 [1,8,0,4,0,10,11,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320766 : Forces 13 101 13 [1,8,12,4,0,10,11,6,7,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step425258 : Forces 13 101 15 [1,8,0,4,12,10,11,6,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425259 : Forces 13 101 15 [1,8,14,4,12,10,11,6,7,0,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step425260 : Forces 13 101 15 [1,8,0,4,12,10,11,6,7,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step388789 : Forces 13 101 14 [1,8,0,4,12,10,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step425258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320767 : Forces 13 101 13 [1,8,0,4,12,10,11,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step388789
  decide +kernel

theorem step320768 : Forces 13 101 13 [1,8,0,4,0,10,11,6,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227477 : Forces 13 101 12 [1,8,0,4,0,10,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step320765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320766⟩, True.intro⟩, step320767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227478 : Forces 13 101 12 [1,8,0,4,0,10,0,6,7,11,3,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step149211 : Forces 13 101 11 [1,8,0,4,0,10,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step227474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227475⟩, True.intro⟩, step227476⟩, True.intro⟩, step227477⟩, True.intro⟩, True.intro⟩, step227478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227479 : Forces 13 101 12 [1,8,0,4,0,0,10,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227480 : Forces 13 101 12 [1,8,11,4,0,0,10,6,7,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step320769 : Forces 13 101 13 [1,8,0,4,11,0,10,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320770 : Forces 13 101 13 [1,8,12,4,11,0,10,6,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step320771 : Forces 13 101 13 [1,8,0,4,11,12,10,6,7,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step320772 : Forces 13 101 13 [1,8,0,4,11,0,10,6,7,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227481 : Forces 13 101 12 [1,8,0,4,11,0,10,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step320769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320770⟩, True.intro⟩, True.intro⟩, step320771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320773 : Forces 13 101 13 [1,8,0,4,0,11,10,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320774 : Forces 13 101 13 [1,8,12,4,0,11,10,6,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step320775 : Forces 13 101 13 [1,8,0,4,12,11,10,6,7,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step320776 : Forces 13 101 13 [1,8,0,4,0,11,10,6,7,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step227482 : Forces 13 101 12 [1,8,0,4,0,11,10,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step320773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320774⟩, True.intro⟩, step320775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227483 : Forces 13 101 12 [1,8,0,4,0,0,10,6,7,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149212 : Forces 13 101 11 [1,8,0,4,0,0,10,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step227479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227480⟩, True.intro⟩, step227481⟩, step227482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149213 : Forces 13 101 11 [1,8,0,4,0,0,0,6,7,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step87362 : Forces 13 101 10 [1,8,0,4,0,0,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step149208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149209⟩, True.intro⟩, step149210⟩, step149211⟩, step149212⟩, True.intro⟩, True.intro⟩, step149213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42232 : Forces 13 101 9 [1,8,0,4,0,0,0,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87362
  decide +kernel

theorem step87363 : Forces 13 101 10 [1,0,8,4,0,0,0,6,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a2394814a3162882),(1,p 0xc98a49344f18a4122082),(1,p 0x18a5113cd14a40e1882)] ?_
  decide +kernel

theorem step87364 : Forces 13 101 10 [1,9,8,4,0,0,0,6,7,0,3,2] [] Required := by
  refine priced 10001 [(870,p 0x19314918a4134cf18a40c51852882942),(434,p 0x325a924d13452902946),(435,p 0x89a294a),(870,p 0x1e318c)] ?_
  decide +kernel

theorem step87365 : Forces 13 101 10 [1,0,8,4,9,0,0,6,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step87366 : Forces 13 101 10 [1,0,8,4,0,9,0,6,7,0,3,2] [] Required := by
  refine priced 10001 [(385,p 0x19314918a41524e622394818a3162882),(384,p 0x19314918a41324e61e394818a3162882),(385,p 0x19314914a41324e61a314814a3122082),(769,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step149214 : Forces 13 101 11 [1,0,8,4,0,0,9,6,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step149215 : Forces 13 101 11 [1,10,8,4,0,0,9,6,7,0,3,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step149216 : Forces 13 101 11 [1,0,8,4,10,0,9,6,7,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step149217 : Forces 13 101 11 [1,0,8,4,0,10,9,6,7,0,3,2] [] Required := by
  refine priced 9998 [(588,p 0x64c5246290294722394818a3162882),(588,p 0x32629229481e314814a3122082),(883,p 0xa1082)] ?_
  decide +kernel

theorem step149218 : Forces 13 101 11 [1,0,8,4,0,0,9,6,7,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87367 : Forces 13 101 10 [1,0,8,4,0,0,9,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step149214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149215⟩, True.intro⟩, True.intro⟩, step149216⟩, step149217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87368 : Forces 13 101 10 [1,0,8,4,0,0,0,6,7,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step42233 : Forces 13 101 9 [1,0,8,4,0,0,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step87363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87364⟩, True.intro⟩, True.intro⟩, step87365⟩, step87366⟩, step87367⟩, True.intro⟩, True.intro⟩, step87368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42234 : Forces 13 101 9 [1,0,0,4,8,0,0,6,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step87369 : Forces 13 101 10 [1,0,0,4,0,8,0,6,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step227484 : Forces 13 101 12 [1,9,0,4,0,8,0,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step320777 : Forces 13 101 13 [1,9,11,4,0,8,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320778 : Forces 13 101 13 [1,9,11,4,12,8,0,6,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step320779 : Forces 13 101 13 [1,9,11,4,0,8,12,6,7,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step320780 : Forces 13 101 13 [1,9,11,4,0,8,0,6,7,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227485 : Forces 13 101 12 [1,9,11,4,0,8,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step320777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320778⟩, True.intro⟩, step320779⟩, True.intro⟩, True.intro⟩, step320780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227486 : Forces 13 101 12 [1,9,0,4,11,8,0,6,7,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939439c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step320781 : Forces 13 101 13 [1,9,0,4,0,8,11,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320782 : Forces 13 101 13 [1,9,12,4,0,8,11,6,7,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step320783 : Forces 13 101 13 [1,9,0,4,12,8,11,6,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step320784 : Forces 13 101 13 [1,9,0,4,0,8,11,6,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227487 : Forces 13 101 12 [1,9,0,4,0,8,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step320781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320782⟩, True.intro⟩, step320783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227488 : Forces 13 101 12 [1,9,0,4,0,8,0,6,7,11,3,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step149219 : Forces 13 101 11 [1,9,0,4,0,8,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step227484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227485⟩, True.intro⟩, step227486⟩, True.intro⟩, step227487⟩, True.intro⟩, True.intro⟩, step227488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87370 : Forces 13 101 10 [1,9,0,4,0,8,0,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149219
  decide +kernel

theorem step87371 : Forces 13 101 10 [1,0,9,4,0,8,0,6,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step87372 : Forces 13 101 10 [1,0,0,4,9,8,0,6,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step149220 : Forces 13 101 11 [1,0,0,4,0,8,9,6,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step320785 : Forces 13 101 13 [1,10,0,4,0,8,9,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320786 : Forces 13 101 13 [1,10,12,4,0,8,9,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 9 22 ?_
  decide +kernel

theorem step320787 : Forces 13 101 13 [1,10,0,4,12,8,9,6,7,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step320788 : Forces 13 101 13 [1,10,0,4,0,8,9,6,7,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227489 : Forces 13 101 12 [1,10,0,4,0,8,9,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step320785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320786⟩, True.intro⟩, step320787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149221 : Forces 13 101 11 [1,10,0,4,0,8,9,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227489
  decide +kernel

theorem step227490 : Forces 13 101 12 [1,0,10,4,0,8,9,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step227491 : Forces 13 101 12 [1,11,10,4,0,8,9,6,7,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step227492 : Forces 13 101 12 [1,0,10,4,11,8,9,6,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step227493 : Forces 13 101 12 [1,0,10,4,0,8,9,6,7,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step149222 : Forces 13 101 11 [1,0,10,4,0,8,9,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step227490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227491⟩, True.intro⟩, True.intro⟩, step227492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149223 : Forces 13 101 11 [1,0,0,4,10,8,9,6,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 22 ?_
  decide +kernel

theorem step149224 : Forces 13 101 11 [1,0,0,4,0,8,9,6,7,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87373 : Forces 13 101 10 [1,0,0,4,0,8,9,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step149220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149221⟩, step149222⟩, True.intro⟩, step149223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87374 : Forces 13 101 10 [1,0,0,4,0,8,0,6,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step42235 : Forces 13 101 9 [1,0,0,4,0,8,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step87369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87370⟩, step87371⟩, True.intro⟩, step87372⟩, True.intro⟩, step87373⟩, True.intro⟩, True.intro⟩, step87374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87375 : Forces 13 101 10 [1,0,0,4,0,0,8,6,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step227494 : Forces 13 101 12 [1,9,0,4,0,0,8,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227495 : Forces 13 101 12 [1,9,11,4,0,0,8,6,7,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step227496 : Forces 13 101 12 [1,9,0,4,11,0,8,6,7,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c9314498834518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2)] ?_
  decide +kernel

theorem step320789 : Forces 13 101 13 [1,9,0,4,0,11,8,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320790 : Forces 13 101 13 [1,9,12,4,0,11,8,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step320791 : Forces 13 101 13 [1,9,0,4,12,11,8,6,7,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step320792 : Forces 13 101 13 [1,9,0,4,0,11,8,6,7,12,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step227497 : Forces 13 101 12 [1,9,0,4,0,11,8,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step320789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320790⟩, True.intro⟩, step320791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227498 : Forces 13 101 12 [1,9,0,4,0,0,8,6,7,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step149225 : Forces 13 101 11 [1,9,0,4,0,0,8,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step227494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227495⟩, True.intro⟩, step227496⟩, step227497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87376 : Forces 13 101 10 [1,9,0,4,0,0,8,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149225
  decide +kernel

theorem step87377 : Forces 13 101 10 [1,0,9,4,0,0,8,6,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step87378 : Forces 13 101 10 [1,0,0,4,9,0,8,6,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step149226 : Forces 13 101 11 [1,0,0,4,0,9,8,6,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step320793 : Forces 13 101 13 [1,10,0,4,0,9,8,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320794 : Forces 13 101 13 [1,10,12,4,0,9,8,6,7,0,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step320795 : Forces 13 101 13 [1,10,0,4,12,9,8,6,7,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step320796 : Forces 13 101 13 [1,10,0,4,0,9,8,6,7,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227499 : Forces 13 101 12 [1,10,0,4,0,9,8,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step320793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320794⟩, True.intro⟩, step320795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149227 : Forces 13 101 11 [1,10,0,4,0,9,8,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227499
  decide +kernel

theorem step149228 : Forces 13 101 11 [1,0,10,4,0,9,8,6,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step149229 : Forces 13 101 11 [1,0,0,4,10,9,8,6,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step149230 : Forces 13 101 11 [1,0,0,4,0,9,8,6,7,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step87379 : Forces 13 101 10 [1,0,0,4,0,9,8,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step149226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149227⟩, step149228⟩, True.intro⟩, step149229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87380 : Forces 13 101 10 [1,0,0,4,0,0,8,6,7,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step42236 : Forces 13 101 9 [1,0,0,4,0,0,8,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step87375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87376⟩, step87377⟩, True.intro⟩, step87378⟩, step87379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42237 : Forces 13 101 9 [1,0,0,4,0,0,0,6,7,8,3,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step19112 : Forces 13 101 8 [1,0,0,4,0,0,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step42231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42232⟩, step42233⟩, True.intro⟩, step42234⟩, step42235⟩, step42236⟩, True.intro⟩, True.intro⟩, step42237⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
