import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step70959 : Forces 13 101 10 [1,3,0,0,0,0,7,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step70960 : Forces 13 101 10 [1,3,9,0,0,0,7,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step128856 : Forces 13 101 11 [1,3,0,9,0,0,7,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step128857 : Forces 13 101 11 [1,3,10,9,0,0,7,5,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x32992940949c89a2948),(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step203405 : Forces 13 101 12 [1,3,0,9,10,0,7,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step372397 : Forces 13 101 14 [1,3,11,9,10,0,7,5,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step372398 : Forces 13 101 14 [1,3,11,9,10,13,7,5,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step446093 : Forces 13 101 17 [1,3,11,9,10,0,7,5,13,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step446094 : Forces 13 101 17 [1,3,11,9,10,16,7,5,13,0,6,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step446095 : Forces 13 101 17 [1,3,11,9,10,0,7,5,13,16,6,2] [] Required := by
  refine collision 0 4 9 12 24 ?_
  decide +kernel

theorem step437013 : Forces 13 101 16 [1,3,11,9,10,0,7,5,13,0,6,2] [] Required := by
  refine splitGap ?_ step446093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415729 : Forces 13 101 15 [1,3,11,9,10,0,7,5,13,0,6,2] [] Required := by
  refine advance 0 3 ?_ step437013
  decide +kernel

theorem step372399 : Forces 13 101 14 [1,3,11,9,10,0,7,5,13,0,6,2] [] Required := by
  refine advance 1 3 ?_ step415729
  decide +kernel

theorem step372400 : Forces 13 101 14 [1,3,11,9,10,0,7,5,0,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step294205 : Forces 13 101 13 [1,3,11,9,10,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step372397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372398⟩, True.intro⟩, True.intro⟩, step372399⟩, step372400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203406 : Forces 13 101 12 [1,3,11,9,10,0,7,5,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294205
  decide +kernel

theorem step372401 : Forces 13 101 14 [1,3,0,9,10,11,7,5,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step415730 : Forces 13 101 15 [1,3,13,9,10,11,7,5,0,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step415731 : Forces 13 101 15 [1,3,13,9,10,11,7,5,14,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step415732 : Forces 13 101 15 [1,3,13,9,10,11,7,5,0,14,6,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step372402 : Forces 13 101 14 [1,3,13,9,10,11,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step415730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415731⟩, step415732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372403 : Forces 13 101 14 [1,3,0,9,10,11,7,5,13,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step372404 : Forces 13 101 14 [1,3,0,9,10,11,7,5,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step294206 : Forces 13 101 13 [1,3,0,9,10,11,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step372401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372403⟩, step372404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203407 : Forces 13 101 12 [1,3,0,9,10,11,7,5,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294206
  decide +kernel

theorem step372405 : Forces 13 101 14 [1,3,0,9,10,0,7,5,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372406 : Forces 13 101 14 [1,3,13,9,10,0,7,5,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step372407 : Forces 13 101 14 [1,3,0,9,10,13,7,5,11,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step372408 : Forces 13 101 14 [1,3,0,9,10,0,7,5,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step294207 : Forces 13 101 13 [1,3,0,9,10,0,7,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step372405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372406⟩, True.intro⟩, True.intro⟩, step372407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203408 : Forces 13 101 12 [1,3,0,9,10,0,7,5,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294207
  decide +kernel

theorem step203409 : Forces 13 101 12 [1,3,0,9,10,0,7,5,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step128858 : Forces 13 101 11 [1,3,0,9,10,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203406⟩, True.intro⟩, True.intro⟩, step203407⟩, True.intro⟩, True.intro⟩, step203408⟩, step203409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203410 : Forces 13 101 12 [1,3,0,9,0,10,7,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step203411 : Forces 13 101 12 [1,3,11,9,0,10,7,5,0,0,6,2] [] Required := by
  refine priced 9 [(2,p 0xca64a5025271e2948),(1,p 0x32992940949c294a)] ?_
  decide +kernel

theorem step372409 : Forces 13 101 14 [1,3,0,9,11,10,7,5,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step372410 : Forces 13 101 14 [1,3,13,9,11,10,7,5,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step415733 : Forces 13 101 15 [1,3,0,9,11,10,7,5,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415734 : Forces 13 101 15 [1,3,14,9,11,10,7,5,13,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step415735 : Forces 13 101 15 [1,3,0,9,11,10,7,5,13,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step372411 : Forces 13 101 14 [1,3,0,9,11,10,7,5,13,0,6,2] [] Required := by
  refine splitGap ?_ step415733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372412 : Forces 13 101 14 [1,3,0,9,11,10,7,5,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step294208 : Forces 13 101 13 [1,3,0,9,11,10,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step372409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372411⟩, step372412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203412 : Forces 13 101 12 [1,3,0,9,11,10,7,5,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294208
  decide +kernel

theorem step372413 : Forces 13 101 14 [1,3,0,9,0,10,7,5,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372414 : Forces 13 101 14 [1,3,13,9,0,10,7,5,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step372415 : Forces 13 101 14 [1,3,0,9,13,10,7,5,11,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step415736 : Forces 13 101 15 [1,3,0,9,0,10,7,5,11,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step415737 : Forces 13 101 15 [1,3,14,9,0,10,7,5,11,13,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step415738 : Forces 13 101 15 [1,3,0,9,14,10,7,5,11,13,6,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step372416 : Forces 13 101 14 [1,3,0,9,0,10,7,5,11,13,6,2] [] Required := by
  refine splitGap ?_ step415736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415737⟩, True.intro⟩, step415738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294209 : Forces 13 101 13 [1,3,0,9,0,10,7,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step372413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372414⟩, True.intro⟩, step372415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203413 : Forces 13 101 12 [1,3,0,9,0,10,7,5,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294209
  decide +kernel

theorem step203414 : Forces 13 101 12 [1,3,0,9,0,10,7,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step128859 : Forces 13 101 11 [1,3,0,9,0,10,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203411⟩, True.intro⟩, step203412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203413⟩, step203414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203415 : Forces 13 101 12 [1,3,0,9,0,0,7,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step203416 : Forces 13 101 12 [1,3,11,9,0,0,7,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step372417 : Forces 13 101 14 [1,3,0,9,11,0,7,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372418 : Forces 13 101 14 [1,3,13,9,11,0,7,5,10,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step372419 : Forces 13 101 14 [1,3,0,9,11,13,7,5,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step372420 : Forces 13 101 14 [1,3,0,9,11,0,7,5,10,13,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step294210 : Forces 13 101 13 [1,3,0,9,11,0,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step372417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372418⟩, True.intro⟩, True.intro⟩, step372419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203417 : Forces 13 101 12 [1,3,0,9,11,0,7,5,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294210
  decide +kernel

theorem step372421 : Forces 13 101 14 [1,3,0,9,0,11,7,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372422 : Forces 13 101 14 [1,3,13,9,0,11,7,5,10,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step372423 : Forces 13 101 14 [1,3,0,9,13,11,7,5,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step372424 : Forces 13 101 14 [1,3,0,9,0,11,7,5,10,13,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step294211 : Forces 13 101 13 [1,3,0,9,0,11,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step372421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372422⟩, True.intro⟩, step372423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203418 : Forces 13 101 12 [1,3,0,9,0,11,7,5,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294211
  decide +kernel

theorem step203419 : Forces 13 101 12 [1,3,0,9,0,0,7,5,10,11,6,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step128860 : Forces 13 101 11 [1,3,0,9,0,0,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step203415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203416⟩, True.intro⟩, step203417⟩, step203418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203420 : Forces 13 101 12 [1,3,0,9,0,0,7,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step203421 : Forces 13 101 12 [1,3,11,9,0,0,7,5,0,10,6,2] [] Required := by
  refine priced 8 [(1,p 0xa92940949c79a2948),(1,p 0x4c94a079a2948),(1,p 0x4c94a07962948)] ?_
  decide +kernel

theorem step372425 : Forces 13 101 14 [1,3,0,9,11,0,7,5,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step372426 : Forces 13 101 14 [1,3,13,9,11,0,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step372427 : Forces 13 101 14 [1,3,0,9,11,13,7,5,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step372428 : Forces 13 101 14 [1,3,0,9,11,0,7,5,13,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step294212 : Forces 13 101 13 [1,3,0,9,11,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step372425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372426⟩, True.intro⟩, True.intro⟩, step372427⟩, True.intro⟩, True.intro⟩, step372428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203422 : Forces 13 101 12 [1,3,0,9,11,0,7,5,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step294212
  decide +kernel

theorem step203423 : Forces 13 101 12 [1,3,0,9,0,11,7,5,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step203424 : Forces 13 101 12 [1,3,0,9,0,0,7,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step128861 : Forces 13 101 11 [1,3,0,9,0,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step203420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203421⟩, True.intro⟩, step203422⟩, step203423⟩, True.intro⟩, True.intro⟩, step203424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70961 : Forces 13 101 10 [1,3,0,9,0,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step128856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128857⟩, True.intro⟩, step128858⟩, step128859⟩, True.intro⟩, True.intro⟩, step128860⟩, step128861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128862 : Forces 13 101 11 [1,3,0,0,9,0,7,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step128863 : Forces 13 101 11 [1,3,10,0,9,0,7,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step203425 : Forces 13 101 12 [1,3,0,10,9,0,7,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step372429 : Forces 13 101 14 [1,3,11,10,9,0,7,5,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step372430 : Forces 13 101 14 [1,3,11,10,9,13,7,5,0,0,6,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step372431 : Forces 13 101 14 [1,3,11,10,9,0,7,5,13,0,6,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step372432 : Forces 13 101 14 [1,3,11,10,9,0,7,5,0,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step294213 : Forces 13 101 13 [1,3,11,10,9,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step372429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372430⟩, True.intro⟩, True.intro⟩, step372431⟩, step372432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203426 : Forces 13 101 12 [1,3,11,10,9,0,7,5,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294213
  decide +kernel

theorem step372433 : Forces 13 101 14 [1,3,0,10,9,11,7,5,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step372434 : Forces 13 101 14 [1,3,13,10,9,11,7,5,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step372435 : Forces 13 101 14 [1,3,0,10,9,11,7,5,13,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step372436 : Forces 13 101 14 [1,3,0,10,9,11,7,5,0,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step294214 : Forces 13 101 13 [1,3,0,10,9,11,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step372433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372435⟩, step372436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203427 : Forces 13 101 12 [1,3,0,10,9,11,7,5,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294214
  decide +kernel

theorem step372437 : Forces 13 101 14 [1,3,0,10,9,0,7,5,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372438 : Forces 13 101 14 [1,3,13,10,9,0,7,5,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step415739 : Forces 13 101 15 [1,3,0,10,9,13,7,5,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415740 : Forces 13 101 15 [1,3,14,10,9,13,7,5,11,0,6,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step415741 : Forces 13 101 15 [1,3,0,10,9,13,7,5,11,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step372439 : Forces 13 101 14 [1,3,0,10,9,13,7,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step415739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372440 : Forces 13 101 14 [1,3,0,10,9,0,7,5,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step294215 : Forces 13 101 13 [1,3,0,10,9,0,7,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step372437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372438⟩, True.intro⟩, True.intro⟩, step372439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203428 : Forces 13 101 12 [1,3,0,10,9,0,7,5,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294215
  decide +kernel

theorem step203429 : Forces 13 101 12 [1,3,0,10,9,0,7,5,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step128864 : Forces 13 101 11 [1,3,0,10,9,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203426⟩, True.intro⟩, True.intro⟩, step203427⟩, True.intro⟩, True.intro⟩, step203428⟩, step203429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203430 : Forces 13 101 12 [1,3,0,0,9,10,7,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step203431 : Forces 13 101 12 [1,3,11,0,9,10,7,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step372441 : Forces 13 101 14 [1,3,0,11,9,10,7,5,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step372442 : Forces 13 101 14 [1,3,13,11,9,10,7,5,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step415742 : Forces 13 101 15 [1,3,0,11,9,10,7,5,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415743 : Forces 13 101 15 [1,3,14,11,9,10,7,5,13,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step415744 : Forces 13 101 15 [1,3,0,11,9,10,7,5,13,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step372443 : Forces 13 101 14 [1,3,0,11,9,10,7,5,13,0,6,2] [] Required := by
  refine splitGap ?_ step415742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372444 : Forces 13 101 14 [1,3,0,11,9,10,7,5,0,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step294216 : Forces 13 101 13 [1,3,0,11,9,10,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step372441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372443⟩, step372444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203432 : Forces 13 101 12 [1,3,0,11,9,10,7,5,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294216
  decide +kernel

theorem step372445 : Forces 13 101 14 [1,3,0,0,9,10,7,5,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step372446 : Forces 13 101 14 [1,3,13,0,9,10,7,5,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step372447 : Forces 13 101 14 [1,3,0,13,9,10,7,5,11,0,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step372448 : Forces 13 101 14 [1,3,0,0,9,10,7,5,11,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step294217 : Forces 13 101 13 [1,3,0,0,9,10,7,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step372445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372446⟩, step372447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203433 : Forces 13 101 12 [1,3,0,0,9,10,7,5,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294217
  decide +kernel

theorem step203434 : Forces 13 101 12 [1,3,0,0,9,10,7,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step128865 : Forces 13 101 11 [1,3,0,0,9,10,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203431⟩, step203432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203433⟩, step203434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203435 : Forces 13 101 12 [1,3,0,0,9,0,7,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step203436 : Forces 13 101 12 [1,3,11,0,9,0,7,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step372449 : Forces 13 101 14 [1,3,0,11,9,0,7,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step415745 : Forces 13 101 15 [1,3,13,11,9,0,7,5,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step415746 : Forces 13 101 15 [1,3,13,11,9,14,7,5,10,0,6,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step415747 : Forces 13 101 15 [1,3,13,11,9,0,7,5,10,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step372450 : Forces 13 101 14 [1,3,13,11,9,0,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step415745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372451 : Forces 13 101 14 [1,3,0,11,9,13,7,5,10,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step372452 : Forces 13 101 14 [1,3,0,11,9,0,7,5,10,13,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step294218 : Forces 13 101 13 [1,3,0,11,9,0,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step372449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372450⟩, True.intro⟩, True.intro⟩, step372451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203437 : Forces 13 101 12 [1,3,0,11,9,0,7,5,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294218
  decide +kernel

theorem step372453 : Forces 13 101 14 [1,3,0,0,9,11,7,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step415748 : Forces 13 101 15 [1,3,13,0,9,11,7,5,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step415749 : Forces 13 101 15 [1,3,13,14,9,11,7,5,10,0,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step415750 : Forces 13 101 15 [1,3,13,0,9,11,7,5,10,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step372454 : Forces 13 101 14 [1,3,13,0,9,11,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step415748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372455 : Forces 13 101 14 [1,3,0,13,9,11,7,5,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step372456 : Forces 13 101 14 [1,3,0,0,9,11,7,5,10,13,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step294219 : Forces 13 101 13 [1,3,0,0,9,11,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step372453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372454⟩, step372455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203438 : Forces 13 101 12 [1,3,0,0,9,11,7,5,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294219
  decide +kernel

theorem step203439 : Forces 13 101 12 [1,3,0,0,9,0,7,5,10,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x992628d2c518828c2)] ?_
  decide +kernel

theorem step128866 : Forces 13 101 11 [1,3,0,0,9,0,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step203435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203436⟩, step203437⟩, True.intro⟩, step203438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203440 : Forces 13 101 12 [1,3,0,0,9,0,7,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step203441 : Forces 13 101 12 [1,3,11,0,9,0,7,5,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step372457 : Forces 13 101 14 [1,3,0,11,9,0,7,5,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step372458 : Forces 13 101 14 [1,3,13,11,9,0,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step372459 : Forces 13 101 14 [1,3,0,11,9,13,7,5,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step372460 : Forces 13 101 14 [1,3,0,11,9,0,7,5,13,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step294220 : Forces 13 101 13 [1,3,0,11,9,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step372457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372458⟩, True.intro⟩, True.intro⟩, step372459⟩, True.intro⟩, True.intro⟩, step372460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203442 : Forces 13 101 12 [1,3,0,11,9,0,7,5,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step294220
  decide +kernel

theorem step203443 : Forces 13 101 12 [1,3,0,0,9,11,7,5,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step203444 : Forces 13 101 12 [1,3,0,0,9,0,7,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step128867 : Forces 13 101 11 [1,3,0,0,9,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step203440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203441⟩, step203442⟩, True.intro⟩, step203443⟩, True.intro⟩, True.intro⟩, step203444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70962 : Forces 13 101 10 [1,3,0,0,9,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step128862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128863⟩, step128864⟩, True.intro⟩, step128865⟩, True.intro⟩, True.intro⟩, step128866⟩, step128867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128868 : Forces 13 101 11 [1,3,0,0,0,9,7,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step128869 : Forces 13 101 11 [1,3,10,0,0,9,7,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x152529162108)] ?_
  decide +kernel

theorem step203445 : Forces 13 101 12 [1,3,0,10,0,9,7,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step203446 : Forces 13 101 12 [1,3,11,10,0,9,7,5,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step203447 : Forces 13 101 12 [1,3,0,10,11,9,7,5,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step203448 : Forces 13 101 12 [1,3,0,10,0,9,7,5,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step372461 : Forces 13 101 14 [1,3,0,10,0,9,7,5,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step372462 : Forces 13 101 14 [1,3,13,10,0,9,7,5,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step415751 : Forces 13 101 15 [1,3,0,10,13,9,7,5,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415752 : Forces 13 101 15 [1,3,14,10,13,9,7,5,0,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step415753 : Forces 13 101 15 [1,3,0,10,13,9,7,5,14,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step372463 : Forces 13 101 14 [1,3,0,10,13,9,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step415751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415754 : Forces 13 101 15 [1,3,0,10,0,9,7,5,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step415755 : Forces 13 101 15 [1,3,14,10,0,9,7,5,13,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step415756 : Forces 13 101 15 [1,3,0,10,14,9,7,5,13,11,6,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step372464 : Forces 13 101 14 [1,3,0,10,0,9,7,5,13,11,6,2] [] Required := by
  refine splitGap ?_ step415754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415755⟩, True.intro⟩, step415756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294221 : Forces 13 101 13 [1,3,0,10,0,9,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step372461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372462⟩, True.intro⟩, step372463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203449 : Forces 13 101 12 [1,3,0,10,0,9,7,5,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step294221
  decide +kernel

theorem step128870 : Forces 13 101 11 [1,3,0,10,0,9,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203446⟩, True.intro⟩, step203447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203448⟩, step203449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203450 : Forces 13 101 12 [1,3,0,0,10,9,7,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step203451 : Forces 13 101 12 [1,3,11,0,10,9,7,5,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x32992940949c58841842082102),(2,p 0x194c94a02908),(2,p 0x154c94a02108)] ?_
  decide +kernel

theorem step203452 : Forces 13 101 12 [1,3,0,11,10,9,7,5,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step203453 : Forces 13 101 12 [1,3,0,0,10,9,7,5,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step203454 : Forces 13 101 12 [1,3,0,0,10,9,7,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step128871 : Forces 13 101 11 [1,3,0,0,10,9,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203451⟩, step203452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203453⟩, step203454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203455 : Forces 13 101 12 [1,3,0,0,0,9,7,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step203456 : Forces 13 101 12 [1,3,11,0,0,9,7,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step372465 : Forces 13 101 14 [1,3,0,11,0,9,7,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372466 : Forces 13 101 14 [1,3,13,11,0,9,7,5,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step372467 : Forces 13 101 14 [1,3,0,11,13,9,7,5,10,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step372468 : Forces 13 101 14 [1,3,0,11,0,9,7,5,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step294222 : Forces 13 101 13 [1,3,0,11,0,9,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step372465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372466⟩, True.intro⟩, step372467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203457 : Forces 13 101 12 [1,3,0,11,0,9,7,5,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294222
  decide +kernel

theorem step372469 : Forces 13 101 14 [1,3,0,0,11,9,7,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step372470 : Forces 13 101 14 [1,3,13,0,11,9,7,5,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step415757 : Forces 13 101 15 [1,3,0,13,11,9,7,5,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415758 : Forces 13 101 15 [1,3,14,13,11,9,7,5,10,0,6,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step415759 : Forces 13 101 15 [1,3,0,13,11,9,7,5,10,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step372471 : Forces 13 101 14 [1,3,0,13,11,9,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step415757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372472 : Forces 13 101 14 [1,3,0,0,11,9,7,5,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step294223 : Forces 13 101 13 [1,3,0,0,11,9,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step372469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372470⟩, step372471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203458 : Forces 13 101 12 [1,3,0,0,11,9,7,5,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294223
  decide +kernel

theorem step203459 : Forces 13 101 12 [1,3,0,0,0,9,7,5,10,11,6,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step128872 : Forces 13 101 11 [1,3,0,0,0,9,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step203455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203456⟩, step203457⟩, step203458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128873 : Forces 13 101 11 [1,3,0,0,0,9,7,5,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step70963 : Forces 13 101 10 [1,3,0,0,0,9,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step128868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128869⟩, step128870⟩, step128871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128872⟩, step128873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128874 : Forces 13 101 11 [1,3,0,0,0,0,7,5,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step128875 : Forces 13 101 11 [1,3,10,0,0,0,7,5,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step203460 : Forces 13 101 12 [1,3,0,10,0,0,7,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step203461 : Forces 13 101 12 [1,3,11,10,0,0,7,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step203462 : Forces 13 101 12 [1,3,0,10,11,0,7,5,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step372473 : Forces 13 101 14 [1,3,0,10,0,11,7,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372474 : Forces 13 101 14 [1,3,13,10,0,11,7,5,9,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step372475 : Forces 13 101 14 [1,3,0,10,13,11,7,5,9,0,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step372476 : Forces 13 101 14 [1,3,0,10,0,11,7,5,9,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step294224 : Forces 13 101 13 [1,3,0,10,0,11,7,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372474⟩, True.intro⟩, step372475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203463 : Forces 13 101 12 [1,3,0,10,0,11,7,5,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294224
  decide +kernel

theorem step203464 : Forces 13 101 12 [1,3,0,10,0,0,7,5,9,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step128876 : Forces 13 101 11 [1,3,0,10,0,0,7,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step203460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203461⟩, True.intro⟩, step203462⟩, step203463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203465 : Forces 13 101 12 [1,3,0,0,10,0,7,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step203466 : Forces 13 101 12 [1,3,11,0,10,0,7,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step203467 : Forces 13 101 12 [1,3,0,11,10,0,7,5,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step203468 : Forces 13 101 12 [1,3,0,0,10,11,7,5,9,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step203469 : Forces 13 101 12 [1,3,0,0,10,0,7,5,9,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step128877 : Forces 13 101 11 [1,3,0,0,10,0,7,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step203465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203466⟩, step203467⟩, True.intro⟩, step203468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203470 : Forces 13 101 12 [1,3,0,0,0,10,7,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step203471 : Forces 13 101 12 [1,3,11,0,0,10,7,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step372477 : Forces 13 101 14 [1,3,0,11,0,10,7,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372478 : Forces 13 101 14 [1,3,13,11,0,10,7,5,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step437014 : Forces 13 101 16 [1,3,0,11,13,10,7,5,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437015 : Forces 13 101 16 [1,3,15,11,13,10,7,5,9,0,6,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step437016 : Forces 13 101 16 [1,3,0,11,13,10,7,5,9,15,6,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step415760 : Forces 13 101 15 [1,3,0,11,13,10,7,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step437014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372479 : Forces 13 101 14 [1,3,0,11,13,10,7,5,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step415760
  decide +kernel

theorem step372480 : Forces 13 101 14 [1,3,0,11,0,10,7,5,9,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step294225 : Forces 13 101 13 [1,3,0,11,0,10,7,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372478⟩, True.intro⟩, step372479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203472 : Forces 13 101 12 [1,3,0,11,0,10,7,5,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step294225
  decide +kernel

theorem step203473 : Forces 13 101 12 [1,3,0,0,11,10,7,5,9,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step203474 : Forces 13 101 12 [1,3,0,0,0,10,7,5,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step128878 : Forces 13 101 11 [1,3,0,0,0,10,7,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step203470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203471⟩, step203472⟩, step203473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128879 : Forces 13 101 11 [1,3,0,0,0,0,7,5,9,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step70964 : Forces 13 101 10 [1,3,0,0,0,0,7,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step128874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128875⟩, step128876⟩, step128877⟩, step128878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128880 : Forces 13 101 11 [1,3,0,0,0,0,7,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step128881 : Forces 13 101 11 [1,3,10,0,0,0,7,5,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a46962108)] ?_
  decide +kernel

theorem step203475 : Forces 13 101 12 [1,3,0,10,0,0,7,5,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step203476 : Forces 13 101 12 [1,3,11,10,0,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step372481 : Forces 13 101 14 [1,3,0,10,11,0,7,5,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step372482 : Forces 13 101 14 [1,3,13,10,11,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415761 : Forces 13 101 15 [1,3,0,10,11,13,7,5,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415762 : Forces 13 101 15 [1,3,14,10,11,13,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415763 : Forces 13 101 15 [1,3,0,10,11,13,7,5,14,9,6,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step372483 : Forces 13 101 14 [1,3,0,10,11,13,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step415761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372484 : Forces 13 101 14 [1,3,0,10,11,0,7,5,13,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step294226 : Forces 13 101 13 [1,3,0,10,11,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step372481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372482⟩, True.intro⟩, True.intro⟩, step372483⟩, True.intro⟩, True.intro⟩, step372484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203477 : Forces 13 101 12 [1,3,0,10,11,0,7,5,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step294226
  decide +kernel

theorem step372485 : Forces 13 101 14 [1,3,0,10,0,11,7,5,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step372486 : Forces 13 101 14 [1,3,13,10,0,11,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step372487 : Forces 13 101 14 [1,3,0,10,13,11,7,5,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step372488 : Forces 13 101 14 [1,3,0,10,0,11,7,5,13,9,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step294227 : Forces 13 101 13 [1,3,0,10,0,11,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step372485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372486⟩, True.intro⟩, step372487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203478 : Forces 13 101 12 [1,3,0,10,0,11,7,5,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step294227
  decide +kernel

theorem step203479 : Forces 13 101 12 [1,3,0,10,0,0,7,5,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step128882 : Forces 13 101 11 [1,3,0,10,0,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step203475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203476⟩, True.intro⟩, step203477⟩, step203478⟩, True.intro⟩, True.intro⟩, step203479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203480 : Forces 13 101 12 [1,3,0,0,10,0,7,5,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step203481 : Forces 13 101 12 [1,3,11,0,10,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step372489 : Forces 13 101 14 [1,3,0,11,10,0,7,5,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step372490 : Forces 13 101 14 [1,3,13,11,10,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415764 : Forces 13 101 15 [1,3,0,11,10,13,7,5,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415765 : Forces 13 101 15 [1,3,14,11,10,13,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415766 : Forces 13 101 15 [1,3,0,11,10,13,7,5,14,9,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step372491 : Forces 13 101 14 [1,3,0,11,10,13,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step415764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372492 : Forces 13 101 14 [1,3,0,11,10,0,7,5,13,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step294228 : Forces 13 101 13 [1,3,0,11,10,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step372489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372490⟩, True.intro⟩, True.intro⟩, step372491⟩, True.intro⟩, True.intro⟩, step372492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203482 : Forces 13 101 12 [1,3,0,11,10,0,7,5,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step294228
  decide +kernel

theorem step372493 : Forces 13 101 14 [1,3,0,0,10,11,7,5,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step372494 : Forces 13 101 14 [1,3,13,0,10,11,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step372495 : Forces 13 101 14 [1,3,0,13,10,11,7,5,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step372496 : Forces 13 101 14 [1,3,0,0,10,11,7,5,13,9,6,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step294229 : Forces 13 101 13 [1,3,0,0,10,11,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step372493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372494⟩, step372495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203483 : Forces 13 101 12 [1,3,0,0,10,11,7,5,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step294229
  decide +kernel

theorem step203484 : Forces 13 101 12 [1,3,0,0,10,0,7,5,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step128883 : Forces 13 101 11 [1,3,0,0,10,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step203480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203481⟩, step203482⟩, True.intro⟩, step203483⟩, True.intro⟩, True.intro⟩, step203484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128884 : Forces 13 101 11 [1,3,0,0,0,10,7,5,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step128885 : Forces 13 101 11 [1,3,0,0,0,0,7,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step70965 : Forces 13 101 10 [1,3,0,0,0,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step128880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128881⟩, step128882⟩, step128883⟩, step128884⟩, True.intro⟩, True.intro⟩, step128885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33059 : Forces 13 101 9 [1,3,0,0,0,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step70959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70960⟩, step70961⟩, step70962⟩, step70963⟩, True.intro⟩, True.intro⟩, step70964⟩, step70965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14632 : Forces 13 101 8 [1,3,0,0,0,0,7,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33059
  decide +kernel

end Pure13L101
