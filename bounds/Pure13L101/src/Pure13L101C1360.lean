import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step142373 : Forces 13 101 11 [1,4,0,0,0,7,9,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step142374 : Forces 13 101 11 [1,4,10,0,0,7,9,3,0,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x194c94a06962106),(1,p 0x174c94a06962106),(1,p 0x5d32528162108),(1,p 0x5532528162108)] ?_
  decide +kernel

theorem step220469 : Forces 13 101 12 [1,4,0,10,0,7,9,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step220470 : Forces 13 101 12 [1,4,11,10,0,7,9,3,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step384233 : Forces 13 101 14 [1,4,0,10,11,7,9,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step384234 : Forces 13 101 14 [1,4,13,10,11,7,9,3,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step384235 : Forces 13 101 14 [1,4,0,10,11,7,9,3,13,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step384236 : Forces 13 101 14 [1,4,0,10,11,7,9,3,0,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step313703 : Forces 13 101 13 [1,4,0,10,11,7,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384235⟩, step384236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220471 : Forces 13 101 12 [1,4,0,10,11,7,9,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313703
  decide +kernel

theorem step384237 : Forces 13 101 14 [1,4,0,10,0,7,9,3,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step384238 : Forces 13 101 14 [1,4,13,10,0,7,9,3,11,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step384239 : Forces 13 101 14 [1,4,0,10,13,7,9,3,11,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step384240 : Forces 13 101 14 [1,4,0,10,0,7,9,3,11,13,6,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step313704 : Forces 13 101 13 [1,4,0,10,0,7,9,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step384237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384238⟩, True.intro⟩, step384239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220472 : Forces 13 101 12 [1,4,0,10,0,7,9,3,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313704
  decide +kernel

theorem step220473 : Forces 13 101 12 [1,4,0,10,0,7,9,3,0,11,6,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step142375 : Forces 13 101 11 [1,4,0,10,0,7,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220470⟩, True.intro⟩, step220471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220472⟩, step220473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220474 : Forces 13 101 12 [1,4,0,0,10,7,9,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step220475 : Forces 13 101 12 [1,4,11,0,10,7,9,3,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step384241 : Forces 13 101 14 [1,4,0,11,10,7,9,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step384242 : Forces 13 101 14 [1,4,13,11,10,7,9,3,0,0,6,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step384243 : Forces 13 101 14 [1,4,0,11,10,7,9,3,13,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step384244 : Forces 13 101 14 [1,4,0,11,10,7,9,3,0,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step313705 : Forces 13 101 13 [1,4,0,11,10,7,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384243⟩, step384244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220476 : Forces 13 101 12 [1,4,0,11,10,7,9,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313705
  decide +kernel

theorem step384245 : Forces 13 101 14 [1,4,0,0,10,7,9,3,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step384246 : Forces 13 101 14 [1,4,13,0,10,7,9,3,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step384247 : Forces 13 101 14 [1,4,0,13,10,7,9,3,11,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step384248 : Forces 13 101 14 [1,4,0,0,10,7,9,3,11,13,6,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step313706 : Forces 13 101 13 [1,4,0,0,10,7,9,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step384245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384246⟩, step384247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220477 : Forces 13 101 12 [1,4,0,0,10,7,9,3,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313706
  decide +kernel

theorem step220478 : Forces 13 101 12 [1,4,0,0,10,7,9,3,0,11,6,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step142376 : Forces 13 101 11 [1,4,0,0,10,7,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220475⟩, step220476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220477⟩, step220478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220479 : Forces 13 101 12 [1,4,0,0,0,7,9,3,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step220480 : Forces 13 101 12 [1,4,11,0,0,7,9,3,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step422135 : Forces 13 101 15 [1,4,0,11,0,7,9,3,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step422136 : Forces 13 101 15 [1,4,14,11,0,7,9,3,10,0,6,2] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step440204 : Forces 13 101 16 [1,4,0,11,14,7,9,3,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440205 : Forces 13 101 16 [1,4,15,11,14,7,9,3,10,0,6,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step440206 : Forces 13 101 16 [1,4,0,11,14,7,9,3,10,15,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step422137 : Forces 13 101 15 [1,4,0,11,14,7,9,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step440204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422138 : Forces 13 101 15 [1,4,0,11,0,7,9,3,10,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384249 : Forces 13 101 14 [1,4,0,11,0,7,9,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step422135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422136⟩, True.intro⟩, step422137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313707 : Forces 13 101 13 [1,4,0,11,0,7,9,3,10,0,6,2] [] Required := by
  refine advance 7 9 ?_ step384249
  decide +kernel

theorem step220481 : Forces 13 101 12 [1,4,0,11,0,7,9,3,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313707
  decide +kernel

theorem step422139 : Forces 13 101 15 [1,4,0,0,11,7,9,3,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step422140 : Forces 13 101 15 [1,4,14,0,11,7,9,3,10,0,6,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step440207 : Forces 13 101 16 [1,4,0,14,11,7,9,3,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440208 : Forces 13 101 16 [1,4,15,14,11,7,9,3,10,0,6,2] [] Required := by
  refine collision 2 4 5 9 29 ?_
  decide +kernel

theorem step440209 : Forces 13 101 16 [1,4,0,14,11,7,9,3,10,15,6,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step422141 : Forces 13 101 15 [1,4,0,14,11,7,9,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step440207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422142 : Forces 13 101 15 [1,4,0,0,11,7,9,3,10,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384250 : Forces 13 101 14 [1,4,0,0,11,7,9,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step422139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422140⟩, step422141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313708 : Forces 13 101 13 [1,4,0,0,11,7,9,3,10,0,6,2] [] Required := by
  refine advance 7 9 ?_ step384250
  decide +kernel

theorem step220482 : Forces 13 101 12 [1,4,0,0,11,7,9,3,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step313708
  decide +kernel

theorem step220483 : Forces 13 101 12 [1,4,0,0,0,7,9,3,10,11,6,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step142377 : Forces 13 101 11 [1,4,0,0,0,7,9,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step220479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220480⟩, step220481⟩, step220482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142378 : Forces 13 101 11 [1,4,0,0,0,7,9,3,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step81580 : Forces 13 101 10 [1,4,0,0,0,7,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step142373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142374⟩, step142375⟩, step142376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142377⟩, step142378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142379 : Forces 13 101 11 [1,4,0,0,0,7,0,3,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step220484 : Forces 13 101 12 [1,4,10,0,0,7,0,3,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step384251 : Forces 13 101 14 [1,4,10,11,0,7,0,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step447624 : Forces 13 101 17 [1,4,10,11,13,7,0,3,9,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447625 : Forces 13 101 17 [1,4,10,11,13,7,16,3,9,0,6,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step447626 : Forces 13 101 17 [1,4,10,11,13,7,0,3,9,16,6,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step440210 : Forces 13 101 16 [1,4,10,11,13,7,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step447624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447625⟩, True.intro⟩, True.intro⟩, step447626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422143 : Forces 13 101 15 [1,4,10,11,13,7,0,3,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step440210
  decide +kernel

theorem step384252 : Forces 13 101 14 [1,4,10,11,13,7,0,3,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step422143
  decide +kernel

theorem step384253 : Forces 13 101 14 [1,4,10,11,0,7,13,3,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step384254 : Forces 13 101 14 [1,4,10,11,0,7,0,3,9,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step313709 : Forces 13 101 13 [1,4,10,11,0,7,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384252⟩, True.intro⟩, step384253⟩, True.intro⟩, True.intro⟩, step384254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220485 : Forces 13 101 12 [1,4,10,11,0,7,0,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313709
  decide +kernel

theorem step384255 : Forces 13 101 14 [1,4,10,0,11,7,0,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step447627 : Forces 13 101 17 [1,4,10,13,11,7,0,3,9,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447628 : Forces 13 101 17 [1,4,10,13,11,7,16,3,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step447629 : Forces 13 101 17 [1,4,10,13,11,7,0,3,9,16,6,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step440211 : Forces 13 101 16 [1,4,10,13,11,7,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step447627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447628⟩, True.intro⟩, True.intro⟩, step447629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422144 : Forces 13 101 15 [1,4,10,13,11,7,0,3,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step440211
  decide +kernel

theorem step384256 : Forces 13 101 14 [1,4,10,13,11,7,0,3,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step422144
  decide +kernel

theorem step384257 : Forces 13 101 14 [1,4,10,0,11,7,13,3,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step447630 : Forces 13 101 17 [1,4,10,0,11,7,0,3,9,13,6,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447631 : Forces 13 101 17 [1,4,10,16,11,7,0,3,9,13,6,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step447632 : Forces 13 101 17 [1,4,10,0,11,7,16,3,9,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step440212 : Forces 13 101 16 [1,4,10,0,11,7,0,3,9,13,6,2] [] Required := by
  refine splitGap ?_ step447630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447631⟩, True.intro⟩, True.intro⟩, step447632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422145 : Forces 13 101 15 [1,4,10,0,11,7,0,3,9,13,6,2] [] Required := by
  refine advance 0 3 ?_ step440212
  decide +kernel

theorem step384258 : Forces 13 101 14 [1,4,10,0,11,7,0,3,9,13,6,2] [] Required := by
  refine advance 1 3 ?_ step422145
  decide +kernel

theorem step313710 : Forces 13 101 13 [1,4,10,0,11,7,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384256⟩, True.intro⟩, True.intro⟩, step384257⟩, True.intro⟩, True.intro⟩, step384258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220486 : Forces 13 101 12 [1,4,10,0,11,7,0,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313710
  decide +kernel

theorem step220487 : Forces 13 101 12 [1,4,10,0,0,7,11,3,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step220488 : Forces 13 101 12 [1,4,10,0,0,7,0,3,9,11,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x1320e61e58841842082102),(1111,p 0x111ce61a2108),(3334,p 0x162108)] ?_
  decide +kernel

theorem step142380 : Forces 13 101 11 [1,4,10,0,0,7,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step220484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220485⟩, step220486⟩, True.intro⟩, step220487⟩, True.intro⟩, True.intro⟩, step220488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220489 : Forces 13 101 12 [1,4,0,10,0,7,0,3,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step384259 : Forces 13 101 14 [1,4,11,10,0,7,0,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step422146 : Forces 13 101 15 [1,4,11,10,13,7,0,3,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422147 : Forces 13 101 15 [1,4,11,10,13,7,14,3,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step422148 : Forces 13 101 15 [1,4,11,10,13,7,0,3,9,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step384260 : Forces 13 101 14 [1,4,11,10,13,7,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step422146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422147⟩, True.intro⟩, True.intro⟩, step422148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384261 : Forces 13 101 14 [1,4,11,10,0,7,13,3,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step384262 : Forces 13 101 14 [1,4,11,10,0,7,0,3,9,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step313711 : Forces 13 101 13 [1,4,11,10,0,7,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384260⟩, True.intro⟩, step384261⟩, True.intro⟩, True.intro⟩, step384262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220490 : Forces 13 101 12 [1,4,11,10,0,7,0,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313711
  decide +kernel

theorem step384263 : Forces 13 101 14 [1,4,0,10,11,7,0,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step384264 : Forces 13 101 14 [1,4,13,10,11,7,0,3,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step422149 : Forces 13 101 15 [1,4,0,10,11,7,13,3,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422150 : Forces 13 101 15 [1,4,14,10,11,7,13,3,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step422151 : Forces 13 101 15 [1,4,0,10,11,7,13,3,9,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step384265 : Forces 13 101 14 [1,4,0,10,11,7,13,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step422149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384266 : Forces 13 101 14 [1,4,0,10,11,7,0,3,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step313712 : Forces 13 101 13 [1,4,0,10,11,7,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384265⟩, True.intro⟩, True.intro⟩, step384266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220491 : Forces 13 101 12 [1,4,0,10,11,7,0,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313712
  decide +kernel

theorem step384267 : Forces 13 101 14 [1,4,0,10,0,7,11,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step384268 : Forces 13 101 14 [1,4,13,10,0,7,11,3,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step384269 : Forces 13 101 14 [1,4,0,10,13,7,11,3,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step384270 : Forces 13 101 14 [1,4,0,10,0,7,11,3,9,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step313713 : Forces 13 101 13 [1,4,0,10,0,7,11,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384268⟩, True.intro⟩, step384269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220492 : Forces 13 101 12 [1,4,0,10,0,7,11,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313713
  decide +kernel

theorem step220493 : Forces 13 101 12 [1,4,0,10,0,7,0,3,9,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step142381 : Forces 13 101 11 [1,4,0,10,0,7,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step220489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220490⟩, True.intro⟩, step220491⟩, True.intro⟩, step220492⟩, True.intro⟩, True.intro⟩, step220493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220494 : Forces 13 101 12 [1,4,0,0,10,7,0,3,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step384271 : Forces 13 101 14 [1,4,11,0,10,7,0,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step422152 : Forces 13 101 15 [1,4,11,13,10,7,0,3,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422153 : Forces 13 101 15 [1,4,11,13,10,7,14,3,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step422154 : Forces 13 101 15 [1,4,11,13,10,7,0,3,9,14,6,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step384272 : Forces 13 101 14 [1,4,11,13,10,7,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step422152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422153⟩, True.intro⟩, True.intro⟩, step422154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384273 : Forces 13 101 14 [1,4,11,0,10,7,13,3,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step422155 : Forces 13 101 15 [1,4,11,0,10,7,0,3,9,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step422156 : Forces 13 101 15 [1,4,11,14,10,7,0,3,9,13,6,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step422157 : Forces 13 101 15 [1,4,11,0,10,7,14,3,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step384274 : Forces 13 101 14 [1,4,11,0,10,7,0,3,9,13,6,2] [] Required := by
  refine splitGap ?_ step422155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422156⟩, True.intro⟩, True.intro⟩, step422157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313714 : Forces 13 101 13 [1,4,11,0,10,7,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384272⟩, True.intro⟩, True.intro⟩, step384273⟩, True.intro⟩, True.intro⟩, step384274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220495 : Forces 13 101 12 [1,4,11,0,10,7,0,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313714
  decide +kernel

theorem step384275 : Forces 13 101 14 [1,4,0,11,10,7,0,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step384276 : Forces 13 101 14 [1,4,13,11,10,7,0,3,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step422158 : Forces 13 101 15 [1,4,0,11,10,7,13,3,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422159 : Forces 13 101 15 [1,4,14,11,10,7,13,3,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step422160 : Forces 13 101 15 [1,4,0,11,10,7,13,3,9,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step384277 : Forces 13 101 14 [1,4,0,11,10,7,13,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step422158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384278 : Forces 13 101 14 [1,4,0,11,10,7,0,3,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step313715 : Forces 13 101 13 [1,4,0,11,10,7,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384277⟩, True.intro⟩, True.intro⟩, step384278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220496 : Forces 13 101 12 [1,4,0,11,10,7,0,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313715
  decide +kernel

theorem step384279 : Forces 13 101 14 [1,4,0,0,10,7,11,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step384280 : Forces 13 101 14 [1,4,13,0,10,7,11,3,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step384281 : Forces 13 101 14 [1,4,0,13,10,7,11,3,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step384282 : Forces 13 101 14 [1,4,0,0,10,7,11,3,9,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step313716 : Forces 13 101 13 [1,4,0,0,10,7,11,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384280⟩, step384281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220497 : Forces 13 101 12 [1,4,0,0,10,7,11,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313716
  decide +kernel

theorem step220498 : Forces 13 101 12 [1,4,0,0,10,7,0,3,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step142382 : Forces 13 101 11 [1,4,0,0,10,7,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step220494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220495⟩, step220496⟩, True.intro⟩, True.intro⟩, step220497⟩, True.intro⟩, True.intro⟩, step220498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220499 : Forces 13 101 12 [1,4,0,0,0,7,10,3,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step220500 : Forces 13 101 12 [1,4,11,0,0,7,10,3,9,0,6,2] [] Required := by
  refine priced 10000 [(10000,p 0x294a162108)] ?_
  decide +kernel

theorem step422161 : Forces 13 101 15 [1,4,0,11,0,7,10,3,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step422162 : Forces 13 101 15 [1,4,14,11,0,7,10,3,9,0,6,2] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step440213 : Forces 13 101 16 [1,4,0,11,14,7,10,3,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440214 : Forces 13 101 16 [1,4,15,11,14,7,10,3,9,0,6,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step440215 : Forces 13 101 16 [1,4,0,11,14,7,10,3,9,15,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step422163 : Forces 13 101 15 [1,4,0,11,14,7,10,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step440213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422164 : Forces 13 101 15 [1,4,0,11,0,7,10,3,9,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384283 : Forces 13 101 14 [1,4,0,11,0,7,10,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step422161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422162⟩, True.intro⟩, step422163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313717 : Forces 13 101 13 [1,4,0,11,0,7,10,3,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step384283
  decide +kernel

theorem step220501 : Forces 13 101 12 [1,4,0,11,0,7,10,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313717
  decide +kernel

theorem step422165 : Forces 13 101 15 [1,4,0,0,11,7,10,3,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step422166 : Forces 13 101 15 [1,4,14,0,11,7,10,3,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step440216 : Forces 13 101 16 [1,4,0,14,11,7,10,3,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440217 : Forces 13 101 16 [1,4,15,14,11,7,10,3,9,0,6,2] [] Required := by
  refine collision 2 4 5 9 29 ?_
  decide +kernel

theorem step440218 : Forces 13 101 16 [1,4,0,14,11,7,10,3,9,15,6,2] [] Required := by
  refine collision 3 6 8 12 32 ?_
  decide +kernel

theorem step422167 : Forces 13 101 15 [1,4,0,14,11,7,10,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step440216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422168 : Forces 13 101 15 [1,4,0,0,11,7,10,3,9,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384284 : Forces 13 101 14 [1,4,0,0,11,7,10,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step422165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422166⟩, step422167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313718 : Forces 13 101 13 [1,4,0,0,11,7,10,3,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step384284
  decide +kernel

theorem step220502 : Forces 13 101 12 [1,4,0,0,11,7,10,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313718
  decide +kernel

theorem step220503 : Forces 13 101 12 [1,4,0,0,0,7,10,3,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step142383 : Forces 13 101 11 [1,4,0,0,0,7,10,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step220499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220500⟩, step220501⟩, step220502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142384 : Forces 13 101 11 [1,4,0,0,0,7,0,3,9,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step81581 : Forces 13 101 10 [1,4,0,0,0,7,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step142379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142380⟩, step142381⟩, step142382⟩, True.intro⟩, step142383⟩, True.intro⟩, True.intro⟩, step142384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142385 : Forces 13 101 11 [1,4,0,0,0,7,0,3,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step142386 : Forces 13 101 11 [1,4,10,0,0,7,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step220504 : Forces 13 101 12 [1,4,0,10,0,7,0,3,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220505 : Forces 13 101 12 [1,4,11,10,0,7,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step313719 : Forces 13 101 13 [1,4,0,10,11,7,0,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step313720 : Forces 13 101 13 [1,4,12,10,11,7,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step313721 : Forces 13 101 13 [1,4,0,10,11,7,12,3,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step313722 : Forces 13 101 13 [1,4,0,10,11,7,0,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220506 : Forces 13 101 12 [1,4,0,10,11,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step313719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313721⟩, True.intro⟩, step313722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313723 : Forces 13 101 13 [1,4,0,10,0,7,11,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step313724 : Forces 13 101 13 [1,4,12,10,0,7,11,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step384285 : Forces 13 101 14 [1,4,0,10,12,7,11,3,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step384286 : Forces 13 101 14 [1,4,13,10,12,7,11,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step384287 : Forces 13 101 14 [1,4,0,10,12,7,11,3,13,9,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step313725 : Forces 13 101 13 [1,4,0,10,12,7,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step384285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313726 : Forces 13 101 13 [1,4,0,10,0,7,11,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220507 : Forces 13 101 12 [1,4,0,10,0,7,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step313723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313724⟩, True.intro⟩, step313725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220508 : Forces 13 101 12 [1,4,0,10,0,7,0,3,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step142387 : Forces 13 101 11 [1,4,0,10,0,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step220504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220505⟩, True.intro⟩, step220506⟩, True.intro⟩, step220507⟩, True.intro⟩, step220508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142388 : Forces 13 101 11 [1,4,0,0,10,7,0,3,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step142389 : Forces 13 101 11 [1,4,0,0,0,7,10,3,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step142390 : Forces 13 101 11 [1,4,0,0,0,7,0,3,10,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step81582 : Forces 13 101 10 [1,4,0,0,0,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step142385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142386⟩, step142387⟩, step142388⟩, True.intro⟩, step142389⟩, True.intro⟩, step142390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
