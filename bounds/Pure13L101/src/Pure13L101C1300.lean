import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step140528 : Forces 13 101 11 [1,5,0,4,0,0,3,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step140529 : Forces 13 101 11 [1,5,10,4,0,0,3,8,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x65525281293913452902946)] ?_
  decide +kernel

theorem step311330 : Forces 13 101 13 [1,5,0,4,10,0,3,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step311331 : Forces 13 101 13 [1,5,12,4,10,0,3,8,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step311332 : Forces 13 101 13 [1,5,0,4,10,12,3,8,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step382692 : Forces 13 101 14 [1,5,0,4,10,0,3,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step382693 : Forces 13 101 14 [1,5,13,4,10,0,3,8,12,0,7,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step382694 : Forces 13 101 14 [1,5,0,4,10,13,3,8,12,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step382695 : Forces 13 101 14 [1,5,0,4,10,0,3,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step311333 : Forces 13 101 13 [1,5,0,4,10,0,3,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step382692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382693⟩, True.intro⟩, True.intro⟩, step382694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382696 : Forces 13 101 14 [1,5,0,4,10,0,3,8,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382697 : Forces 13 101 14 [1,5,13,4,10,0,3,8,0,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step439839 : Forces 13 101 16 [1,5,0,4,10,13,3,8,0,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step439840 : Forces 13 101 16 [1,5,15,4,10,13,3,8,0,12,7,2] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step439841 : Forces 13 101 16 [1,5,0,4,10,13,3,8,15,12,7,2] [] Required := by
  refine collision 4 8 8 11 34 ?_
  decide +kernel

theorem step421371 : Forces 13 101 15 [1,5,0,4,10,13,3,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step439839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382698 : Forces 13 101 14 [1,5,0,4,10,13,3,8,0,12,7,2] [] Required := by
  refine advance 3 5 ?_ step421371
  decide +kernel

theorem step382699 : Forces 13 101 14 [1,5,0,4,10,0,3,8,13,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step311334 : Forces 13 101 13 [1,5,0,4,10,0,3,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step382696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382697⟩, True.intro⟩, True.intro⟩, step382698⟩, True.intro⟩, True.intro⟩, step382699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218189 : Forces 13 101 12 [1,5,0,4,10,0,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step311330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311331⟩, True.intro⟩, True.intro⟩, step311332⟩, True.intro⟩, True.intro⟩, step311333⟩, step311334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140530 : Forces 13 101 11 [1,5,0,4,10,0,3,8,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step218189
  decide +kernel

theorem step311335 : Forces 13 101 13 [1,5,0,4,0,10,3,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step311336 : Forces 13 101 13 [1,5,12,4,0,10,3,8,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step311337 : Forces 13 101 13 [1,5,0,4,12,10,3,8,0,0,7,2] [] Required := by
  refine priced 16 [(1,p 0xcb2625031271493094944a4844718838c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step421372 : Forces 13 101 15 [1,5,0,4,0,10,3,8,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step421373 : Forces 13 101 15 [1,5,14,4,0,10,3,8,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step439842 : Forces 13 101 16 [1,5,0,4,14,10,3,8,12,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439843 : Forces 13 101 16 [1,5,15,4,14,10,3,8,12,0,7,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step439844 : Forces 13 101 16 [1,5,0,4,14,10,3,8,12,15,7,2] [] Required := by
  refine collision 4 6 9 12 24 ?_
  decide +kernel

theorem step421374 : Forces 13 101 15 [1,5,0,4,14,10,3,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step439842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421375 : Forces 13 101 15 [1,5,0,4,0,10,3,8,12,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step382700 : Forces 13 101 14 [1,5,0,4,0,10,3,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step421372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421373⟩, True.intro⟩, step421374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311338 : Forces 13 101 13 [1,5,0,4,0,10,3,8,12,0,7,2] [] Required := by
  refine advance 5 7 ?_ step382700
  decide +kernel

theorem step311339 : Forces 13 101 13 [1,5,0,4,0,10,3,8,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step218190 : Forces 13 101 12 [1,5,0,4,0,10,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step311335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311336⟩, True.intro⟩, step311337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311338⟩, step311339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140531 : Forces 13 101 11 [1,5,0,4,0,10,3,8,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step218190
  decide +kernel

theorem step311340 : Forces 13 101 13 [1,5,0,4,0,0,3,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step311341 : Forces 13 101 13 [1,5,12,4,0,0,3,8,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step382701 : Forces 13 101 14 [1,5,0,4,12,0,3,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step382702 : Forces 13 101 14 [1,5,13,4,12,0,3,8,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step382703 : Forces 13 101 14 [1,5,0,4,12,13,3,8,10,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step382704 : Forces 13 101 14 [1,5,0,4,12,0,3,8,10,13,7,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step311342 : Forces 13 101 13 [1,5,0,4,12,0,3,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step382701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382702⟩, True.intro⟩, True.intro⟩, step382703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382705 : Forces 13 101 14 [1,5,0,4,0,12,3,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step382706 : Forces 13 101 14 [1,5,13,4,0,12,3,8,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step382707 : Forces 13 101 14 [1,5,0,4,13,12,3,8,10,0,7,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e2c518828c2),(833,p 0xc98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step382708 : Forces 13 101 14 [1,5,0,4,0,12,3,8,10,13,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step311343 : Forces 13 101 13 [1,5,0,4,0,12,3,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step382705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382706⟩, True.intro⟩, step382707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311344 : Forces 13 101 13 [1,5,0,4,0,0,3,8,10,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step218191 : Forces 13 101 12 [1,5,0,4,0,0,3,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step311340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311341⟩, True.intro⟩, step311342⟩, step311343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140532 : Forces 13 101 11 [1,5,0,4,0,0,3,8,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step218191
  decide +kernel

theorem step311345 : Forces 13 101 13 [1,5,0,4,0,0,3,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step311346 : Forces 13 101 13 [1,5,12,4,0,0,3,8,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382709 : Forces 13 101 14 [1,5,0,4,12,0,3,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382710 : Forces 13 101 14 [1,5,13,4,12,0,3,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382711 : Forces 13 101 14 [1,5,0,4,12,13,3,8,0,10,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step382712 : Forces 13 101 14 [1,5,0,4,12,0,3,8,13,10,7,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step311347 : Forces 13 101 13 [1,5,0,4,12,0,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step382709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382710⟩, True.intro⟩, True.intro⟩, step382711⟩, True.intro⟩, True.intro⟩, step382712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382713 : Forces 13 101 14 [1,5,0,4,0,12,3,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382714 : Forces 13 101 14 [1,5,13,4,0,12,3,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382715 : Forces 13 101 14 [1,5,0,4,13,12,3,8,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step382716 : Forces 13 101 14 [1,5,0,4,0,12,3,8,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step311348 : Forces 13 101 13 [1,5,0,4,0,12,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step382713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382714⟩, True.intro⟩, step382715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311349 : Forces 13 101 13 [1,5,0,4,0,0,3,8,12,10,7,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step218192 : Forces 13 101 12 [1,5,0,4,0,0,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step311345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311346⟩, True.intro⟩, step311347⟩, step311348⟩, True.intro⟩, True.intro⟩, step311349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140533 : Forces 13 101 11 [1,5,0,4,0,0,3,8,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step218192
  decide +kernel

theorem step79961 : Forces 13 101 10 [1,5,0,4,0,0,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step140528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140529⟩, True.intro⟩, step140530⟩, step140531⟩, True.intro⟩, True.intro⟩, step140532⟩, step140533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38097 : Forces 13 101 9 [1,5,0,4,0,0,3,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79961
  decide +kernel

theorem step140534 : Forces 13 101 11 [1,5,0,4,0,0,3,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step140535 : Forces 13 101 11 [1,5,10,4,0,0,3,0,8,0,7,2] [] Required := by
  refine priced 10002 [(556,p 0x193149264a0e44f1ca40a51852882942),(555,p 0x3252924c941c89a2948),(1111,p 0x3252924c941c79a2948)] ?_
  decide +kernel

theorem step218193 : Forces 13 101 12 [1,5,0,4,10,0,3,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218194 : Forces 13 101 12 [1,5,11,4,10,0,3,0,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step218195 : Forces 13 101 12 [1,5,0,4,10,11,3,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step218196 : Forces 13 101 12 [1,5,0,4,10,0,3,11,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step311350 : Forces 13 101 13 [1,5,0,4,10,0,3,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311351 : Forces 13 101 13 [1,5,12,4,10,0,3,0,8,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step311352 : Forces 13 101 13 [1,5,0,4,10,12,3,0,8,11,7,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step311353 : Forces 13 101 13 [1,5,0,4,10,0,3,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step218197 : Forces 13 101 12 [1,5,0,4,10,0,3,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step311350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311351⟩, True.intro⟩, True.intro⟩, step311352⟩, True.intro⟩, step311353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140536 : Forces 13 101 11 [1,5,0,4,10,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step218193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218194⟩, True.intro⟩, True.intro⟩, step218195⟩, True.intro⟩, step218196⟩, True.intro⟩, step218197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218198 : Forces 13 101 12 [1,5,0,4,0,10,3,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step218199 : Forces 13 101 12 [1,5,11,4,0,10,3,0,8,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x3262924c941c4a0c3c72902946),(1,p 0x193149264a0e21061e3148),(1,p 0x192949264a0e21061e2948)] ?_
  decide +kernel

theorem step311354 : Forces 13 101 13 [1,5,0,4,11,10,3,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step311355 : Forces 13 101 13 [1,5,12,4,11,10,3,0,8,0,7,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step311356 : Forces 13 101 13 [1,5,0,4,11,10,3,12,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step311357 : Forces 13 101 13 [1,5,0,4,11,10,3,0,8,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step218200 : Forces 13 101 12 [1,5,0,4,11,10,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step311354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311356⟩, True.intro⟩, step311357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311358 : Forces 13 101 13 [1,5,0,4,0,10,3,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step311359 : Forces 13 101 13 [1,5,12,4,0,10,3,11,8,0,7,2] [] Required := by
  refine collision 0 4 6 9 22 ?_
  decide +kernel

theorem step311360 : Forces 13 101 13 [1,5,0,4,12,10,3,11,8,0,7,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step311361 : Forces 13 101 13 [1,5,0,4,0,10,3,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step218201 : Forces 13 101 12 [1,5,0,4,0,10,3,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step311358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311359⟩, True.intro⟩, step311360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311362 : Forces 13 101 13 [1,5,0,4,0,10,3,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step311363 : Forces 13 101 13 [1,5,12,4,0,10,3,0,8,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step311364 : Forces 13 101 13 [1,5,0,4,12,10,3,0,8,11,7,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step311365 : Forces 13 101 13 [1,5,0,4,0,10,3,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step218202 : Forces 13 101 12 [1,5,0,4,0,10,3,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step311362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311363⟩, True.intro⟩, step311364⟩, True.intro⟩, True.intro⟩, step311365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140537 : Forces 13 101 11 [1,5,0,4,0,10,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step218198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218199⟩, True.intro⟩, step218200⟩, True.intro⟩, True.intro⟩, step218201⟩, True.intro⟩, step218202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218203 : Forces 13 101 12 [1,5,0,4,0,0,3,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step218204 : Forces 13 101 12 [1,5,11,4,0,0,3,10,8,0,7,2] [] Required := by
  refine collision 0 4 6 9 21 ?_
  decide +kernel

theorem step311366 : Forces 13 101 13 [1,5,0,4,11,0,3,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step311367 : Forces 13 101 13 [1,5,12,4,11,0,3,10,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step311368 : Forces 13 101 13 [1,5,0,4,11,12,3,10,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step311369 : Forces 13 101 13 [1,5,0,4,11,0,3,10,8,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step218205 : Forces 13 101 12 [1,5,0,4,11,0,3,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step311366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311367⟩, True.intro⟩, True.intro⟩, step311368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311370 : Forces 13 101 13 [1,5,0,4,0,11,3,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step311371 : Forces 13 101 13 [1,5,12,4,0,11,3,10,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step311372 : Forces 13 101 13 [1,5,0,4,12,11,3,10,8,0,7,2] [] Required := by
  refine priced 61 [(1,p 0x326292314818a38c518528a44718838c2),(2,p 0x326292314818a38c518528a3c718838c2),(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step311373 : Forces 13 101 13 [1,5,0,4,0,11,3,10,8,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step218206 : Forces 13 101 12 [1,5,0,4,0,11,3,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step311370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311371⟩, True.intro⟩, step311372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218207 : Forces 13 101 12 [1,5,0,4,0,0,3,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step140538 : Forces 13 101 11 [1,5,0,4,0,0,3,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step218203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218204⟩, True.intro⟩, step218205⟩, step218206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218208 : Forces 13 101 12 [1,5,0,4,0,0,3,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step218209 : Forces 13 101 12 [1,5,11,4,0,0,3,0,8,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step311374 : Forces 13 101 13 [1,5,0,4,11,0,3,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311375 : Forces 13 101 13 [1,5,12,4,11,0,3,0,8,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step311376 : Forces 13 101 13 [1,5,0,4,11,12,3,0,8,10,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step311377 : Forces 13 101 13 [1,5,0,4,11,0,3,12,8,10,7,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step218210 : Forces 13 101 12 [1,5,0,4,11,0,3,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step311374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311375⟩, True.intro⟩, True.intro⟩, step311376⟩, True.intro⟩, step311377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311378 : Forces 13 101 13 [1,5,0,4,0,11,3,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step311379 : Forces 13 101 13 [1,5,12,4,0,11,3,0,8,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step311380 : Forces 13 101 13 [1,5,0,4,12,11,3,0,8,10,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step311381 : Forces 13 101 13 [1,5,0,4,0,11,3,12,8,10,7,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step218211 : Forces 13 101 12 [1,5,0,4,0,11,3,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step311378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311379⟩, True.intro⟩, step311380⟩, True.intro⟩, True.intro⟩, step311381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218212 : Forces 13 101 12 [1,5,0,4,0,0,3,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step140539 : Forces 13 101 11 [1,5,0,4,0,0,3,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step218208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218209⟩, True.intro⟩, step218210⟩, step218211⟩, True.intro⟩, step218212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79962 : Forces 13 101 10 [1,5,0,4,0,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step140534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140535⟩, True.intro⟩, step140536⟩, step140537⟩, True.intro⟩, step140538⟩, True.intro⟩, step140539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38098 : Forces 13 101 9 [1,5,0,4,0,0,3,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79962
  decide +kernel

theorem step140540 : Forces 13 101 11 [1,5,0,4,0,0,3,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step140541 : Forces 13 101 11 [1,5,10,4,0,0,3,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step218213 : Forces 13 101 12 [1,5,0,4,10,0,3,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218214 : Forces 13 101 12 [1,5,11,4,10,0,3,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step218215 : Forces 13 101 12 [1,5,0,4,10,11,3,0,0,8,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step218216 : Forces 13 101 12 [1,5,0,4,10,0,3,11,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step311382 : Forces 13 101 13 [1,5,0,4,10,0,3,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311383 : Forces 13 101 13 [1,5,12,4,10,0,3,0,11,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step311384 : Forces 13 101 13 [1,5,0,4,10,12,3,0,11,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step311385 : Forces 13 101 13 [1,5,0,4,10,0,3,12,11,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step218217 : Forces 13 101 12 [1,5,0,4,10,0,3,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step311382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311383⟩, True.intro⟩, True.intro⟩, step311384⟩, True.intro⟩, step311385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140542 : Forces 13 101 11 [1,5,0,4,10,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step218213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218214⟩, True.intro⟩, True.intro⟩, step218215⟩, True.intro⟩, step218216⟩, step218217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218218 : Forces 13 101 12 [1,5,0,4,0,10,3,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step218219 : Forces 13 101 12 [1,5,11,4,0,10,3,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step218220 : Forces 13 101 12 [1,5,0,4,11,10,3,0,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step311386 : Forces 13 101 13 [1,5,0,4,0,10,3,11,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step311387 : Forces 13 101 13 [1,5,12,4,0,10,3,11,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step450726 : Forces 13 101 19 [1,5,0,4,12,10,3,11,0,8,7,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450727 : Forces 13 101 19 [1,5,18,4,12,10,3,11,0,8,7,2] [] Required := by
  refine collision 0 3 5 8 24 ?_
  decide +kernel

theorem step450728 : Forces 13 101 19 [1,5,0,4,12,10,3,11,18,8,7,2] [] Required := by
  refine collision 3 6 8 10 26 ?_
  decide +kernel

theorem step450041 : Forces 13 101 18 [1,5,0,4,12,10,3,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step450726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447406 : Forces 13 101 17 [1,5,0,4,12,10,3,11,0,8,7,2] [] Required := by
  refine advance 9 12 ?_ step450041
  decide +kernel

theorem step439845 : Forces 13 101 16 [1,5,0,4,12,10,3,11,0,8,7,2] [] Required := by
  refine advance 3 5 ?_ step447406
  decide +kernel

theorem step421376 : Forces 13 101 15 [1,5,0,4,12,10,3,11,0,8,7,2] [] Required := by
  refine advance 9 11 ?_ step439845
  decide +kernel

theorem step382717 : Forces 13 101 14 [1,5,0,4,12,10,3,11,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step421376
  decide +kernel

theorem step311388 : Forces 13 101 13 [1,5,0,4,12,10,3,11,0,8,7,2] [] Required := by
  refine advance 5 7 ?_ step382717
  decide +kernel

theorem step311389 : Forces 13 101 13 [1,5,0,4,0,10,3,11,12,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step218221 : Forces 13 101 12 [1,5,0,4,0,10,3,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step311386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311387⟩, True.intro⟩, step311388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311390 : Forces 13 101 13 [1,5,0,4,0,10,3,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step311391 : Forces 13 101 13 [1,5,12,4,0,10,3,0,11,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step311392 : Forces 13 101 13 [1,5,0,4,12,10,3,0,11,8,7,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step311393 : Forces 13 101 13 [1,5,0,4,0,10,3,12,11,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step218222 : Forces 13 101 12 [1,5,0,4,0,10,3,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step311390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311391⟩, True.intro⟩, step311392⟩, True.intro⟩, True.intro⟩, step311393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140543 : Forces 13 101 11 [1,5,0,4,0,10,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step218218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218219⟩, True.intro⟩, step218220⟩, True.intro⟩, True.intro⟩, step218221⟩, step218222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218223 : Forces 13 101 12 [1,5,0,4,0,0,3,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step218224 : Forces 13 101 12 [1,5,11,4,0,0,3,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step218225 : Forces 13 101 12 [1,5,0,4,11,0,3,10,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step311394 : Forces 13 101 13 [1,5,0,4,0,11,3,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step311395 : Forces 13 101 13 [1,5,12,4,0,11,3,10,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step450729 : Forces 13 101 19 [1,5,0,4,12,11,3,10,0,8,7,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450730 : Forces 13 101 19 [1,5,18,4,12,11,3,10,0,8,7,2] [] Required := by
  refine collision 0 3 5 8 24 ?_
  decide +kernel

theorem step450731 : Forces 13 101 19 [1,5,0,4,12,11,3,10,18,8,7,2] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step450042 : Forces 13 101 18 [1,5,0,4,12,11,3,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step450729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447407 : Forces 13 101 17 [1,5,0,4,12,11,3,10,0,8,7,2] [] Required := by
  refine advance 9 12 ?_ step450042
  decide +kernel

theorem step439846 : Forces 13 101 16 [1,5,0,4,12,11,3,10,0,8,7,2] [] Required := by
  refine advance 3 5 ?_ step447407
  decide +kernel

theorem step421377 : Forces 13 101 15 [1,5,0,4,12,11,3,10,0,8,7,2] [] Required := by
  refine advance 9 11 ?_ step439846
  decide +kernel

theorem step382718 : Forces 13 101 14 [1,5,0,4,12,11,3,10,0,8,7,2] [] Required := by
  refine advance 5 7 ?_ step421377
  decide +kernel

theorem step311396 : Forces 13 101 13 [1,5,0,4,12,11,3,10,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step382718
  decide +kernel

theorem step311397 : Forces 13 101 13 [1,5,0,4,0,11,3,10,12,8,7,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step218226 : Forces 13 101 12 [1,5,0,4,0,11,3,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step311394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311395⟩, True.intro⟩, step311396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218227 : Forces 13 101 12 [1,5,0,4,0,0,3,10,11,8,7,2] [] Required := by
  refine priced 5000 [(326,p 0x9a239482c518828c2),(109,p 0x9a239482c418820c2),(217,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step140544 : Forces 13 101 11 [1,5,0,4,0,0,3,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step218223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218224⟩, True.intro⟩, step218225⟩, step218226⟩, True.intro⟩, True.intro⟩, step218227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218228 : Forces 13 101 12 [1,5,0,4,0,0,3,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step218229 : Forces 13 101 12 [1,5,11,4,0,0,3,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step218230 : Forces 13 101 12 [1,5,0,4,11,0,3,0,10,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step311398 : Forces 13 101 13 [1,5,0,4,0,11,3,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step311399 : Forces 13 101 13 [1,5,12,4,0,11,3,0,10,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step311400 : Forces 13 101 13 [1,5,0,4,12,11,3,0,10,8,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step311401 : Forces 13 101 13 [1,5,0,4,0,11,3,12,10,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step218231 : Forces 13 101 12 [1,5,0,4,0,11,3,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step311398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311399⟩, True.intro⟩, step311400⟩, True.intro⟩, True.intro⟩, step311401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218232 : Forces 13 101 12 [1,5,0,4,0,0,3,11,10,8,7,2] [] Required := by
  refine priced 5000 [(326,p 0x9a239482c518828c2),(109,p 0x9a239482c418820c2),(217,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step140545 : Forces 13 101 11 [1,5,0,4,0,0,3,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step218228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218229⟩, True.intro⟩, step218230⟩, step218231⟩, True.intro⟩, step218232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79963 : Forces 13 101 10 [1,5,0,4,0,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step140540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140541⟩, True.intro⟩, step140542⟩, step140543⟩, True.intro⟩, step140544⟩, step140545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38099 : Forces 13 101 9 [1,5,0,4,0,0,3,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step79963
  decide +kernel

theorem step3064 : Forces 13 101 6 [1,0,5,4,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 10000 [(263,p 0x1965964c41c9a241481ca3162882),(848,p 0x196594c941c89e314814a3122082),(29,p 0x196554c941c89e314814a3122082),(117,p 0x196554c941c89a294814a3122082),(176,p 0x196554c941c896294814a3122082),(29,p 0x196554c841c896294814a3122082),(117,p 0xcb29a2420e44b14a4122082)] ?_
  decide +kernel

theorem step3065 : Forces 13 101 6 [1,0,0,4,5,0,3,0,0,0,0,2] [] Required := by
  refine priced 10002 [(105,p 0x1965964b41c99062883106962882),(316,p 0x196595ca41c89062883106962882),(316,p 0x196595ca41c89062883105962882),(316,p 0x1965954941c89062873105962882),(52,p 0x1965544841c78e628731048a1082),(737,p 0x65525290a1082)] ?_
  decide +kernel

theorem step7867 : Forces 13 101 7 [1,0,0,4,0,5,3,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c4472905962882),(1,p 0x196594c941c420c3c62904922082),(1,p 0xcb29a6420e34529038e1882)] ?_
  decide +kernel

theorem step7868 : Forces 13 101 7 [1,6,0,4,0,5,3,0,0,0,0,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x64a5284210)] ?_
  decide +kernel

theorem step7869 : Forces 13 101 7 [1,0,6,4,0,5,3,0,0,0,0,2] [] Required := by
  refine priced 9996 [(225,p 0xcb2cb2620e310626414820a31e3882),(41,p 0xcb2ca64a0e21061e394818a3122082),(902,p 0x659653250710830f18a4122082),(41,p 0x659553250710830f18a4122082),(225,p 0x6594d1210710830d14a40e1882),(123,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step7870 : Forces 13 101 7 [1,0,0,4,6,5,3,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65965925071283084145962882),(1,p 0x32cb299283884184922082),(1,p 0x196534c841c38e1882)] ?_
  decide +kernel

theorem step7871 : Forces 13 101 7 [1,0,0,4,0,5,3,6,0,0,0,2] [] Required := by
  refine priced 9999 [(200,p 0xcb2c98940c49c624c4c92908a24082),(400,p 0xcb2c98940a49c524c4482906922082),(533,p 0x6594c94a04a4e3452904922082),(800,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7872 : Forces 13 101 7 [1,0,0,4,0,5,3,0,6,0,0,2] [] Required := by
  refine priced 9998 [(164,p 0xcb2629254941c4a0c44729079a3082),(984,p 0xcb2629254941c4a0c3c72904922082),(163,p 0xcb262924c941c4a0c3c72904922082),(164,p 0xcb262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step7873 : Forces 13 101 7 [1,0,0,4,0,5,3,0,0,6,0,2] [] Required := by
  refine priced 5001 [(139,p 0xc98b51954a41c4a0c4472905922082),(139,p 0xc98b51954941c420c3c72904922082),(208,p 0xc98b5194c941c420c3c72904922082),(278,p 0xc98b5174c941c420c3c72904922082),(139,p 0x3262d44d1210710830529448a1082),(69,p 0x62d621080a1082)] ?_
  decide +kernel

theorem step7874 : Forces 13 101 7 [1,0,0,4,0,5,3,0,0,0,6,2] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step3066 : Forces 13 101 6 [1,0,0,4,0,5,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7868⟩, step7869⟩, True.intro⟩, step7870⟩, True.intro⟩, True.intro⟩, step7871⟩, step7872⟩, step7873⟩, step7874⟩, True.intro⟩
  decide +kernel

theorem step7875 : Forces 13 101 7 [1,0,0,4,0,0,3,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931281293934472905962882),(1,p 0x1965925281293913c62904922082),(1,p 0xcb2992940f34529038e1882)] ?_
  decide +kernel

theorem step79964 : Forces 13 101 10 [1,6,0,4,0,0,3,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step79965 : Forces 13 101 10 [1,6,9,4,0,0,3,5,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1965925281293913c52902946),(1,p 0x1965525281293913c52902946)] ?_
  decide +kernel

theorem step79966 : Forces 13 101 10 [1,6,0,4,9,0,3,5,0,0,0,2] [] Required := by
  refine priced 10001 [(652,p 0x65964c4a05a4e4c831441882c518828c2),(435,p 0x65954a4a04a4e44831439882c518828c2),(109,p 0x64a52820c6),(543,p 0x2e5294)] ?_
  decide +kernel

theorem step79967 : Forces 13 101 10 [1,6,0,4,0,9,3,5,0,0,0,2] [] Required := by
  refine priced 10005 [(60,p 0x65964c4a0624e312626494844818840c2),(297,p 0x65964c4a0624e312626494844718838c2),(60,p 0x65964c4a0624e292626414844718838c2),(535,p 0x32caa525025271a294824418820c2),(1191,p 0x325294)] ?_
  decide +kernel

theorem step79968 : Forces 13 101 10 [1,6,0,4,0,0,3,5,9,0,0,2] [] Required := by
  refine priced 9999 [(556,p 0x659314918a40c51caa2414834518828c2),(277,p 0x659314916a40a51c9a239482c518828c2),(278,p 0x64a528896294824418820c2)] ?_
  decide +kernel

theorem step79969 : Forces 13 101 10 [1,6,0,4,0,0,3,5,0,9,0,2] [] Required := by
  refine priced 80 [(1,p 0x64c5a8c98940c49caa241483c518828c2),(5,p 0x64c5a8c96940a49c9a241482c518828c2),(4,p 0x64c5a8a92940949c89a294824418820c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step140546 : Forces 13 101 11 [1,6,0,4,0,0,3,5,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step140547 : Forces 13 101 11 [1,6,10,4,0,0,3,5,0,0,9,2] [] Required := by
  refine priced 4 [(1,p 0x65525281293913452902946)] ?_
  decide +kernel

theorem step140548 : Forces 13 101 11 [1,6,0,4,10,0,3,5,0,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a05a4e4c831441883c518828c2),(834,p 0xa52818c6)] ?_
  decide +kernel

theorem step140549 : Forces 13 101 11 [1,6,0,4,0,10,3,5,0,0,9,2] [] Required := by
  refine priced 10006 [(455,p 0x1964c4a0624e292622414834518828c2),(909,p 0xcaa4a5025271e314824418820c2),(454,p 0x5294)] ?_
  decide +kernel

theorem step140550 : Forces 13 101 11 [1,6,0,4,0,0,3,5,10,0,9,2] [] Required := by
  refine priced 10001 [(385,p 0x19314918a40c51caa641483c518828c2),(384,p 0x19314918a40c51c9a239482c518828c2),(385,p 0xa528896294824418820c2)] ?_
  decide +kernel

theorem step311402 : Forces 13 101 13 [1,6,0,4,0,0,3,5,0,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step311403 : Forces 13 101 13 [1,6,12,4,0,0,3,5,0,10,9,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step311404 : Forces 13 101 13 [1,6,0,4,12,0,3,5,0,10,9,2] [] Required := by
  refine priced 20 [(1,p 0x64c4a05a4e4c8314418834518828c2),(1,p 0x64a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step382719 : Forces 13 101 14 [1,6,0,4,0,12,3,5,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382720 : Forces 13 101 14 [1,6,13,4,0,12,3,5,0,10,9,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step382721 : Forces 13 101 14 [1,6,0,4,13,12,3,5,0,10,9,2] [] Required := by
  refine priced 10000 [(278,p 0xc98940b49c4a4c2c518828c2),(833,p 0x64a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step382722 : Forces 13 101 14 [1,6,0,4,0,12,3,5,13,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step311405 : Forces 13 101 13 [1,6,0,4,0,12,3,5,0,10,9,2] [] Required := by
  refine splitGap ?_ step382719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382720⟩, True.intro⟩, step382721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311406 : Forces 13 101 13 [1,6,0,4,0,0,3,5,12,10,9,2] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step218233 : Forces 13 101 12 [1,6,0,4,0,0,3,5,0,10,9,2] [] Required := by
  refine splitGap ?_ step311402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311403⟩, True.intro⟩, step311404⟩, step311405⟩, True.intro⟩, True.intro⟩, step311406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140551 : Forces 13 101 11 [1,6,0,4,0,0,3,5,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step218233
  decide +kernel

theorem step79970 : Forces 13 101 10 [1,6,0,4,0,0,3,5,0,0,9,2] [] Required := by
  refine splitGap ?_ step140546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140547⟩, True.intro⟩, step140548⟩, step140549⟩, True.intro⟩, True.intro⟩, step140550⟩, step140551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38100 : Forces 13 101 9 [1,6,0,4,0,0,3,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step79964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79965⟩, True.intro⟩, step79966⟩, step79967⟩, True.intro⟩, True.intro⟩, step79968⟩, step79969⟩, step79970⟩, True.intro⟩
  decide +kernel

theorem step17078 : Forces 13 101 8 [1,6,0,4,0,0,3,5,0,0,0,2] [] Required := by
  refine advance 6 8 ?_ step38100
  decide +kernel

theorem step7876 : Forces 13 101 7 [1,6,0,4,0,0,3,5,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17078
  decide +kernel

theorem step7877 : Forces 13 101 7 [1,0,6,4,0,0,3,5,0,0,0,2] [] Required := by
  refine priced 10003 [(179,p 0xcb2c98940c49caa241481ca3162882),(446,p 0xcb2c94940a49c89e314814a3122082),(536,p 0xcb2a92940949c89e314814a3122082),(446,p 0xcb2a92940949c89a294814a3122082),(179,p 0x325294)] ?_
  decide +kernel

theorem step7878 : Forces 13 101 7 [1,0,0,4,6,0,3,5,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0xcb2c96940a49c89062883105962882)] ?_
  decide +kernel

theorem step7879 : Forces 13 101 7 [1,0,0,4,0,6,3,5,0,0,0,2] [] Required := by
  refine priced 9999 [(200,p 0xcb2c98940c49c624c4c92908a24082),(400,p 0xcb2c98940a49c524c4482906922082),(533,p 0x6594c94a04a4e3452904922082),(800,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7880 : Forces 13 101 7 [1,0,0,4,0,0,3,5,6,0,0,2] [] Required := by
  refine priced 9999 [(223,p 0xcb26292314818a3994c929089e3882),(525,p 0xcb26292314818a3934472905962882),(39,p 0x32b94a4932c52904922082),(66,p 0x32b94a48f2c52904922082),(39,p 0xc94a50f2c52904922082),(840,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step7881 : Forces 13 101 7 [1,0,0,4,0,0,3,5,0,6,0,2] [] Required := by
  refine priced 9998 [(222,p 0xc98b51931281893954482907962882),(111,p 0xc98b51931281893934482907962882),(278,p 0xc98b51931281893934482906962882),(111,p 0xc98b51931281693934482906962882),(222,p 0x19316a1294912c52904922082),(278,p 0x19316a1294912c529048e1882),(889,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step7882 : Forces 13 101 7 [1,0,0,4,0,0,3,5,0,0,6,2] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step3067 : Forces 13 101 6 [1,0,0,4,0,0,3,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step7875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7876⟩, step7877⟩, True.intro⟩, step7878⟩, step7879⟩, True.intro⟩, True.intro⟩, step7880⟩, step7881⟩, step7882⟩, True.intro⟩
  decide +kernel

end Pure13L101
