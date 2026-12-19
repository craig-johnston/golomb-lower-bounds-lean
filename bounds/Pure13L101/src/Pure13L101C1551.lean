import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step148718 : Forces 13 101 11 [1,6,0,4,0,0,9,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step148719 : Forces 13 101 11 [1,6,10,4,0,0,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step226569 : Forces 13 101 12 [1,6,0,4,10,0,9,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step226570 : Forces 13 101 12 [1,6,11,4,10,0,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step319505 : Forces 13 101 13 [1,6,0,4,10,11,9,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step319506 : Forces 13 101 13 [1,6,12,4,10,11,9,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step319507 : Forces 13 101 13 [1,6,0,4,10,11,9,8,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step319508 : Forces 13 101 13 [1,6,0,4,10,11,9,8,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226571 : Forces 13 101 12 [1,6,0,4,10,11,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step319505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319507⟩, step319508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319509 : Forces 13 101 13 [1,6,0,4,10,0,9,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step319510 : Forces 13 101 13 [1,6,12,4,10,0,9,8,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step388220 : Forces 13 101 14 [1,6,0,4,10,12,9,8,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388221 : Forces 13 101 14 [1,6,13,4,10,12,9,8,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step388222 : Forces 13 101 14 [1,6,0,4,10,12,9,8,11,13,3,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step319511 : Forces 13 101 13 [1,6,0,4,10,12,9,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step388220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319512 : Forces 13 101 13 [1,6,0,4,10,0,9,8,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226572 : Forces 13 101 12 [1,6,0,4,10,0,9,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step319509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319510⟩, True.intro⟩, True.intro⟩, step319511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226573 : Forces 13 101 12 [1,6,0,4,10,0,9,8,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step148720 : Forces 13 101 11 [1,6,0,4,10,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step226569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226570⟩, True.intro⟩, True.intro⟩, step226571⟩, True.intro⟩, True.intro⟩, step226572⟩, step226573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226574 : Forces 13 101 12 [1,6,0,4,0,10,9,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step226575 : Forces 13 101 12 [1,6,11,4,0,10,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step319513 : Forces 13 101 13 [1,6,0,4,11,10,9,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step319514 : Forces 13 101 13 [1,6,12,4,11,10,9,8,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step388223 : Forces 13 101 14 [1,6,0,4,11,10,9,8,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388224 : Forces 13 101 14 [1,6,13,4,11,10,9,8,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step388225 : Forces 13 101 14 [1,6,0,4,11,10,9,8,12,13,3,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step319515 : Forces 13 101 13 [1,6,0,4,11,10,9,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step388223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319516 : Forces 13 101 13 [1,6,0,4,11,10,9,8,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226576 : Forces 13 101 12 [1,6,0,4,11,10,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step319513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319515⟩, step319516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226577 : Forces 13 101 12 [1,6,0,4,0,10,9,8,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step319517 : Forces 13 101 13 [1,6,0,4,0,10,9,8,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step319518 : Forces 13 101 13 [1,6,12,4,0,10,9,8,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319519 : Forces 13 101 13 [1,6,0,4,12,10,9,8,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step388226 : Forces 13 101 14 [1,6,0,4,0,10,9,8,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388227 : Forces 13 101 14 [1,6,13,4,0,10,9,8,12,11,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step388228 : Forces 13 101 14 [1,6,0,4,13,10,9,8,12,11,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step319520 : Forces 13 101 13 [1,6,0,4,0,10,9,8,12,11,3,2] [] Required := by
  refine splitGap ?_ step388226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388227⟩, True.intro⟩, step388228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226578 : Forces 13 101 12 [1,6,0,4,0,10,9,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step319517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319518⟩, True.intro⟩, step319519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148721 : Forces 13 101 11 [1,6,0,4,0,10,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step226574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226575⟩, True.intro⟩, step226576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226577⟩, step226578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226579 : Forces 13 101 12 [1,6,0,4,0,0,9,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step226580 : Forces 13 101 12 [1,6,11,4,0,0,9,8,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step319521 : Forces 13 101 13 [1,6,0,4,11,0,9,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step319522 : Forces 13 101 13 [1,6,12,4,11,0,9,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step319523 : Forces 13 101 13 [1,6,0,4,11,12,9,8,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step319524 : Forces 13 101 13 [1,6,0,4,11,0,9,8,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226581 : Forces 13 101 12 [1,6,0,4,11,0,9,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step319521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319522⟩, True.intro⟩, True.intro⟩, step319523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319525 : Forces 13 101 13 [1,6,0,4,0,11,9,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319526 : Forces 13 101 13 [1,6,12,4,0,11,9,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step319527 : Forces 13 101 13 [1,6,0,4,12,11,9,8,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step319528 : Forces 13 101 13 [1,6,0,4,0,11,9,8,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226582 : Forces 13 101 12 [1,6,0,4,0,11,9,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step319525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319526⟩, True.intro⟩, step319527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319529 : Forces 13 101 13 [1,6,0,4,0,0,9,8,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step319530 : Forces 13 101 13 [1,6,12,4,0,0,9,8,10,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319531 : Forces 13 101 13 [1,6,0,4,12,0,9,8,10,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step319532 : Forces 13 101 13 [1,6,0,4,0,12,9,8,10,11,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step226583 : Forces 13 101 12 [1,6,0,4,0,0,9,8,10,11,3,2] [] Required := by
  refine splitGap ?_ step319529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319530⟩, True.intro⟩, step319531⟩, step319532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148722 : Forces 13 101 11 [1,6,0,4,0,0,9,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step226579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226580⟩, True.intro⟩, step226581⟩, step226582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226584 : Forces 13 101 12 [1,6,0,4,0,0,9,8,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step226585 : Forces 13 101 12 [1,6,11,4,0,0,9,8,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step226586 : Forces 13 101 12 [1,6,0,4,11,0,9,8,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step319533 : Forces 13 101 13 [1,6,0,4,0,11,9,8,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step319534 : Forces 13 101 13 [1,6,12,4,0,11,9,8,0,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x1525281a2948)] ?_
  decide +kernel

theorem step424879 : Forces 13 101 15 [1,6,0,4,12,11,9,8,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step424880 : Forces 13 101 15 [1,6,14,4,12,11,9,8,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step424881 : Forces 13 101 15 [1,6,0,4,12,11,9,8,14,10,3,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step388229 : Forces 13 101 14 [1,6,0,4,12,11,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step424879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319535 : Forces 13 101 13 [1,6,0,4,12,11,9,8,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388229
  decide +kernel

theorem step319536 : Forces 13 101 13 [1,6,0,4,0,11,9,8,12,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step226587 : Forces 13 101 12 [1,6,0,4,0,11,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step319533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319534⟩, True.intro⟩, step319535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319537 : Forces 13 101 13 [1,6,0,4,0,0,9,8,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step319538 : Forces 13 101 13 [1,6,12,4,0,0,9,8,11,10,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step424882 : Forces 13 101 15 [1,6,0,4,12,0,9,8,11,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424883 : Forces 13 101 15 [1,6,14,4,12,0,9,8,11,10,3,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step424884 : Forces 13 101 15 [1,6,0,4,12,14,9,8,11,10,3,2] [] Required := by
  refine collision 4 6 8 12 26 ?_
  decide +kernel

theorem step388230 : Forces 13 101 14 [1,6,0,4,12,0,9,8,11,10,3,2] [] Required := by
  refine splitGap ?_ step424882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424883⟩, True.intro⟩, True.intro⟩, step424884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319539 : Forces 13 101 13 [1,6,0,4,12,0,9,8,11,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388230
  decide +kernel

theorem step319540 : Forces 13 101 13 [1,6,0,4,0,12,9,8,11,10,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step226588 : Forces 13 101 12 [1,6,0,4,0,0,9,8,11,10,3,2] [] Required := by
  refine splitGap ?_ step319537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319538⟩, True.intro⟩, step319539⟩, step319540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148723 : Forces 13 101 11 [1,6,0,4,0,0,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step226584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226585⟩, True.intro⟩, step226586⟩, step226587⟩, True.intro⟩, True.intro⟩, step226588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86990 : Forces 13 101 10 [1,6,0,4,0,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step148718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148719⟩, True.intro⟩, step148720⟩, step148721⟩, True.intro⟩, True.intro⟩, step148722⟩, step148723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148724 : Forces 13 101 11 [1,6,0,4,0,0,0,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step148725 : Forces 13 101 11 [1,6,10,4,0,0,0,8,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step226589 : Forces 13 101 12 [1,6,0,4,10,0,0,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step226590 : Forces 13 101 12 [1,6,11,4,10,0,0,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step319541 : Forces 13 101 13 [1,6,0,4,10,11,0,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step319542 : Forces 13 101 13 [1,6,12,4,10,11,0,8,9,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step388231 : Forces 13 101 14 [1,6,0,4,10,11,12,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388232 : Forces 13 101 14 [1,6,13,4,10,11,12,8,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step388233 : Forces 13 101 14 [1,6,0,4,10,11,12,8,9,13,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step319543 : Forces 13 101 13 [1,6,0,4,10,11,12,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step388231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319544 : Forces 13 101 13 [1,6,0,4,10,11,0,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226591 : Forces 13 101 12 [1,6,0,4,10,11,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step319541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319543⟩, True.intro⟩, True.intro⟩, step319544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319545 : Forces 13 101 13 [1,6,0,4,10,0,11,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step319546 : Forces 13 101 13 [1,6,12,4,10,0,11,8,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step388234 : Forces 13 101 14 [1,6,0,4,10,12,11,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388235 : Forces 13 101 14 [1,6,13,4,10,12,11,8,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step388236 : Forces 13 101 14 [1,6,0,4,10,12,11,8,9,13,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step319547 : Forces 13 101 13 [1,6,0,4,10,12,11,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step388234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319548 : Forces 13 101 13 [1,6,0,4,10,0,11,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226592 : Forces 13 101 12 [1,6,0,4,10,0,11,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step319545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319546⟩, True.intro⟩, True.intro⟩, step319547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226593 : Forces 13 101 12 [1,6,0,4,10,0,0,8,9,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step148726 : Forces 13 101 11 [1,6,0,4,10,0,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step226589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226590⟩, True.intro⟩, True.intro⟩, step226591⟩, step226592⟩, True.intro⟩, True.intro⟩, step226593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226594 : Forces 13 101 12 [1,6,0,4,0,10,0,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226595 : Forces 13 101 12 [1,6,11,4,0,10,0,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step319549 : Forces 13 101 13 [1,6,0,4,11,10,0,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step388237 : Forces 13 101 14 [1,6,12,4,11,10,0,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step388238 : Forces 13 101 14 [1,6,12,4,11,10,13,8,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step388239 : Forces 13 101 14 [1,6,12,4,11,10,0,8,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step319550 : Forces 13 101 13 [1,6,12,4,11,10,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step388237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388238⟩, True.intro⟩, True.intro⟩, step388239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388240 : Forces 13 101 14 [1,6,0,4,11,10,12,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388241 : Forces 13 101 14 [1,6,13,4,11,10,12,8,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step388242 : Forces 13 101 14 [1,6,0,4,11,10,12,8,9,13,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step319551 : Forces 13 101 13 [1,6,0,4,11,10,12,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step388240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319552 : Forces 13 101 13 [1,6,0,4,11,10,0,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226596 : Forces 13 101 12 [1,6,0,4,11,10,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step319549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319551⟩, True.intro⟩, True.intro⟩, step319552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319553 : Forces 13 101 13 [1,6,0,4,0,10,11,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319554 : Forces 13 101 13 [1,6,12,4,0,10,11,8,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step388243 : Forces 13 101 14 [1,6,0,4,12,10,11,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388244 : Forces 13 101 14 [1,6,13,4,12,10,11,8,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step388245 : Forces 13 101 14 [1,6,0,4,12,10,11,8,9,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step319555 : Forces 13 101 13 [1,6,0,4,12,10,11,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step388243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319556 : Forces 13 101 13 [1,6,0,4,0,10,11,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226597 : Forces 13 101 12 [1,6,0,4,0,10,11,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step319553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319554⟩, True.intro⟩, step319555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319557 : Forces 13 101 13 [1,6,0,4,0,10,0,8,9,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step319558 : Forces 13 101 13 [1,6,12,4,0,10,0,8,9,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319559 : Forces 13 101 13 [1,6,0,4,12,10,0,8,9,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step319560 : Forces 13 101 13 [1,6,0,4,0,10,12,8,9,11,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step226598 : Forces 13 101 12 [1,6,0,4,0,10,0,8,9,11,3,2] [] Required := by
  refine splitGap ?_ step319557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319558⟩, True.intro⟩, step319559⟩, True.intro⟩, step319560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148727 : Forces 13 101 11 [1,6,0,4,0,10,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step226594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226595⟩, True.intro⟩, step226596⟩, True.intro⟩, step226597⟩, True.intro⟩, True.intro⟩, step226598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226599 : Forces 13 101 12 [1,6,0,4,0,0,10,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step226600 : Forces 13 101 12 [1,6,11,4,0,0,10,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step319561 : Forces 13 101 13 [1,6,0,4,11,0,10,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step319562 : Forces 13 101 13 [1,6,12,4,11,0,10,8,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step319563 : Forces 13 101 13 [1,6,0,4,11,12,10,8,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step319564 : Forces 13 101 13 [1,6,0,4,11,0,10,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226601 : Forces 13 101 12 [1,6,0,4,11,0,10,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step319561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319562⟩, True.intro⟩, True.intro⟩, step319563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319565 : Forces 13 101 13 [1,6,0,4,0,11,10,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319566 : Forces 13 101 13 [1,6,12,4,0,11,10,8,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step319567 : Forces 13 101 13 [1,6,0,4,12,11,10,8,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step319568 : Forces 13 101 13 [1,6,0,4,0,11,10,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226602 : Forces 13 101 12 [1,6,0,4,0,11,10,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step319565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319566⟩, True.intro⟩, step319567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226603 : Forces 13 101 12 [1,6,0,4,0,0,10,8,9,11,3,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step148728 : Forces 13 101 11 [1,6,0,4,0,0,10,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step226599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226600⟩, True.intro⟩, step226601⟩, step226602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148729 : Forces 13 101 11 [1,6,0,4,0,0,0,8,9,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step86991 : Forces 13 101 10 [1,6,0,4,0,0,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step148724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148725⟩, True.intro⟩, step148726⟩, step148727⟩, step148728⟩, True.intro⟩, True.intro⟩, step148729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148730 : Forces 13 101 11 [1,6,0,4,0,0,0,8,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step148731 : Forces 13 101 11 [1,6,10,4,0,0,0,8,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step148732 : Forces 13 101 11 [1,6,0,4,10,0,0,8,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step226604 : Forces 13 101 12 [1,6,0,4,0,10,0,8,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226605 : Forces 13 101 12 [1,6,11,4,0,10,0,8,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x1929282239cc3462902946),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step388246 : Forces 13 101 14 [1,6,0,4,11,10,0,8,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step388247 : Forces 13 101 14 [1,6,13,4,11,10,0,8,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x32525044839839ca),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step388248 : Forces 13 101 14 [1,6,0,4,11,10,13,8,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step388249 : Forces 13 101 14 [1,6,0,4,11,10,0,8,13,9,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step319569 : Forces 13 101 13 [1,6,0,4,11,10,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step388246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388248⟩, True.intro⟩, step388249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226606 : Forces 13 101 12 [1,6,0,4,11,10,0,8,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319569
  decide +kernel

theorem step388250 : Forces 13 101 14 [1,6,0,4,0,10,11,8,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step388251 : Forces 13 101 14 [1,6,13,4,0,10,11,8,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441720 : Forces 13 101 16 [1,6,0,4,13,10,11,8,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441721 : Forces 13 101 16 [1,6,15,4,13,10,11,8,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step441722 : Forces 13 101 16 [1,6,0,4,13,10,11,8,15,9,3,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step424885 : Forces 13 101 15 [1,6,0,4,13,10,11,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step441720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388252 : Forces 13 101 14 [1,6,0,4,13,10,11,8,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step424885
  decide +kernel

theorem step388253 : Forces 13 101 14 [1,6,0,4,0,10,11,8,13,9,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step319570 : Forces 13 101 13 [1,6,0,4,0,10,11,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step388250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388251⟩, True.intro⟩, step388252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226607 : Forces 13 101 12 [1,6,0,4,0,10,11,8,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319570
  decide +kernel

theorem step226608 : Forces 13 101 12 [1,6,0,4,0,10,0,8,11,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step148733 : Forces 13 101 11 [1,6,0,4,0,10,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step226604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226605⟩, True.intro⟩, step226606⟩, True.intro⟩, step226607⟩, True.intro⟩, step226608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226609 : Forces 13 101 12 [1,6,0,4,0,0,10,8,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step226610 : Forces 13 101 12 [1,6,11,4,0,0,10,8,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step388254 : Forces 13 101 14 [1,6,0,4,11,0,10,8,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step388255 : Forces 13 101 14 [1,6,13,4,11,0,10,8,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x1525281e318a),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step448438 : Forces 13 101 17 [1,6,0,4,11,13,10,8,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448439 : Forces 13 101 17 [1,6,16,4,11,13,10,8,0,9,3,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step448440 : Forces 13 101 17 [1,6,0,4,11,13,10,8,16,9,3,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step441723 : Forces 13 101 16 [1,6,0,4,11,13,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step448438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424886 : Forces 13 101 15 [1,6,0,4,11,13,10,8,0,9,3,2] [] Required := by
  refine advance 3 5 ?_ step441723
  decide +kernel

theorem step388256 : Forces 13 101 14 [1,6,0,4,11,13,10,8,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step424886
  decide +kernel

theorem step448441 : Forces 13 101 17 [1,6,0,4,11,0,10,8,13,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step448442 : Forces 13 101 17 [1,6,16,4,11,0,10,8,13,9,3,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step448443 : Forces 13 101 17 [1,6,0,4,11,16,10,8,13,9,3,2] [] Required := by
  refine collision 4 6 8 12 27 ?_
  decide +kernel

theorem step441724 : Forces 13 101 16 [1,6,0,4,11,0,10,8,13,9,3,2] [] Required := by
  refine splitGap ?_ step448441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448442⟩, True.intro⟩, True.intro⟩, step448443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424887 : Forces 13 101 15 [1,6,0,4,11,0,10,8,13,9,3,2] [] Required := by
  refine advance 3 5 ?_ step441724
  decide +kernel

theorem step388257 : Forces 13 101 14 [1,6,0,4,11,0,10,8,13,9,3,2] [] Required := by
  refine advance 9 12 ?_ step424887
  decide +kernel

theorem step319571 : Forces 13 101 13 [1,6,0,4,11,0,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step388254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388255⟩, True.intro⟩, True.intro⟩, step388256⟩, True.intro⟩, True.intro⟩, step388257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226611 : Forces 13 101 12 [1,6,0,4,11,0,10,8,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319571
  decide +kernel

theorem step388258 : Forces 13 101 14 [1,6,0,4,0,11,10,8,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step441725 : Forces 13 101 16 [1,6,13,4,0,11,10,8,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step441726 : Forces 13 101 16 [1,6,13,4,15,11,10,8,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step441727 : Forces 13 101 16 [1,6,13,4,0,11,10,8,15,9,3,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step424888 : Forces 13 101 15 [1,6,13,4,0,11,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step441725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388259 : Forces 13 101 14 [1,6,13,4,0,11,10,8,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step424888
  decide +kernel

theorem step441728 : Forces 13 101 16 [1,6,0,4,13,11,10,8,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441729 : Forces 13 101 16 [1,6,15,4,13,11,10,8,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step441730 : Forces 13 101 16 [1,6,0,4,13,11,10,8,15,9,3,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step424889 : Forces 13 101 15 [1,6,0,4,13,11,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step441728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388260 : Forces 13 101 14 [1,6,0,4,13,11,10,8,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step424889
  decide +kernel

theorem step388261 : Forces 13 101 14 [1,6,0,4,0,11,10,8,13,9,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step319572 : Forces 13 101 13 [1,6,0,4,0,11,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step388258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388259⟩, True.intro⟩, step388260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226612 : Forces 13 101 12 [1,6,0,4,0,11,10,8,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319572
  decide +kernel

theorem step226613 : Forces 13 101 12 [1,6,0,4,0,0,10,8,11,9,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x89a31482c418820c2),(2857,p 0x1a294a)] ?_
  decide +kernel

theorem step148734 : Forces 13 101 11 [1,6,0,4,0,0,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step226609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226610⟩, True.intro⟩, step226611⟩, step226612⟩, True.intro⟩, True.intro⟩, step226613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148735 : Forces 13 101 11 [1,6,0,4,0,0,0,8,10,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step86992 : Forces 13 101 10 [1,6,0,4,0,0,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step148730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148731⟩, True.intro⟩, step148732⟩, step148733⟩, step148734⟩, True.intro⟩, step148735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
