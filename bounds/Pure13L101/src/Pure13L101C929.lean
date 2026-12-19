import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step70966 : Forces 13 101 10 [1,3,0,0,0,0,0,5,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step70967 : Forces 13 101 10 [1,3,9,0,0,0,0,5,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step128886 : Forces 13 101 11 [1,3,0,9,0,0,0,5,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step128887 : Forces 13 101 11 [1,3,10,9,0,0,0,5,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134cf18a40a51852882942),(1,p 0x79a294a),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step203485 : Forces 13 101 12 [1,3,0,9,10,0,0,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step203486 : Forces 13 101 12 [1,3,11,9,10,0,0,5,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step372497 : Forces 13 101 14 [1,3,0,9,10,11,0,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step415767 : Forces 13 101 15 [1,3,13,9,10,11,0,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415768 : Forces 13 101 15 [1,3,13,9,10,11,14,5,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step415769 : Forces 13 101 15 [1,3,13,9,10,11,0,5,7,14,6,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step372498 : Forces 13 101 14 [1,3,13,9,10,11,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415768⟩, True.intro⟩, True.intro⟩, step415769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415770 : Forces 13 101 15 [1,3,0,9,10,11,13,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415771 : Forces 13 101 15 [1,3,14,9,10,11,13,5,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step415772 : Forces 13 101 15 [1,3,0,9,10,11,13,5,7,14,6,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step372499 : Forces 13 101 14 [1,3,0,9,10,11,13,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372500 : Forces 13 101 14 [1,3,0,9,10,11,0,5,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step294230 : Forces 13 101 13 [1,3,0,9,10,11,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372499⟩, True.intro⟩, True.intro⟩, step372500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203487 : Forces 13 101 12 [1,3,0,9,10,11,0,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294230
  decide +kernel

theorem step372501 : Forces 13 101 14 [1,3,0,9,10,0,11,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372502 : Forces 13 101 14 [1,3,13,9,10,0,11,5,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step372503 : Forces 13 101 14 [1,3,0,9,10,13,11,5,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step372504 : Forces 13 101 14 [1,3,0,9,10,0,11,5,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step294231 : Forces 13 101 13 [1,3,0,9,10,0,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372502⟩, True.intro⟩, True.intro⟩, step372503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203488 : Forces 13 101 12 [1,3,0,9,10,0,11,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294231
  decide +kernel

theorem step203489 : Forces 13 101 12 [1,3,0,9,10,0,0,5,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step128888 : Forces 13 101 11 [1,3,0,9,10,0,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step203485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203486⟩, True.intro⟩, True.intro⟩, step203487⟩, step203488⟩, True.intro⟩, True.intro⟩, step203489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203490 : Forces 13 101 12 [1,3,0,9,0,10,0,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step372505 : Forces 13 101 14 [1,3,11,9,0,10,0,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step372506 : Forces 13 101 14 [1,3,11,9,13,10,0,5,7,0,6,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step372507 : Forces 13 101 14 [1,3,11,9,0,10,13,5,7,0,6,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step372508 : Forces 13 101 14 [1,3,11,9,0,10,0,5,7,13,6,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step294232 : Forces 13 101 13 [1,3,11,9,0,10,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372506⟩, True.intro⟩, step372507⟩, True.intro⟩, True.intro⟩, step372508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203491 : Forces 13 101 12 [1,3,11,9,0,10,0,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294232
  decide +kernel

theorem step372509 : Forces 13 101 14 [1,3,0,9,11,10,0,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step415773 : Forces 13 101 15 [1,3,13,9,11,10,0,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415774 : Forces 13 101 15 [1,3,13,9,11,10,14,5,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step415775 : Forces 13 101 15 [1,3,13,9,11,10,0,5,7,14,6,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step372510 : Forces 13 101 14 [1,3,13,9,11,10,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415774⟩, True.intro⟩, True.intro⟩, step415775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415776 : Forces 13 101 15 [1,3,0,9,11,10,13,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415777 : Forces 13 101 15 [1,3,14,9,11,10,13,5,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step415778 : Forces 13 101 15 [1,3,0,9,11,10,13,5,7,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step372511 : Forces 13 101 14 [1,3,0,9,11,10,13,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372512 : Forces 13 101 14 [1,3,0,9,11,10,0,5,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step294233 : Forces 13 101 13 [1,3,0,9,11,10,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372511⟩, True.intro⟩, True.intro⟩, step372512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203492 : Forces 13 101 12 [1,3,0,9,11,10,0,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294233
  decide +kernel

theorem step372513 : Forces 13 101 14 [1,3,0,9,0,10,11,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372514 : Forces 13 101 14 [1,3,13,9,0,10,11,5,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step372515 : Forces 13 101 14 [1,3,0,9,13,10,11,5,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step372516 : Forces 13 101 14 [1,3,0,9,0,10,11,5,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step294234 : Forces 13 101 13 [1,3,0,9,0,10,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372514⟩, True.intro⟩, step372515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203493 : Forces 13 101 12 [1,3,0,9,0,10,11,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294234
  decide +kernel

theorem step203494 : Forces 13 101 12 [1,3,0,9,0,10,0,5,7,11,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step128889 : Forces 13 101 11 [1,3,0,9,0,10,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step203490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203491⟩, True.intro⟩, step203492⟩, True.intro⟩, step203493⟩, True.intro⟩, True.intro⟩, step203494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203495 : Forces 13 101 12 [1,3,0,9,0,0,10,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step203496 : Forces 13 101 12 [1,3,11,9,0,0,10,5,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step372517 : Forces 13 101 14 [1,3,0,9,11,0,10,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372518 : Forces 13 101 14 [1,3,13,9,11,0,10,5,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step415779 : Forces 13 101 15 [1,3,0,9,11,13,10,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415780 : Forces 13 101 15 [1,3,14,9,11,13,10,5,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step415781 : Forces 13 101 15 [1,3,0,9,11,13,10,5,7,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step372519 : Forces 13 101 14 [1,3,0,9,11,13,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372520 : Forces 13 101 14 [1,3,0,9,11,0,10,5,7,13,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step294235 : Forces 13 101 13 [1,3,0,9,11,0,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372518⟩, True.intro⟩, True.intro⟩, step372519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203497 : Forces 13 101 12 [1,3,0,9,11,0,10,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294235
  decide +kernel

theorem step372521 : Forces 13 101 14 [1,3,0,9,0,11,10,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372522 : Forces 13 101 14 [1,3,13,9,0,11,10,5,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step372523 : Forces 13 101 14 [1,3,0,9,13,11,10,5,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step372524 : Forces 13 101 14 [1,3,0,9,0,11,10,5,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step294236 : Forces 13 101 13 [1,3,0,9,0,11,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372522⟩, True.intro⟩, step372523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203498 : Forces 13 101 12 [1,3,0,9,0,11,10,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294236
  decide +kernel

theorem step203499 : Forces 13 101 12 [1,3,0,9,0,0,10,5,7,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step128890 : Forces 13 101 11 [1,3,0,9,0,0,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step203495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203496⟩, True.intro⟩, step203497⟩, step203498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128891 : Forces 13 101 11 [1,3,0,9,0,0,0,5,7,10,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step70968 : Forces 13 101 10 [1,3,0,9,0,0,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step128886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128887⟩, True.intro⟩, step128888⟩, step128889⟩, step128890⟩, True.intro⟩, True.intro⟩, step128891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128892 : Forces 13 101 11 [1,3,0,0,9,0,0,5,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step128893 : Forces 13 101 11 [1,3,10,0,9,0,0,5,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step203500 : Forces 13 101 12 [1,3,0,10,9,0,0,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step203501 : Forces 13 101 12 [1,3,11,10,9,0,0,5,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134473143188),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step372525 : Forces 13 101 14 [1,3,0,10,9,11,0,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step415782 : Forces 13 101 15 [1,3,13,10,9,11,0,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415783 : Forces 13 101 15 [1,3,13,10,9,11,14,5,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step415784 : Forces 13 101 15 [1,3,13,10,9,11,0,5,7,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step372526 : Forces 13 101 14 [1,3,13,10,9,11,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415783⟩, True.intro⟩, True.intro⟩, step415784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415785 : Forces 13 101 15 [1,3,0,10,9,11,13,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415786 : Forces 13 101 15 [1,3,14,10,9,11,13,5,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step415787 : Forces 13 101 15 [1,3,0,10,9,11,13,5,7,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step372527 : Forces 13 101 14 [1,3,0,10,9,11,13,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372528 : Forces 13 101 14 [1,3,0,10,9,11,0,5,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step294237 : Forces 13 101 13 [1,3,0,10,9,11,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372527⟩, True.intro⟩, True.intro⟩, step372528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203502 : Forces 13 101 12 [1,3,0,10,9,11,0,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294237
  decide +kernel

theorem step372529 : Forces 13 101 14 [1,3,0,10,9,0,11,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372530 : Forces 13 101 14 [1,3,13,10,9,0,11,5,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step415788 : Forces 13 101 15 [1,3,0,10,9,13,11,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415789 : Forces 13 101 15 [1,3,14,10,9,13,11,5,7,0,6,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step415790 : Forces 13 101 15 [1,3,0,10,9,13,11,5,7,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step372531 : Forces 13 101 14 [1,3,0,10,9,13,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372532 : Forces 13 101 14 [1,3,0,10,9,0,11,5,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step294238 : Forces 13 101 13 [1,3,0,10,9,0,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372530⟩, True.intro⟩, True.intro⟩, step372531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203503 : Forces 13 101 12 [1,3,0,10,9,0,11,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294238
  decide +kernel

theorem step203504 : Forces 13 101 12 [1,3,0,10,9,0,0,5,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step128894 : Forces 13 101 11 [1,3,0,10,9,0,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step203500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203501⟩, True.intro⟩, True.intro⟩, step203502⟩, step203503⟩, True.intro⟩, True.intro⟩, step203504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203505 : Forces 13 101 12 [1,3,0,0,9,10,0,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step372533 : Forces 13 101 14 [1,3,11,0,9,10,0,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step446096 : Forces 13 101 17 [1,3,11,13,9,10,0,5,7,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446097 : Forces 13 101 17 [1,3,11,13,9,10,16,5,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step446098 : Forces 13 101 17 [1,3,11,13,9,10,0,5,7,16,6,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step437017 : Forces 13 101 16 [1,3,11,13,9,10,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step446096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446097⟩, True.intro⟩, True.intro⟩, step446098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415791 : Forces 13 101 15 [1,3,11,13,9,10,0,5,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step437017
  decide +kernel

theorem step372534 : Forces 13 101 14 [1,3,11,13,9,10,0,5,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step415791
  decide +kernel

theorem step446099 : Forces 13 101 17 [1,3,11,0,9,10,13,5,7,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446100 : Forces 13 101 17 [1,3,11,16,9,10,13,5,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step446101 : Forces 13 101 17 [1,3,11,0,9,10,13,5,7,16,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step437018 : Forces 13 101 16 [1,3,11,0,9,10,13,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step446099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415792 : Forces 13 101 15 [1,3,11,0,9,10,13,5,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step437018
  decide +kernel

theorem step372535 : Forces 13 101 14 [1,3,11,0,9,10,13,5,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step415792
  decide +kernel

theorem step372536 : Forces 13 101 14 [1,3,11,0,9,10,0,5,7,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step294239 : Forces 13 101 13 [1,3,11,0,9,10,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372534⟩, True.intro⟩, True.intro⟩, step372535⟩, True.intro⟩, True.intro⟩, step372536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203506 : Forces 13 101 12 [1,3,11,0,9,10,0,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294239
  decide +kernel

theorem step372537 : Forces 13 101 14 [1,3,0,11,9,10,0,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step415793 : Forces 13 101 15 [1,3,13,11,9,10,0,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415794 : Forces 13 101 15 [1,3,13,11,9,10,14,5,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step415795 : Forces 13 101 15 [1,3,13,11,9,10,0,5,7,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step372538 : Forces 13 101 14 [1,3,13,11,9,10,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415794⟩, True.intro⟩, True.intro⟩, step415795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415796 : Forces 13 101 15 [1,3,0,11,9,10,13,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415797 : Forces 13 101 15 [1,3,14,11,9,10,13,5,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step415798 : Forces 13 101 15 [1,3,0,11,9,10,13,5,7,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step372539 : Forces 13 101 14 [1,3,0,11,9,10,13,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372540 : Forces 13 101 14 [1,3,0,11,9,10,0,5,7,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step294240 : Forces 13 101 13 [1,3,0,11,9,10,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372539⟩, True.intro⟩, True.intro⟩, step372540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203507 : Forces 13 101 12 [1,3,0,11,9,10,0,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294240
  decide +kernel

theorem step372541 : Forces 13 101 14 [1,3,0,0,9,10,11,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step372542 : Forces 13 101 14 [1,3,13,0,9,10,11,5,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step415799 : Forces 13 101 15 [1,3,0,13,9,10,11,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415800 : Forces 13 101 15 [1,3,14,13,9,10,11,5,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step415801 : Forces 13 101 15 [1,3,0,13,9,10,11,5,7,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step372543 : Forces 13 101 14 [1,3,0,13,9,10,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372544 : Forces 13 101 14 [1,3,0,0,9,10,11,5,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step294241 : Forces 13 101 13 [1,3,0,0,9,10,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372542⟩, step372543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203508 : Forces 13 101 12 [1,3,0,0,9,10,11,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294241
  decide +kernel

theorem step203509 : Forces 13 101 12 [1,3,0,0,9,10,0,5,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step128895 : Forces 13 101 11 [1,3,0,0,9,10,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step203505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203506⟩, step203507⟩, True.intro⟩, True.intro⟩, step203508⟩, True.intro⟩, True.intro⟩, step203509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203510 : Forces 13 101 12 [1,3,0,0,9,0,10,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step203511 : Forces 13 101 12 [1,3,11,0,9,0,10,5,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step372545 : Forces 13 101 14 [1,3,0,11,9,0,10,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step415802 : Forces 13 101 15 [1,3,13,11,9,0,10,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step415803 : Forces 13 101 15 [1,3,13,11,9,14,10,5,7,0,6,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step415804 : Forces 13 101 15 [1,3,13,11,9,0,10,5,7,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step372546 : Forces 13 101 14 [1,3,13,11,9,0,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372547 : Forces 13 101 14 [1,3,0,11,9,13,10,5,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step372548 : Forces 13 101 14 [1,3,0,11,9,0,10,5,7,13,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step294242 : Forces 13 101 13 [1,3,0,11,9,0,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372546⟩, True.intro⟩, True.intro⟩, step372547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203512 : Forces 13 101 12 [1,3,0,11,9,0,10,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294242
  decide +kernel

theorem step372549 : Forces 13 101 14 [1,3,0,0,9,11,10,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step415805 : Forces 13 101 15 [1,3,13,0,9,11,10,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step415806 : Forces 13 101 15 [1,3,13,14,9,11,10,5,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step415807 : Forces 13 101 15 [1,3,13,0,9,11,10,5,7,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step372550 : Forces 13 101 14 [1,3,13,0,9,11,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372551 : Forces 13 101 14 [1,3,0,13,9,11,10,5,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step372552 : Forces 13 101 14 [1,3,0,0,9,11,10,5,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step294243 : Forces 13 101 13 [1,3,0,0,9,11,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372550⟩, step372551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203513 : Forces 13 101 12 [1,3,0,0,9,11,10,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294243
  decide +kernel

theorem step203514 : Forces 13 101 12 [1,3,0,0,9,0,10,5,7,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step128896 : Forces 13 101 11 [1,3,0,0,9,0,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step203510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203511⟩, step203512⟩, True.intro⟩, step203513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128897 : Forces 13 101 11 [1,3,0,0,9,0,0,5,7,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x2688e628d24418820c2)] ?_
  decide +kernel

theorem step70969 : Forces 13 101 10 [1,3,0,0,9,0,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step128892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128893⟩, step128894⟩, True.intro⟩, step128895⟩, step128896⟩, True.intro⟩, True.intro⟩, step128897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128898 : Forces 13 101 11 [1,3,0,0,0,9,0,5,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step128899 : Forces 13 101 11 [1,3,10,0,0,9,0,5,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step203515 : Forces 13 101 12 [1,3,0,10,0,9,0,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step372553 : Forces 13 101 14 [1,3,11,10,0,9,0,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step446102 : Forces 13 101 17 [1,3,11,10,13,9,0,5,7,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446103 : Forces 13 101 17 [1,3,11,10,13,9,16,5,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step446104 : Forces 13 101 17 [1,3,11,10,13,9,0,5,7,16,6,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step437019 : Forces 13 101 16 [1,3,11,10,13,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step446102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446103⟩, True.intro⟩, True.intro⟩, step446104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415808 : Forces 13 101 15 [1,3,11,10,13,9,0,5,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step437019
  decide +kernel

theorem step372554 : Forces 13 101 14 [1,3,11,10,13,9,0,5,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step415808
  decide +kernel

theorem step372555 : Forces 13 101 14 [1,3,11,10,0,9,13,5,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step372556 : Forces 13 101 14 [1,3,11,10,0,9,0,5,7,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step294244 : Forces 13 101 13 [1,3,11,10,0,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372554⟩, True.intro⟩, step372555⟩, True.intro⟩, True.intro⟩, step372556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203516 : Forces 13 101 12 [1,3,11,10,0,9,0,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294244
  decide +kernel

theorem step372557 : Forces 13 101 14 [1,3,0,10,11,9,0,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step415809 : Forces 13 101 15 [1,3,13,10,11,9,0,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415810 : Forces 13 101 15 [1,3,13,10,11,9,14,5,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step415811 : Forces 13 101 15 [1,3,13,10,11,9,0,5,7,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step372558 : Forces 13 101 14 [1,3,13,10,11,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415810⟩, True.intro⟩, True.intro⟩, step415811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415812 : Forces 13 101 15 [1,3,0,10,11,9,13,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415813 : Forces 13 101 15 [1,3,14,10,11,9,13,5,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step415814 : Forces 13 101 15 [1,3,0,10,11,9,13,5,7,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step372559 : Forces 13 101 14 [1,3,0,10,11,9,13,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372560 : Forces 13 101 14 [1,3,0,10,11,9,0,5,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step294245 : Forces 13 101 13 [1,3,0,10,11,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372559⟩, True.intro⟩, True.intro⟩, step372560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203517 : Forces 13 101 12 [1,3,0,10,11,9,0,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294245
  decide +kernel

theorem step372561 : Forces 13 101 14 [1,3,0,10,0,9,11,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372562 : Forces 13 101 14 [1,3,13,10,0,9,11,5,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step372563 : Forces 13 101 14 [1,3,0,10,13,9,11,5,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step372564 : Forces 13 101 14 [1,3,0,10,0,9,11,5,7,13,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step294246 : Forces 13 101 13 [1,3,0,10,0,9,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372562⟩, True.intro⟩, step372563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203518 : Forces 13 101 12 [1,3,0,10,0,9,11,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294246
  decide +kernel

theorem step203519 : Forces 13 101 12 [1,3,0,10,0,9,0,5,7,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step128900 : Forces 13 101 11 [1,3,0,10,0,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step203515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203516⟩, True.intro⟩, step203517⟩, True.intro⟩, step203518⟩, True.intro⟩, True.intro⟩, step203519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203520 : Forces 13 101 12 [1,3,0,0,10,9,0,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step372565 : Forces 13 101 14 [1,3,11,0,10,9,0,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step446105 : Forces 13 101 17 [1,3,11,13,10,9,0,5,7,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446106 : Forces 13 101 17 [1,3,11,13,10,9,16,5,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step446107 : Forces 13 101 17 [1,3,11,13,10,9,0,5,7,16,6,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step437020 : Forces 13 101 16 [1,3,11,13,10,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step446105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446106⟩, True.intro⟩, True.intro⟩, step446107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415815 : Forces 13 101 15 [1,3,11,13,10,9,0,5,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step437020
  decide +kernel

theorem step372566 : Forces 13 101 14 [1,3,11,13,10,9,0,5,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step415815
  decide +kernel

theorem step446108 : Forces 13 101 17 [1,3,11,0,10,9,13,5,7,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446109 : Forces 13 101 17 [1,3,11,16,10,9,13,5,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step446110 : Forces 13 101 17 [1,3,11,0,10,9,13,5,7,16,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step437021 : Forces 13 101 16 [1,3,11,0,10,9,13,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step446108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415816 : Forces 13 101 15 [1,3,11,0,10,9,13,5,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step437021
  decide +kernel

theorem step372567 : Forces 13 101 14 [1,3,11,0,10,9,13,5,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step415816
  decide +kernel

theorem step372568 : Forces 13 101 14 [1,3,11,0,10,9,0,5,7,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step294247 : Forces 13 101 13 [1,3,11,0,10,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372566⟩, True.intro⟩, True.intro⟩, step372567⟩, True.intro⟩, True.intro⟩, step372568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203521 : Forces 13 101 12 [1,3,11,0,10,9,0,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294247
  decide +kernel

theorem step372569 : Forces 13 101 14 [1,3,0,11,10,9,0,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step415817 : Forces 13 101 15 [1,3,13,11,10,9,0,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415818 : Forces 13 101 15 [1,3,13,11,10,9,14,5,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step415819 : Forces 13 101 15 [1,3,13,11,10,9,0,5,7,14,6,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step372570 : Forces 13 101 14 [1,3,13,11,10,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415818⟩, True.intro⟩, True.intro⟩, step415819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415820 : Forces 13 101 15 [1,3,0,11,10,9,13,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415821 : Forces 13 101 15 [1,3,14,11,10,9,13,5,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step415822 : Forces 13 101 15 [1,3,0,11,10,9,13,5,7,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step372571 : Forces 13 101 14 [1,3,0,11,10,9,13,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372572 : Forces 13 101 14 [1,3,0,11,10,9,0,5,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step294248 : Forces 13 101 13 [1,3,0,11,10,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372571⟩, True.intro⟩, True.intro⟩, step372572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203522 : Forces 13 101 12 [1,3,0,11,10,9,0,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294248
  decide +kernel

theorem step372573 : Forces 13 101 14 [1,3,0,0,10,9,11,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step372574 : Forces 13 101 14 [1,3,13,0,10,9,11,5,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step372575 : Forces 13 101 14 [1,3,0,13,10,9,11,5,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step372576 : Forces 13 101 14 [1,3,0,0,10,9,11,5,7,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step294249 : Forces 13 101 13 [1,3,0,0,10,9,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372574⟩, step372575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203523 : Forces 13 101 12 [1,3,0,0,10,9,11,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294249
  decide +kernel

theorem step203524 : Forces 13 101 12 [1,3,0,0,10,9,0,5,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step128901 : Forces 13 101 11 [1,3,0,0,10,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step203520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203521⟩, step203522⟩, True.intro⟩, True.intro⟩, step203523⟩, True.intro⟩, True.intro⟩, step203524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203525 : Forces 13 101 12 [1,3,0,0,0,9,10,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step203526 : Forces 13 101 12 [1,3,11,0,0,9,10,5,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step372577 : Forces 13 101 14 [1,3,0,11,0,9,10,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372578 : Forces 13 101 14 [1,3,13,11,0,9,10,5,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step372579 : Forces 13 101 14 [1,3,0,11,13,9,10,5,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step372580 : Forces 13 101 14 [1,3,0,11,0,9,10,5,7,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step294250 : Forces 13 101 13 [1,3,0,11,0,9,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372578⟩, True.intro⟩, step372579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203527 : Forces 13 101 12 [1,3,0,11,0,9,10,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294250
  decide +kernel

theorem step372581 : Forces 13 101 14 [1,3,0,0,11,9,10,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step415823 : Forces 13 101 15 [1,3,13,0,11,9,10,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step415824 : Forces 13 101 15 [1,3,13,14,11,9,10,5,7,0,6,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step415825 : Forces 13 101 15 [1,3,13,0,11,9,10,5,7,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step372582 : Forces 13 101 14 [1,3,13,0,11,9,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step415823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372583 : Forces 13 101 14 [1,3,0,13,11,9,10,5,7,0,6,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step372584 : Forces 13 101 14 [1,3,0,0,11,9,10,5,7,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step294251 : Forces 13 101 13 [1,3,0,0,11,9,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372582⟩, step372583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203528 : Forces 13 101 12 [1,3,0,0,11,9,10,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294251
  decide +kernel

theorem step203529 : Forces 13 101 12 [1,3,0,0,0,9,10,5,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step128902 : Forces 13 101 11 [1,3,0,0,0,9,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step203525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203526⟩, step203527⟩, step203528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128903 : Forces 13 101 11 [1,3,0,0,0,9,0,5,7,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step70970 : Forces 13 101 10 [1,3,0,0,0,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step128898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128899⟩, step128900⟩, step128901⟩, True.intro⟩, step128902⟩, True.intro⟩, True.intro⟩, step128903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128904 : Forces 13 101 11 [1,3,0,0,0,0,9,5,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step128905 : Forces 13 101 11 [1,3,10,0,0,0,9,5,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step203530 : Forces 13 101 12 [1,3,0,10,0,0,9,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step203531 : Forces 13 101 12 [1,3,11,10,0,0,9,5,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step203532 : Forces 13 101 12 [1,3,0,10,11,0,9,5,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step372585 : Forces 13 101 14 [1,3,0,10,0,11,9,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step437022 : Forces 13 101 16 [1,3,13,10,0,11,9,5,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step437023 : Forces 13 101 16 [1,3,13,10,15,11,9,5,7,0,6,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step437024 : Forces 13 101 16 [1,3,13,10,0,11,9,5,7,15,6,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step415826 : Forces 13 101 15 [1,3,13,10,0,11,9,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step437022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372586 : Forces 13 101 14 [1,3,13,10,0,11,9,5,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step415826
  decide +kernel

theorem step437025 : Forces 13 101 16 [1,3,0,10,13,11,9,5,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437026 : Forces 13 101 16 [1,3,15,10,13,11,9,5,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step437027 : Forces 13 101 16 [1,3,0,10,13,11,9,5,7,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step415827 : Forces 13 101 15 [1,3,0,10,13,11,9,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step437025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372587 : Forces 13 101 14 [1,3,0,10,13,11,9,5,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step415827
  decide +kernel

theorem step372588 : Forces 13 101 14 [1,3,0,10,0,11,9,5,7,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step294252 : Forces 13 101 13 [1,3,0,10,0,11,9,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372586⟩, True.intro⟩, step372587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203533 : Forces 13 101 12 [1,3,0,10,0,11,9,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294252
  decide +kernel

theorem step203534 : Forces 13 101 12 [1,3,0,10,0,0,9,5,7,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step128906 : Forces 13 101 11 [1,3,0,10,0,0,9,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step203530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203531⟩, True.intro⟩, step203532⟩, step203533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203535 : Forces 13 101 12 [1,3,0,0,10,0,9,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step203536 : Forces 13 101 12 [1,3,11,0,10,0,9,5,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step203537 : Forces 13 101 12 [1,3,0,11,10,0,9,5,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step203538 : Forces 13 101 12 [1,3,0,0,10,11,9,5,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step203539 : Forces 13 101 12 [1,3,0,0,10,0,9,5,7,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step128907 : Forces 13 101 11 [1,3,0,0,10,0,9,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step203535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203536⟩, step203537⟩, True.intro⟩, step203538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203540 : Forces 13 101 12 [1,3,0,0,0,10,9,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step203541 : Forces 13 101 12 [1,3,11,0,0,10,9,5,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step372589 : Forces 13 101 14 [1,3,0,11,0,10,9,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372590 : Forces 13 101 14 [1,3,13,11,0,10,9,5,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step372591 : Forces 13 101 14 [1,3,0,11,13,10,9,5,7,0,6,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step372592 : Forces 13 101 14 [1,3,0,11,0,10,9,5,7,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step294253 : Forces 13 101 13 [1,3,0,11,0,10,9,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step372589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372590⟩, True.intro⟩, step372591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203542 : Forces 13 101 12 [1,3,0,11,0,10,9,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step294253
  decide +kernel

theorem step203543 : Forces 13 101 12 [1,3,0,0,11,10,9,5,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step203544 : Forces 13 101 12 [1,3,0,0,0,10,9,5,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step128908 : Forces 13 101 11 [1,3,0,0,0,10,9,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step203540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203541⟩, step203542⟩, step203543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128909 : Forces 13 101 11 [1,3,0,0,0,0,9,5,7,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step70971 : Forces 13 101 10 [1,3,0,0,0,0,9,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step128904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128905⟩, step128906⟩, step128907⟩, step128908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70972 : Forces 13 101 10 [1,3,0,0,0,0,0,5,7,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step33060 : Forces 13 101 9 [1,3,0,0,0,0,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step70966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70967⟩, step70968⟩, step70969⟩, step70970⟩, step70971⟩, True.intro⟩, True.intro⟩, step70972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14633 : Forces 13 101 8 [1,3,0,0,0,0,0,5,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33060
  decide +kernel

end Pure13L101
