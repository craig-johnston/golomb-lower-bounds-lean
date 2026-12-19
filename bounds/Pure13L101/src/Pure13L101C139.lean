import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23929 : Forces 13 101 9 [1,2,0,6,0,0,0,5,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step23930 : Forces 13 101 9 [1,2,8,6,0,0,0,5,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step53538 : Forces 13 101 10 [1,2,0,6,8,0,0,5,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step53539 : Forces 13 101 10 [1,2,9,6,8,0,0,5,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53540 : Forces 13 101 10 [1,2,0,6,8,9,0,5,0,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step53541 : Forces 13 101 10 [1,2,0,6,8,0,9,5,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step53542 : Forces 13 101 10 [1,2,0,6,8,0,0,5,9,0,7,4] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step104488 : Forces 13 101 11 [1,2,0,6,8,0,0,5,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step104489 : Forces 13 101 11 [1,2,10,6,8,0,0,5,0,9,7,4] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step104490 : Forces 13 101 11 [1,2,0,6,8,10,0,5,0,9,7,4] [] Required := by
  refine priced 33 [(2,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step257817 : Forces 13 101 13 [1,2,0,6,8,0,10,5,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257818 : Forces 13 101 13 [1,2,12,6,8,0,10,5,0,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step257819 : Forces 13 101 13 [1,2,0,6,8,12,10,5,0,9,7,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step257820 : Forces 13 101 13 [1,2,0,6,8,0,10,5,12,9,7,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step170189 : Forces 13 101 12 [1,2,0,6,8,0,10,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step257817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257818⟩, True.intro⟩, True.intro⟩, step257819⟩, True.intro⟩, True.intro⟩, step257820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104491 : Forces 13 101 11 [1,2,0,6,8,0,10,5,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step170189
  decide +kernel

theorem step104492 : Forces 13 101 11 [1,2,0,6,8,0,0,5,10,9,7,4] [] Required := by
  refine priced 9999 [(833,p 0x1544831439882c518828c2),(278,p 0x1344731431882c518828c2),(833,p 0x79a318a)] ?_
  decide +kernel

theorem step53543 : Forces 13 101 10 [1,2,0,6,8,0,0,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step104488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104489⟩, True.intro⟩, True.intro⟩, step104490⟩, step104491⟩, True.intro⟩, step104492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23931 : Forces 13 101 9 [1,2,0,6,8,0,0,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step53538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53539⟩, True.intro⟩, True.intro⟩, step53540⟩, step53541⟩, True.intro⟩, step53542⟩, step53543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53544 : Forces 13 101 10 [1,2,0,6,0,8,0,5,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step53545 : Forces 13 101 10 [1,2,9,6,0,8,0,5,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53546 : Forces 13 101 10 [1,2,0,6,9,8,0,5,0,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step104493 : Forces 13 101 11 [1,2,0,6,0,8,9,5,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step104494 : Forces 13 101 11 [1,2,10,6,0,8,9,5,0,0,7,4] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step104495 : Forces 13 101 11 [1,2,0,6,10,8,9,5,0,0,7,4] [] Required := by
  refine priced 9997 [(476,p 0x32c98940a49c4a4c34618830c2),(476,p 0x32c98940949c4a4c2c518828c2),(953,p 0x5294)] ?_
  decide +kernel

theorem step257821 : Forces 13 101 13 [1,2,0,6,0,8,9,5,10,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257822 : Forces 13 101 13 [1,2,12,6,0,8,9,5,10,0,7,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257823 : Forces 13 101 13 [1,2,0,6,12,8,9,5,10,0,7,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c628c3c718838c2)] ?_
  decide +kernel

theorem step257824 : Forces 13 101 13 [1,2,0,6,0,8,9,5,10,12,7,4] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step170190 : Forces 13 101 12 [1,2,0,6,0,8,9,5,10,0,7,4] [] Required := by
  refine splitGap ?_ step257821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257822⟩, True.intro⟩, step257823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104496 : Forces 13 101 11 [1,2,0,6,0,8,9,5,10,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170190
  decide +kernel

theorem step104497 : Forces 13 101 11 [1,2,0,6,0,8,9,5,0,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step53547 : Forces 13 101 10 [1,2,0,6,0,8,9,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step104493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104494⟩, True.intro⟩, step104495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104496⟩, step104497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104498 : Forces 13 101 11 [1,2,0,6,0,8,0,5,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104499 : Forces 13 101 11 [1,2,10,6,0,8,0,5,9,0,7,4] [] Required := by
  refine priced 8 [(1,p 0xc98a48b520992730f18a40a51852882942),(1,p 0x39ce)] ?_
  decide +kernel

theorem step104500 : Forces 13 101 11 [1,2,0,6,10,8,0,5,9,0,7,4] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520b94730939441c834618830c2),(416,p 0xc98a48c520a92730839439c834618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step257825 : Forces 13 101 13 [1,2,0,6,0,8,10,5,9,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257826 : Forces 13 101 13 [1,2,12,6,0,8,10,5,9,0,7,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step257827 : Forces 13 101 13 [1,2,0,6,12,8,10,5,9,0,7,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step257828 : Forces 13 101 13 [1,2,0,6,0,8,10,5,9,12,7,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step170191 : Forces 13 101 12 [1,2,0,6,0,8,10,5,9,0,7,4] [] Required := by
  refine splitGap ?_ step257825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257826⟩, True.intro⟩, step257827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104501 : Forces 13 101 11 [1,2,0,6,0,8,10,5,9,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170191
  decide +kernel

theorem step104502 : Forces 13 101 11 [1,2,0,6,0,8,0,5,9,10,7,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step53548 : Forces 13 101 10 [1,2,0,6,0,8,0,5,9,0,7,4] [] Required := by
  refine splitGap ?_ step104498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104499⟩, True.intro⟩, step104500⟩, True.intro⟩, step104501⟩, True.intro⟩, True.intro⟩, step104502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104503 : Forces 13 101 11 [1,2,0,6,0,8,0,5,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104504 : Forces 13 101 11 [1,2,10,6,0,8,0,5,0,9,7,4] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step104505 : Forces 13 101 11 [1,2,0,6,10,8,0,5,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step257829 : Forces 13 101 13 [1,2,0,6,0,8,10,5,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257830 : Forces 13 101 13 [1,2,12,6,0,8,10,5,0,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step257831 : Forces 13 101 13 [1,2,0,6,12,8,10,5,0,9,7,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step257832 : Forces 13 101 13 [1,2,0,6,0,8,10,5,12,9,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step170192 : Forces 13 101 12 [1,2,0,6,0,8,10,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step257829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257830⟩, True.intro⟩, step257831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104506 : Forces 13 101 11 [1,2,0,6,0,8,10,5,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step170192
  decide +kernel

theorem step104507 : Forces 13 101 11 [1,2,0,6,0,8,0,5,10,9,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step53549 : Forces 13 101 10 [1,2,0,6,0,8,0,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step104503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104504⟩, True.intro⟩, step104505⟩, True.intro⟩, step104506⟩, True.intro⟩, step104507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23932 : Forces 13 101 9 [1,2,0,6,0,8,0,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step53544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53545⟩, True.intro⟩, step53546⟩, True.intro⟩, step53547⟩, True.intro⟩, step53548⟩, step53549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53550 : Forces 13 101 10 [1,2,0,6,0,0,8,5,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53551 : Forces 13 101 10 [1,2,9,6,0,0,8,5,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step104508 : Forces 13 101 11 [1,2,0,6,9,0,8,5,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104509 : Forces 13 101 11 [1,2,10,6,9,0,8,5,0,0,7,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step104510 : Forces 13 101 11 [1,2,0,6,9,10,8,5,0,0,7,4] [] Required := by
  refine priced 9997 [(476,p 0x32c98940a49c4a4c34618830c2),(476,p 0x32c98940949c4a4c2c518828c2),(953,p 0x5294)] ?_
  decide +kernel

theorem step104511 : Forces 13 101 11 [1,2,0,6,9,0,8,5,10,0,7,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step257833 : Forces 13 101 13 [1,2,0,6,9,0,8,5,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257834 : Forces 13 101 13 [1,2,12,6,9,0,8,5,0,10,7,4] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step257835 : Forces 13 101 13 [1,2,0,6,9,12,8,5,0,10,7,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step257836 : Forces 13 101 13 [1,2,0,6,9,0,8,5,12,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step170193 : Forces 13 101 12 [1,2,0,6,9,0,8,5,0,10,7,4] [] Required := by
  refine splitGap ?_ step257833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257834⟩, True.intro⟩, True.intro⟩, step257835⟩, True.intro⟩, True.intro⟩, step257836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104512 : Forces 13 101 11 [1,2,0,6,9,0,8,5,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step170193
  decide +kernel

theorem step53552 : Forces 13 101 10 [1,2,0,6,9,0,8,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step104508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104509⟩, True.intro⟩, True.intro⟩, step104510⟩, True.intro⟩, True.intro⟩, step104511⟩, step104512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104513 : Forces 13 101 11 [1,2,0,6,0,9,8,5,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step104514 : Forces 13 101 11 [1,2,10,6,0,9,8,5,0,0,7,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step104515 : Forces 13 101 11 [1,2,0,6,10,9,8,5,0,0,7,4] [] Required := by
  refine priced 9997 [(476,p 0x32c98940a49c4a4c34618830c2),(476,p 0x32c98940949c4a4c2c518828c2),(953,p 0x5294)] ?_
  decide +kernel

theorem step257837 : Forces 13 101 13 [1,2,0,6,0,9,8,5,10,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257838 : Forces 13 101 13 [1,2,12,6,0,9,8,5,10,0,7,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257839 : Forces 13 101 13 [1,2,0,6,12,9,8,5,10,0,7,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c628c3c718838c2)] ?_
  decide +kernel

theorem step257840 : Forces 13 101 13 [1,2,0,6,0,9,8,5,10,12,7,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step170194 : Forces 13 101 12 [1,2,0,6,0,9,8,5,10,0,7,4] [] Required := by
  refine splitGap ?_ step257837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257838⟩, True.intro⟩, step257839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104516 : Forces 13 101 11 [1,2,0,6,0,9,8,5,10,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170194
  decide +kernel

theorem step104517 : Forces 13 101 11 [1,2,0,6,0,9,8,5,0,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step53553 : Forces 13 101 10 [1,2,0,6,0,9,8,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step104513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104514⟩, True.intro⟩, step104515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104516⟩, step104517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53554 : Forces 13 101 10 [1,2,0,6,0,0,8,5,9,0,7,4] [] Required := by
  refine priced 33 [(3,p 0x19314918a40a51c9a239482c518828c2),(1,p 0x5ca52489a294824418820c2)] ?_
  decide +kernel

theorem step104518 : Forces 13 101 11 [1,2,0,6,0,0,8,5,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step104519 : Forces 13 101 11 [1,2,10,6,0,0,8,5,0,9,7,4] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step104520 : Forces 13 101 11 [1,2,0,6,10,0,8,5,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step257841 : Forces 13 101 13 [1,2,0,6,0,10,8,5,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257842 : Forces 13 101 13 [1,2,12,6,0,10,8,5,0,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step257843 : Forces 13 101 13 [1,2,0,6,12,10,8,5,0,9,7,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step257844 : Forces 13 101 13 [1,2,0,6,0,10,8,5,12,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step170195 : Forces 13 101 12 [1,2,0,6,0,10,8,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step257841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257842⟩, True.intro⟩, step257843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104521 : Forces 13 101 11 [1,2,0,6,0,10,8,5,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step170195
  decide +kernel

theorem step104522 : Forces 13 101 11 [1,2,0,6,0,0,8,5,10,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step53555 : Forces 13 101 10 [1,2,0,6,0,0,8,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step104518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104519⟩, True.intro⟩, step104520⟩, step104521⟩, True.intro⟩, True.intro⟩, step104522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23933 : Forces 13 101 9 [1,2,0,6,0,0,8,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step53550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53551⟩, True.intro⟩, step53552⟩, step53553⟩, True.intro⟩, True.intro⟩, step53554⟩, step53555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53556 : Forces 13 101 10 [1,2,0,6,0,0,0,5,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step53557 : Forces 13 101 10 [1,2,9,6,0,0,0,5,8,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53558 : Forces 13 101 10 [1,2,0,6,9,0,0,5,8,0,7,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step104523 : Forces 13 101 11 [1,2,0,6,0,9,0,5,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104524 : Forces 13 101 11 [1,2,10,6,0,9,0,5,8,0,7,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step104525 : Forces 13 101 11 [1,2,0,6,10,9,0,5,8,0,7,4] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520b94730939441c834618830c2),(416,p 0xc98a48c520a92730839439c834618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step257845 : Forces 13 101 13 [1,2,0,6,0,9,10,5,8,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257846 : Forces 13 101 13 [1,2,12,6,0,9,10,5,8,0,7,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step257847 : Forces 13 101 13 [1,2,0,6,12,9,10,5,8,0,7,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step257848 : Forces 13 101 13 [1,2,0,6,0,9,10,5,8,12,7,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step170196 : Forces 13 101 12 [1,2,0,6,0,9,10,5,8,0,7,4] [] Required := by
  refine splitGap ?_ step257845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257846⟩, True.intro⟩, step257847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104526 : Forces 13 101 11 [1,2,0,6,0,9,10,5,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step170196
  decide +kernel

theorem step104527 : Forces 13 101 11 [1,2,0,6,0,9,0,5,8,10,7,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step53559 : Forces 13 101 10 [1,2,0,6,0,9,0,5,8,0,7,4] [] Required := by
  refine splitGap ?_ step104523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104524⟩, True.intro⟩, step104525⟩, True.intro⟩, step104526⟩, True.intro⟩, True.intro⟩, step104527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53560 : Forces 13 101 10 [1,2,0,6,0,0,9,5,8,0,7,4] [] Required := by
  refine priced 33 [(3,p 0x19314918a40a51c9a239482c518828c2),(1,p 0x5ca52489a294824418820c2)] ?_
  decide +kernel

theorem step53561 : Forces 13 101 10 [1,2,0,6,0,0,0,5,8,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step23934 : Forces 13 101 9 [1,2,0,6,0,0,0,5,8,0,7,4] [] Required := by
  refine splitGap ?_ step53556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53557⟩, True.intro⟩, step53558⟩, step53559⟩, step53560⟩, True.intro⟩, True.intro⟩, step53561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53562 : Forces 13 101 10 [1,2,0,6,0,0,0,5,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step53563 : Forces 13 101 10 [1,2,9,6,0,0,0,5,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53564 : Forces 13 101 10 [1,2,0,6,9,0,0,5,0,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step104528 : Forces 13 101 11 [1,2,0,6,0,9,0,5,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104529 : Forces 13 101 11 [1,2,10,6,0,9,0,5,0,8,7,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step104530 : Forces 13 101 11 [1,2,0,6,10,9,0,5,0,8,7,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step104531 : Forces 13 101 11 [1,2,0,6,0,9,10,5,0,8,7,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step104532 : Forces 13 101 11 [1,2,0,6,0,9,0,5,10,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step53565 : Forces 13 101 10 [1,2,0,6,0,9,0,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step104528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104529⟩, True.intro⟩, step104530⟩, True.intro⟩, step104531⟩, True.intro⟩, step104532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104533 : Forces 13 101 11 [1,2,0,6,0,0,9,5,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step104534 : Forces 13 101 11 [1,2,10,6,0,0,9,5,0,8,7,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step257849 : Forces 13 101 13 [1,2,0,6,10,0,9,5,0,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257850 : Forces 13 101 13 [1,2,12,6,10,0,9,5,0,8,7,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step350786 : Forces 13 101 14 [1,2,0,6,10,12,9,5,0,8,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350787 : Forces 13 101 14 [1,2,13,6,10,12,9,5,0,8,7,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step350788 : Forces 13 101 14 [1,2,0,6,10,12,9,5,13,8,7,4] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step257851 : Forces 13 101 13 [1,2,0,6,10,12,9,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step350786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257852 : Forces 13 101 13 [1,2,0,6,10,0,9,5,12,8,7,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step170197 : Forces 13 101 12 [1,2,0,6,10,0,9,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step257849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257850⟩, True.intro⟩, True.intro⟩, step257851⟩, True.intro⟩, True.intro⟩, step257852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104535 : Forces 13 101 11 [1,2,0,6,10,0,9,5,0,8,7,4] [] Required := by
  refine advance 10 12 ?_ step170197
  decide +kernel

theorem step104536 : Forces 13 101 11 [1,2,0,6,0,10,9,5,0,8,7,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step104537 : Forces 13 101 11 [1,2,0,6,0,0,9,5,10,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step53566 : Forces 13 101 10 [1,2,0,6,0,0,9,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step104533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104534⟩, True.intro⟩, step104535⟩, step104536⟩, True.intro⟩, True.intro⟩, step104537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53567 : Forces 13 101 10 [1,2,0,6,0,0,0,5,9,8,7,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step23935 : Forces 13 101 9 [1,2,0,6,0,0,0,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step53562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53563⟩, True.intro⟩, step53564⟩, step53565⟩, step53566⟩, True.intro⟩, step53567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10892 : Forces 13 101 8 [1,2,0,6,0,0,0,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step23929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23930⟩, True.intro⟩, step23931⟩, step23932⟩, step23933⟩, True.intro⟩, step23934⟩, step23935⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
