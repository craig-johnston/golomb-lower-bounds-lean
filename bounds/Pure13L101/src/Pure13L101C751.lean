import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step121986 : Forces 13 101 11 [1,7,0,0,0,6,9,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step121987 : Forces 13 101 11 [1,7,10,0,0,6,9,4,0,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x174c94a06922106)] ?_
  decide +kernel

theorem step194743 : Forces 13 101 12 [1,7,0,10,0,6,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step194744 : Forces 13 101 12 [1,7,11,10,0,6,9,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step283520 : Forces 13 101 13 [1,7,0,10,11,6,9,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step283521 : Forces 13 101 13 [1,7,12,10,11,6,9,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step283522 : Forces 13 101 13 [1,7,0,10,11,6,9,4,12,0,2,3] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c44618830c2)] ?_
  decide +kernel

theorem step283523 : Forces 13 101 13 [1,7,0,10,11,6,9,4,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194745 : Forces 13 101 12 [1,7,0,10,11,6,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283522⟩, step283523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194746 : Forces 13 101 12 [1,7,0,10,0,6,9,4,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step194747 : Forces 13 101 12 [1,7,0,10,0,6,9,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121988 : Forces 13 101 11 [1,7,0,10,0,6,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194744⟩, True.intro⟩, step194745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194746⟩, step194747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194748 : Forces 13 101 12 [1,7,0,0,10,6,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step194749 : Forces 13 101 12 [1,7,11,0,10,6,9,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step283524 : Forces 13 101 13 [1,7,0,11,10,6,9,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step283525 : Forces 13 101 13 [1,7,12,11,10,6,9,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step283526 : Forces 13 101 13 [1,7,0,11,10,6,9,4,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step283527 : Forces 13 101 13 [1,7,0,11,10,6,9,4,0,12,2,3] [] Required := by
  refine priced 2 [(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step194750 : Forces 13 101 12 [1,7,0,11,10,6,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283526⟩, step283527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194751 : Forces 13 101 12 [1,7,0,0,10,6,9,4,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step194752 : Forces 13 101 12 [1,7,0,0,10,6,9,4,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step121989 : Forces 13 101 11 [1,7,0,0,10,6,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194749⟩, step194750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194751⟩, step194752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194753 : Forces 13 101 12 [1,7,0,0,0,6,9,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step194754 : Forces 13 101 12 [1,7,11,0,0,6,9,4,10,0,2,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step283528 : Forces 13 101 13 [1,7,0,11,0,6,9,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283529 : Forces 13 101 13 [1,7,12,11,0,6,9,4,10,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step283530 : Forces 13 101 13 [1,7,0,11,12,6,9,4,10,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step283531 : Forces 13 101 13 [1,7,0,11,0,6,9,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194755 : Forces 13 101 12 [1,7,0,11,0,6,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283529⟩, True.intro⟩, step283530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283532 : Forces 13 101 13 [1,7,0,0,11,6,9,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step283533 : Forces 13 101 13 [1,7,12,0,11,6,9,4,10,0,2,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step283534 : Forces 13 101 13 [1,7,0,12,11,6,9,4,10,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step283535 : Forces 13 101 13 [1,7,0,0,11,6,9,4,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194756 : Forces 13 101 12 [1,7,0,0,11,6,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283533⟩, step283534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194757 : Forces 13 101 12 [1,7,0,0,0,6,9,4,10,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121990 : Forces 13 101 11 [1,7,0,0,0,6,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194754⟩, step194755⟩, step194756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121991 : Forces 13 101 11 [1,7,0,0,0,6,9,4,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step66599 : Forces 13 101 10 [1,7,0,0,0,6,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121987⟩, step121988⟩, step121989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121990⟩, step121991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121992 : Forces 13 101 11 [1,7,0,0,0,6,0,4,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step194758 : Forces 13 101 12 [1,7,10,0,0,6,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step283536 : Forces 13 101 13 [1,7,10,11,0,6,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283537 : Forces 13 101 13 [1,7,10,11,12,6,0,4,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step283538 : Forces 13 101 13 [1,7,10,11,0,6,12,4,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step283539 : Forces 13 101 13 [1,7,10,11,0,6,0,4,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step194759 : Forces 13 101 12 [1,7,10,11,0,6,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283537⟩, True.intro⟩, step283538⟩, True.intro⟩, True.intro⟩, step283539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194760 : Forces 13 101 12 [1,7,10,0,11,6,0,4,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step194761 : Forces 13 101 12 [1,7,10,0,0,6,11,4,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step194762 : Forces 13 101 12 [1,7,10,0,0,6,0,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121993 : Forces 13 101 11 [1,7,10,0,0,6,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194759⟩, step194760⟩, True.intro⟩, step194761⟩, True.intro⟩, True.intro⟩, step194762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194763 : Forces 13 101 12 [1,7,0,10,0,6,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step283540 : Forces 13 101 13 [1,7,11,10,0,6,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283541 : Forces 13 101 13 [1,7,11,10,12,6,0,4,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step283542 : Forces 13 101 13 [1,7,11,10,0,6,12,4,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step283543 : Forces 13 101 13 [1,7,11,10,0,6,0,4,9,12,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step194764 : Forces 13 101 12 [1,7,11,10,0,6,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283541⟩, True.intro⟩, step283542⟩, True.intro⟩, True.intro⟩, step283543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283544 : Forces 13 101 13 [1,7,0,10,11,6,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step412634 : Forces 13 101 15 [1,7,12,10,11,6,0,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412635 : Forces 13 101 15 [1,7,12,10,11,6,14,4,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step412636 : Forces 13 101 15 [1,7,12,10,11,6,0,4,9,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step365889 : Forces 13 101 14 [1,7,12,10,11,6,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412635⟩, True.intro⟩, True.intro⟩, step412636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283545 : Forces 13 101 13 [1,7,12,10,11,6,0,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365889
  decide +kernel

theorem step412637 : Forces 13 101 15 [1,7,0,10,11,6,12,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412638 : Forces 13 101 15 [1,7,14,10,11,6,12,4,9,0,2,3] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step412639 : Forces 13 101 15 [1,7,0,10,11,6,12,4,9,14,2,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step365890 : Forces 13 101 14 [1,7,0,10,11,6,12,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283546 : Forces 13 101 13 [1,7,0,10,11,6,12,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365890
  decide +kernel

theorem step283547 : Forces 13 101 13 [1,7,0,10,11,6,0,4,9,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194765 : Forces 13 101 12 [1,7,0,10,11,6,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283546⟩, True.intro⟩, True.intro⟩, step283547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283548 : Forces 13 101 13 [1,7,0,10,0,6,11,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283549 : Forces 13 101 13 [1,7,12,10,0,6,11,4,9,0,2,3] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step412640 : Forces 13 101 15 [1,7,0,10,12,6,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412641 : Forces 13 101 15 [1,7,14,10,12,6,11,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step412642 : Forces 13 101 15 [1,7,0,10,12,6,11,4,9,14,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step365891 : Forces 13 101 14 [1,7,0,10,12,6,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283550 : Forces 13 101 13 [1,7,0,10,12,6,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365891
  decide +kernel

theorem step283551 : Forces 13 101 13 [1,7,0,10,0,6,11,4,9,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194766 : Forces 13 101 12 [1,7,0,10,0,6,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283549⟩, True.intro⟩, step283550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194767 : Forces 13 101 12 [1,7,0,10,0,6,0,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121994 : Forces 13 101 11 [1,7,0,10,0,6,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194764⟩, True.intro⟩, step194765⟩, True.intro⟩, step194766⟩, True.intro⟩, True.intro⟩, step194767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194768 : Forces 13 101 12 [1,7,0,0,10,6,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step283552 : Forces 13 101 13 [1,7,11,0,10,6,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412643 : Forces 13 101 15 [1,7,11,12,10,6,0,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412644 : Forces 13 101 15 [1,7,11,12,10,6,14,4,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step412645 : Forces 13 101 15 [1,7,11,12,10,6,0,4,9,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step365892 : Forces 13 101 14 [1,7,11,12,10,6,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412644⟩, True.intro⟩, True.intro⟩, step412645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283553 : Forces 13 101 13 [1,7,11,12,10,6,0,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365892
  decide +kernel

theorem step283554 : Forces 13 101 13 [1,7,11,0,10,6,12,4,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step283555 : Forces 13 101 13 [1,7,11,0,10,6,0,4,9,12,2,3] [] Required := by
  refine priced 7 [(1,p 0x990730839468a41842082102)] ?_
  decide +kernel

theorem step194769 : Forces 13 101 12 [1,7,11,0,10,6,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283553⟩, True.intro⟩, True.intro⟩, step283554⟩, True.intro⟩, True.intro⟩, step283555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283556 : Forces 13 101 13 [1,7,0,11,10,6,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step412646 : Forces 13 101 15 [1,7,12,11,10,6,0,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412647 : Forces 13 101 15 [1,7,12,11,10,6,14,4,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step412648 : Forces 13 101 15 [1,7,12,11,10,6,0,4,9,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step365893 : Forces 13 101 14 [1,7,12,11,10,6,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412647⟩, True.intro⟩, True.intro⟩, step412648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283557 : Forces 13 101 13 [1,7,12,11,10,6,0,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365893
  decide +kernel

theorem step283558 : Forces 13 101 13 [1,7,0,11,10,6,12,4,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step283559 : Forces 13 101 13 [1,7,0,11,10,6,0,4,9,12,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step194770 : Forces 13 101 12 [1,7,0,11,10,6,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283558⟩, True.intro⟩, True.intro⟩, step283559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283560 : Forces 13 101 13 [1,7,0,0,10,6,11,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step412649 : Forces 13 101 15 [1,7,12,0,10,6,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412650 : Forces 13 101 15 [1,7,12,14,10,6,11,4,9,0,2,3] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step412651 : Forces 13 101 15 [1,7,12,0,10,6,11,4,9,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step365894 : Forces 13 101 14 [1,7,12,0,10,6,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283561 : Forces 13 101 13 [1,7,12,0,10,6,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365894
  decide +kernel

theorem step283562 : Forces 13 101 13 [1,7,0,12,10,6,11,4,9,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step283563 : Forces 13 101 13 [1,7,0,0,10,6,11,4,9,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194771 : Forces 13 101 12 [1,7,0,0,10,6,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283561⟩, step283562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194772 : Forces 13 101 12 [1,7,0,0,10,6,0,4,9,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step121995 : Forces 13 101 11 [1,7,0,0,10,6,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194769⟩, step194770⟩, True.intro⟩, True.intro⟩, step194771⟩, True.intro⟩, True.intro⟩, step194772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194773 : Forces 13 101 12 [1,7,0,0,0,6,10,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step283564 : Forces 13 101 13 [1,7,11,0,0,6,10,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step283565 : Forces 13 101 13 [1,7,11,12,0,6,10,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step283566 : Forces 13 101 13 [1,7,11,0,12,6,10,4,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step283567 : Forces 13 101 13 [1,7,11,0,0,6,10,4,9,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194774 : Forces 13 101 12 [1,7,11,0,0,6,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283565⟩, step283566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283568 : Forces 13 101 13 [1,7,0,11,0,6,10,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283569 : Forces 13 101 13 [1,7,12,11,0,6,10,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step283570 : Forces 13 101 13 [1,7,0,11,12,6,10,4,9,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step283571 : Forces 13 101 13 [1,7,0,11,0,6,10,4,9,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194775 : Forces 13 101 12 [1,7,0,11,0,6,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283569⟩, True.intro⟩, step283570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283572 : Forces 13 101 13 [1,7,0,0,11,6,10,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step283573 : Forces 13 101 13 [1,7,12,0,11,6,10,4,9,0,2,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step283574 : Forces 13 101 13 [1,7,0,12,11,6,10,4,9,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step283575 : Forces 13 101 13 [1,7,0,0,11,6,10,4,9,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194776 : Forces 13 101 12 [1,7,0,0,11,6,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283573⟩, step283574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194777 : Forces 13 101 12 [1,7,0,0,0,6,10,4,9,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step121996 : Forces 13 101 11 [1,7,0,0,0,6,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194774⟩, step194775⟩, step194776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121997 : Forces 13 101 11 [1,7,0,0,0,6,0,4,9,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step66600 : Forces 13 101 10 [1,7,0,0,0,6,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step121992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121993⟩, step121994⟩, step121995⟩, True.intro⟩, step121996⟩, True.intro⟩, True.intro⟩, step121997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121998 : Forces 13 101 11 [1,7,0,0,0,6,0,4,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step283576 : Forces 13 101 13 [1,7,10,0,0,6,0,4,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step365895 : Forces 13 101 14 [1,7,10,12,0,6,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step436032 : Forces 13 101 16 [1,7,10,12,13,6,0,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step436033 : Forces 13 101 16 [1,7,10,12,13,6,15,4,0,9,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step436034 : Forces 13 101 16 [1,7,10,12,13,6,0,4,15,9,2,3] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step412652 : Forces 13 101 15 [1,7,10,12,13,6,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step436032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436033⟩, True.intro⟩, step436034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365896 : Forces 13 101 14 [1,7,10,12,13,6,0,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412652
  decide +kernel

theorem step365897 : Forces 13 101 14 [1,7,10,12,0,6,13,4,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step365898 : Forces 13 101 14 [1,7,10,12,0,6,0,4,13,9,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step283577 : Forces 13 101 13 [1,7,10,12,0,6,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365896⟩, True.intro⟩, step365897⟩, True.intro⟩, step365898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283578 : Forces 13 101 13 [1,7,10,0,12,6,0,4,0,9,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step283579 : Forces 13 101 13 [1,7,10,0,0,6,12,4,0,9,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step283580 : Forces 13 101 13 [1,7,10,0,0,6,0,4,12,9,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step194778 : Forces 13 101 12 [1,7,10,0,0,6,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step283576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283577⟩, step283578⟩, True.intro⟩, step283579⟩, True.intro⟩, step283580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121999 : Forces 13 101 11 [1,7,10,0,0,6,0,4,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step194778
  decide +kernel

theorem step283581 : Forces 13 101 13 [1,7,0,10,0,6,0,4,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step365899 : Forces 13 101 14 [1,7,12,10,0,6,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step365900 : Forces 13 101 14 [1,7,12,10,13,6,0,4,0,9,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step365901 : Forces 13 101 14 [1,7,12,10,0,6,13,4,0,9,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step365902 : Forces 13 101 14 [1,7,12,10,0,6,0,4,13,9,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step283582 : Forces 13 101 13 [1,7,12,10,0,6,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365900⟩, True.intro⟩, step365901⟩, True.intro⟩, step365902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365903 : Forces 13 101 14 [1,7,0,10,12,6,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step436035 : Forces 13 101 16 [1,7,13,10,12,6,0,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step436036 : Forces 13 101 16 [1,7,13,10,12,6,15,4,0,9,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step436037 : Forces 13 101 16 [1,7,13,10,12,6,0,4,15,9,2,3] [] Required := by
  refine collision 1 4 7 11 30 ?_
  decide +kernel

theorem step412653 : Forces 13 101 15 [1,7,13,10,12,6,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step436035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436036⟩, True.intro⟩, step436037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365904 : Forces 13 101 14 [1,7,13,10,12,6,0,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412653
  decide +kernel

theorem step436038 : Forces 13 101 16 [1,7,0,10,12,6,13,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436039 : Forces 13 101 16 [1,7,15,10,12,6,13,4,0,9,2,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step436040 : Forces 13 101 16 [1,7,0,10,12,6,13,4,15,9,2,3] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step412654 : Forces 13 101 15 [1,7,0,10,12,6,13,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step436038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365905 : Forces 13 101 14 [1,7,0,10,12,6,13,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412654
  decide +kernel

theorem step365906 : Forces 13 101 14 [1,7,0,10,12,6,0,4,13,9,2,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step283583 : Forces 13 101 13 [1,7,0,10,12,6,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365905⟩, True.intro⟩, step365906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365907 : Forces 13 101 14 [1,7,0,10,0,6,12,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step436041 : Forces 13 101 16 [1,7,13,10,0,6,12,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step436042 : Forces 13 101 16 [1,7,13,10,15,6,12,4,0,9,2,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step436043 : Forces 13 101 16 [1,7,13,10,0,6,12,4,15,9,2,3] [] Required := by
  refine collision 1 4 7 11 30 ?_
  decide +kernel

theorem step412655 : Forces 13 101 15 [1,7,13,10,0,6,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step436041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365908 : Forces 13 101 14 [1,7,13,10,0,6,12,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412655
  decide +kernel

theorem step436044 : Forces 13 101 16 [1,7,0,10,13,6,12,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436045 : Forces 13 101 16 [1,7,15,10,13,6,12,4,0,9,2,3] [] Required := by
  refine collision 1 3 5 8 22 ?_
  decide +kernel

theorem step436046 : Forces 13 101 16 [1,7,0,10,13,6,12,4,15,9,2,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step412656 : Forces 13 101 15 [1,7,0,10,13,6,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step436044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365909 : Forces 13 101 14 [1,7,0,10,13,6,12,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412656
  decide +kernel

theorem step365910 : Forces 13 101 14 [1,7,0,10,0,6,12,4,13,9,2,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step283584 : Forces 13 101 13 [1,7,0,10,0,6,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365908⟩, True.intro⟩, step365909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283585 : Forces 13 101 13 [1,7,0,10,0,6,0,4,12,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step194779 : Forces 13 101 12 [1,7,0,10,0,6,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step283581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283582⟩, True.intro⟩, step283583⟩, True.intro⟩, step283584⟩, True.intro⟩, step283585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122000 : Forces 13 101 11 [1,7,0,10,0,6,0,4,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step194779
  decide +kernel

theorem step283586 : Forces 13 101 13 [1,7,0,0,10,6,0,4,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step365911 : Forces 13 101 14 [1,7,12,0,10,6,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step436047 : Forces 13 101 16 [1,7,12,13,10,6,0,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step436048 : Forces 13 101 16 [1,7,12,13,10,6,15,4,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step436049 : Forces 13 101 16 [1,7,12,13,10,6,0,4,15,9,2,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step412657 : Forces 13 101 15 [1,7,12,13,10,6,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step436047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436048⟩, True.intro⟩, step436049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365912 : Forces 13 101 14 [1,7,12,13,10,6,0,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412657
  decide +kernel

theorem step365913 : Forces 13 101 14 [1,7,12,0,10,6,13,4,0,9,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step365914 : Forces 13 101 14 [1,7,12,0,10,6,0,4,13,9,2,3] [] Required := by
  refine priced 6 [(1,p 0x990730739468841842082102)] ?_
  decide +kernel

theorem step283587 : Forces 13 101 13 [1,7,12,0,10,6,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365912⟩, True.intro⟩, True.intro⟩, step365913⟩, True.intro⟩, step365914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365915 : Forces 13 101 14 [1,7,0,12,10,6,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step436050 : Forces 13 101 16 [1,7,13,12,10,6,0,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step436051 : Forces 13 101 16 [1,7,13,12,10,6,15,4,0,9,2,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step436052 : Forces 13 101 16 [1,7,13,12,10,6,0,4,15,9,2,3] [] Required := by
  refine collision 0 4 7 12 33 ?_
  decide +kernel

theorem step412658 : Forces 13 101 15 [1,7,13,12,10,6,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step436050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436051⟩, True.intro⟩, step436052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365916 : Forces 13 101 14 [1,7,13,12,10,6,0,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412658
  decide +kernel

theorem step436053 : Forces 13 101 16 [1,7,0,12,10,6,13,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436054 : Forces 13 101 16 [1,7,15,12,10,6,13,4,0,9,2,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step436055 : Forces 13 101 16 [1,7,0,12,10,6,13,4,15,9,2,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step412659 : Forces 13 101 15 [1,7,0,12,10,6,13,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step436053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365917 : Forces 13 101 14 [1,7,0,12,10,6,13,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412659
  decide +kernel

theorem step365918 : Forces 13 101 14 [1,7,0,12,10,6,0,4,13,9,2,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step283588 : Forces 13 101 13 [1,7,0,12,10,6,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365917⟩, True.intro⟩, step365918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283589 : Forces 13 101 13 [1,7,0,0,10,6,12,4,0,9,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step283590 : Forces 13 101 13 [1,7,0,0,10,6,0,4,12,9,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step194780 : Forces 13 101 12 [1,7,0,0,10,6,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step283586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283587⟩, step283588⟩, True.intro⟩, True.intro⟩, step283589⟩, True.intro⟩, step283590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122001 : Forces 13 101 11 [1,7,0,0,10,6,0,4,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step194780
  decide +kernel

theorem step122002 : Forces 13 101 11 [1,7,0,0,0,6,10,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step122003 : Forces 13 101 11 [1,7,0,0,0,6,0,4,10,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step66601 : Forces 13 101 10 [1,7,0,0,0,6,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step121998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121999⟩, step122000⟩, step122001⟩, True.intro⟩, step122002⟩, True.intro⟩, step122003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
