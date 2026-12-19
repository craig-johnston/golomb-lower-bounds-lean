import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72509 : Forces 13 101 10 [1,3,0,0,6,8,0,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step72510 : Forces 13 101 10 [1,3,9,0,6,8,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x55344739c2108)] ?_
  decide +kernel

theorem step131524 : Forces 13 101 11 [1,3,0,9,6,8,0,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step131525 : Forces 13 101 11 [1,3,10,9,6,8,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step206583 : Forces 13 101 12 [1,3,0,9,6,8,10,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step206584 : Forces 13 101 12 [1,3,11,9,6,8,10,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step297979 : Forces 13 101 13 [1,3,0,9,6,8,10,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297980 : Forces 13 101 13 [1,3,12,9,6,8,10,11,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step297981 : Forces 13 101 13 [1,3,0,9,6,8,10,11,12,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step374556 : Forces 13 101 14 [1,3,0,9,6,8,10,11,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374557 : Forces 13 101 14 [1,3,13,9,6,8,10,11,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374558 : Forces 13 101 14 [1,3,0,9,6,8,10,11,13,12,5,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step297982 : Forces 13 101 13 [1,3,0,9,6,8,10,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step374556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206585 : Forces 13 101 12 [1,3,0,9,6,8,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step297979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297981⟩, step297982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297983 : Forces 13 101 13 [1,3,0,9,6,8,10,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297984 : Forces 13 101 13 [1,3,12,9,6,8,10,0,11,0,5,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step297985 : Forces 13 101 13 [1,3,0,9,6,8,10,12,11,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step297986 : Forces 13 101 13 [1,3,0,9,6,8,10,0,11,12,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step206586 : Forces 13 101 12 [1,3,0,9,6,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step297983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297985⟩, True.intro⟩, step297986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206587 : Forces 13 101 12 [1,3,0,9,6,8,10,0,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step131526 : Forces 13 101 11 [1,3,0,9,6,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step206583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206585⟩, step206586⟩, step206587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206588 : Forces 13 101 12 [1,3,0,9,6,8,0,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step206589 : Forces 13 101 12 [1,3,11,9,6,8,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step297987 : Forces 13 101 13 [1,3,0,9,6,8,11,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297988 : Forces 13 101 13 [1,3,12,9,6,8,11,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step374559 : Forces 13 101 14 [1,3,0,9,6,8,11,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374560 : Forces 13 101 14 [1,3,13,9,6,8,11,10,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step374561 : Forces 13 101 14 [1,3,0,9,6,8,11,10,12,13,5,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step297989 : Forces 13 101 13 [1,3,0,9,6,8,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step374559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297990 : Forces 13 101 13 [1,3,0,9,6,8,11,10,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206590 : Forces 13 101 12 [1,3,0,9,6,8,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step297987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297989⟩, step297990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297991 : Forces 13 101 13 [1,3,0,9,6,8,0,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297992 : Forces 13 101 13 [1,3,12,9,6,8,0,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step374562 : Forces 13 101 14 [1,3,0,9,6,8,12,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374563 : Forces 13 101 14 [1,3,13,9,6,8,12,10,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step374564 : Forces 13 101 14 [1,3,0,9,6,8,12,10,11,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step297993 : Forces 13 101 13 [1,3,0,9,6,8,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step374562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297994 : Forces 13 101 13 [1,3,0,9,6,8,0,10,11,12,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step206591 : Forces 13 101 12 [1,3,0,9,6,8,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step297991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297993⟩, True.intro⟩, True.intro⟩, step297994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297995 : Forces 13 101 13 [1,3,0,9,6,8,0,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step297996 : Forces 13 101 13 [1,3,12,9,6,8,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step374565 : Forces 13 101 14 [1,3,0,9,6,8,12,10,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374566 : Forces 13 101 14 [1,3,13,9,6,8,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374567 : Forces 13 101 14 [1,3,0,9,6,8,12,10,13,11,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step297997 : Forces 13 101 13 [1,3,0,9,6,8,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step374565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297998 : Forces 13 101 13 [1,3,0,9,6,8,0,10,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step206592 : Forces 13 101 12 [1,3,0,9,6,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step297995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297997⟩, True.intro⟩, step297998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131527 : Forces 13 101 11 [1,3,0,9,6,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step206588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206590⟩, True.intro⟩, step206591⟩, step206592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206593 : Forces 13 101 12 [1,3,0,9,6,8,0,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step206594 : Forces 13 101 12 [1,3,11,9,6,8,0,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step297999 : Forces 13 101 13 [1,3,0,9,6,8,11,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298000 : Forces 13 101 13 [1,3,12,9,6,8,11,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step298001 : Forces 13 101 13 [1,3,0,9,6,8,11,12,10,0,5,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step298002 : Forces 13 101 13 [1,3,0,9,6,8,11,0,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206595 : Forces 13 101 12 [1,3,0,9,6,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step297999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298001⟩, True.intro⟩, step298002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298003 : Forces 13 101 13 [1,3,0,9,6,8,0,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298004 : Forces 13 101 13 [1,3,12,9,6,8,0,11,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step298005 : Forces 13 101 13 [1,3,0,9,6,8,12,11,10,0,5,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step374568 : Forces 13 101 14 [1,3,0,9,6,8,0,11,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374569 : Forces 13 101 14 [1,3,13,9,6,8,0,11,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374570 : Forces 13 101 14 [1,3,0,9,6,8,13,11,10,12,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step298006 : Forces 13 101 13 [1,3,0,9,6,8,0,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step374568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206596 : Forces 13 101 12 [1,3,0,9,6,8,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step298003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298005⟩, True.intro⟩, True.intro⟩, step298006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298007 : Forces 13 101 13 [1,3,0,9,6,8,0,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step298008 : Forces 13 101 13 [1,3,12,9,6,8,0,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298009 : Forces 13 101 13 [1,3,0,9,6,8,12,0,10,11,5,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step374571 : Forces 13 101 14 [1,3,0,9,6,8,0,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374572 : Forces 13 101 14 [1,3,13,9,6,8,0,12,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374573 : Forces 13 101 14 [1,3,0,9,6,8,13,12,10,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step298010 : Forces 13 101 13 [1,3,0,9,6,8,0,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step374571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206597 : Forces 13 101 12 [1,3,0,9,6,8,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step298007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298009⟩, step298010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131528 : Forces 13 101 11 [1,3,0,9,6,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step206593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206595⟩, step206596⟩, True.intro⟩, step206597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131529 : Forces 13 101 11 [1,3,0,9,6,8,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step72511 : Forces 13 101 10 [1,3,0,9,6,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131526⟩, step131527⟩, step131528⟩, step131529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131530 : Forces 13 101 11 [1,3,0,0,6,8,9,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step131531 : Forces 13 101 11 [1,3,10,0,6,8,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step206598 : Forces 13 101 12 [1,3,0,10,6,8,9,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step206599 : Forces 13 101 12 [1,3,11,10,6,8,9,0,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step298011 : Forces 13 101 13 [1,3,0,10,6,8,9,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298012 : Forces 13 101 13 [1,3,12,10,6,8,9,11,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step298013 : Forces 13 101 13 [1,3,0,10,6,8,9,11,12,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step298014 : Forces 13 101 13 [1,3,0,10,6,8,9,11,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step206600 : Forces 13 101 12 [1,3,0,10,6,8,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step298011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298013⟩, step298014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298015 : Forces 13 101 13 [1,3,0,10,6,8,9,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298016 : Forces 13 101 13 [1,3,12,10,6,8,9,0,11,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step298017 : Forces 13 101 13 [1,3,0,10,6,8,9,12,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step298018 : Forces 13 101 13 [1,3,0,10,6,8,9,0,11,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step206601 : Forces 13 101 12 [1,3,0,10,6,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step298015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298017⟩, True.intro⟩, step298018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206602 : Forces 13 101 12 [1,3,0,10,6,8,9,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131532 : Forces 13 101 11 [1,3,0,10,6,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step206598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206600⟩, step206601⟩, step206602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206603 : Forces 13 101 12 [1,3,0,0,6,8,9,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step206604 : Forces 13 101 12 [1,3,11,0,6,8,9,10,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step206605 : Forces 13 101 12 [1,3,0,11,6,8,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step298019 : Forces 13 101 13 [1,3,0,0,6,8,9,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step374574 : Forces 13 101 14 [1,3,12,0,6,8,9,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step374575 : Forces 13 101 14 [1,3,12,13,6,8,9,10,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step374576 : Forces 13 101 14 [1,3,12,0,6,8,9,10,11,13,5,2] [] Required := by
  refine priced 2 [(1,p 0x2908)] ?_
  decide +kernel

theorem step298020 : Forces 13 101 13 [1,3,12,0,6,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step374574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374577 : Forces 13 101 14 [1,3,0,12,6,8,9,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374578 : Forces 13 101 14 [1,3,13,12,6,8,9,10,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step374579 : Forces 13 101 14 [1,3,0,12,6,8,9,10,11,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step298021 : Forces 13 101 13 [1,3,0,12,6,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step374577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298022 : Forces 13 101 13 [1,3,0,0,6,8,9,10,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206606 : Forces 13 101 12 [1,3,0,0,6,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step298019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298020⟩, step298021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298023 : Forces 13 101 13 [1,3,0,0,6,8,9,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step298024 : Forces 13 101 13 [1,3,12,0,6,8,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298025 : Forces 13 101 13 [1,3,0,12,6,8,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step298026 : Forces 13 101 13 [1,3,0,0,6,8,9,10,12,11,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step206607 : Forces 13 101 12 [1,3,0,0,6,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step298023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298024⟩, step298025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131533 : Forces 13 101 11 [1,3,0,0,6,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step206603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206604⟩, step206605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206606⟩, step206607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206608 : Forces 13 101 12 [1,3,0,0,6,8,9,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step206609 : Forces 13 101 12 [1,3,11,0,6,8,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step206610 : Forces 13 101 12 [1,3,0,11,6,8,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step298027 : Forces 13 101 13 [1,3,0,0,6,8,9,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step374580 : Forces 13 101 14 [1,3,12,0,6,8,9,11,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step374581 : Forces 13 101 14 [1,3,12,13,6,8,9,11,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step374582 : Forces 13 101 14 [1,3,12,0,6,8,9,11,10,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298028 : Forces 13 101 13 [1,3,12,0,6,8,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step374580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374583 : Forces 13 101 14 [1,3,0,12,6,8,9,11,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374584 : Forces 13 101 14 [1,3,13,12,6,8,9,11,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step374585 : Forces 13 101 14 [1,3,0,12,6,8,9,11,10,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298029 : Forces 13 101 13 [1,3,0,12,6,8,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step374583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298030 : Forces 13 101 13 [1,3,0,0,6,8,9,11,10,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step206611 : Forces 13 101 12 [1,3,0,0,6,8,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step298027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298028⟩, step298029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298031 : Forces 13 101 13 [1,3,0,0,6,8,9,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step298032 : Forces 13 101 13 [1,3,12,0,6,8,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298033 : Forces 13 101 13 [1,3,0,12,6,8,9,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step298034 : Forces 13 101 13 [1,3,0,0,6,8,9,12,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206612 : Forces 13 101 12 [1,3,0,0,6,8,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step298031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298032⟩, step298033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131534 : Forces 13 101 11 [1,3,0,0,6,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step206608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206609⟩, step206610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206611⟩, True.intro⟩, step206612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131535 : Forces 13 101 11 [1,3,0,0,6,8,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step72512 : Forces 13 101 10 [1,3,0,0,6,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131531⟩, step131532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131533⟩, step131534⟩, step131535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131536 : Forces 13 101 11 [1,3,0,0,6,8,0,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step131537 : Forces 13 101 11 [1,3,10,0,6,8,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step206613 : Forces 13 101 12 [1,3,0,10,6,8,0,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step206614 : Forces 13 101 12 [1,3,11,10,6,8,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step298035 : Forces 13 101 13 [1,3,0,10,6,8,11,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298036 : Forces 13 101 13 [1,3,12,10,6,8,11,9,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step374586 : Forces 13 101 14 [1,3,0,10,6,8,11,9,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374587 : Forces 13 101 14 [1,3,13,10,6,8,11,9,12,0,5,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step374588 : Forces 13 101 14 [1,3,0,10,6,8,11,9,12,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298037 : Forces 13 101 13 [1,3,0,10,6,8,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step374586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298038 : Forces 13 101 13 [1,3,0,10,6,8,11,9,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206615 : Forces 13 101 12 [1,3,0,10,6,8,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step298035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298037⟩, step298038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298039 : Forces 13 101 13 [1,3,0,10,6,8,0,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298040 : Forces 13 101 13 [1,3,12,10,6,8,0,9,11,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step298041 : Forces 13 101 13 [1,3,0,10,6,8,12,9,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step374589 : Forces 13 101 14 [1,3,0,10,6,8,0,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374590 : Forces 13 101 14 [1,3,13,10,6,8,0,9,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374591 : Forces 13 101 14 [1,3,0,10,6,8,13,9,11,12,5,2] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step298042 : Forces 13 101 13 [1,3,0,10,6,8,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step374589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206616 : Forces 13 101 12 [1,3,0,10,6,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step298039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298041⟩, True.intro⟩, True.intro⟩, step298042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206617 : Forces 13 101 12 [1,3,0,10,6,8,0,9,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131538 : Forces 13 101 11 [1,3,0,10,6,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step206613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206615⟩, True.intro⟩, step206616⟩, step206617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206618 : Forces 13 101 12 [1,3,0,0,6,8,10,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step206619 : Forces 13 101 12 [1,3,11,0,6,8,10,9,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step298043 : Forces 13 101 13 [1,3,0,11,6,8,10,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298044 : Forces 13 101 13 [1,3,12,11,6,8,10,9,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step374592 : Forces 13 101 14 [1,3,0,11,6,8,10,9,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374593 : Forces 13 101 14 [1,3,13,11,6,8,10,9,12,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step374594 : Forces 13 101 14 [1,3,0,11,6,8,10,9,12,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step298045 : Forces 13 101 13 [1,3,0,11,6,8,10,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step374592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298046 : Forces 13 101 13 [1,3,0,11,6,8,10,9,0,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206620 : Forces 13 101 12 [1,3,0,11,6,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step298043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298045⟩, step298046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298047 : Forces 13 101 13 [1,3,0,0,6,8,10,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step374595 : Forces 13 101 14 [1,3,12,0,6,8,10,9,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step374596 : Forces 13 101 14 [1,3,12,13,6,8,10,9,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step374597 : Forces 13 101 14 [1,3,12,0,6,8,10,9,11,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step298048 : Forces 13 101 13 [1,3,12,0,6,8,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step374595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298049 : Forces 13 101 13 [1,3,0,12,6,8,10,9,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step298050 : Forces 13 101 13 [1,3,0,0,6,8,10,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206621 : Forces 13 101 12 [1,3,0,0,6,8,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step298047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298048⟩, step298049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206622 : Forces 13 101 12 [1,3,0,0,6,8,10,9,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step131539 : Forces 13 101 11 [1,3,0,0,6,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step206618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206619⟩, step206620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206621⟩, step206622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206623 : Forces 13 101 12 [1,3,0,0,6,8,0,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step206624 : Forces 13 101 12 [1,3,11,0,6,8,0,9,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step298051 : Forces 13 101 13 [1,3,0,11,6,8,0,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298052 : Forces 13 101 13 [1,3,12,11,6,8,0,9,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step374598 : Forces 13 101 14 [1,3,0,11,6,8,12,9,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374599 : Forces 13 101 14 [1,3,13,11,6,8,12,9,10,0,5,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step374600 : Forces 13 101 14 [1,3,0,11,6,8,12,9,10,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step298053 : Forces 13 101 13 [1,3,0,11,6,8,12,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step374598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298054 : Forces 13 101 13 [1,3,0,11,6,8,0,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206625 : Forces 13 101 12 [1,3,0,11,6,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step298051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298053⟩, True.intro⟩, True.intro⟩, step298054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206626 : Forces 13 101 12 [1,3,0,0,6,8,11,9,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step298055 : Forces 13 101 13 [1,3,0,0,6,8,0,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step298056 : Forces 13 101 13 [1,3,12,0,6,8,0,9,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298057 : Forces 13 101 13 [1,3,0,12,6,8,0,9,10,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step298058 : Forces 13 101 13 [1,3,0,0,6,8,12,9,10,11,5,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step206627 : Forces 13 101 12 [1,3,0,0,6,8,0,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step298055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298056⟩, step298057⟩, True.intro⟩, True.intro⟩, step298058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131540 : Forces 13 101 11 [1,3,0,0,6,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step206623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206624⟩, step206625⟩, True.intro⟩, True.intro⟩, step206626⟩, True.intro⟩, True.intro⟩, step206627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206628 : Forces 13 101 12 [1,3,0,0,6,8,0,9,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step206629 : Forces 13 101 12 [1,3,11,0,6,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step206630 : Forces 13 101 12 [1,3,0,11,6,8,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step298059 : Forces 13 101 13 [1,3,0,0,6,8,11,9,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step298060 : Forces 13 101 13 [1,3,12,0,6,8,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step374601 : Forces 13 101 14 [1,3,0,12,6,8,11,9,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374602 : Forces 13 101 14 [1,3,13,12,6,8,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374603 : Forces 13 101 14 [1,3,0,12,6,8,11,9,13,10,5,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step298061 : Forces 13 101 13 [1,3,0,12,6,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step374601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374604 : Forces 13 101 14 [1,3,0,0,6,8,11,9,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step374605 : Forces 13 101 14 [1,3,13,0,6,8,11,9,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374606 : Forces 13 101 14 [1,3,0,13,6,8,11,9,12,10,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step298062 : Forces 13 101 13 [1,3,0,0,6,8,11,9,12,10,5,2] [] Required := by
  refine splitGap ?_ step374604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374605⟩, step374606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206631 : Forces 13 101 12 [1,3,0,0,6,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step298059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298060⟩, step298061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298063 : Forces 13 101 13 [1,3,0,0,6,8,0,9,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step298064 : Forces 13 101 13 [1,3,12,0,6,8,0,9,11,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step298065 : Forces 13 101 13 [1,3,0,12,6,8,0,9,11,10,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step298066 : Forces 13 101 13 [1,3,0,0,6,8,12,9,11,10,5,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step206632 : Forces 13 101 12 [1,3,0,0,6,8,0,9,11,10,5,2] [] Required := by
  refine splitGap ?_ step298063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298064⟩, step298065⟩, True.intro⟩, True.intro⟩, step298066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131541 : Forces 13 101 11 [1,3,0,0,6,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step206628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206629⟩, step206630⟩, True.intro⟩, True.intro⟩, step206631⟩, True.intro⟩, step206632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72513 : Forces 13 101 10 [1,3,0,0,6,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step131536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131537⟩, step131538⟩, True.intro⟩, True.intro⟩, step131539⟩, True.intro⟩, step131540⟩, step131541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131542 : Forces 13 101 11 [1,3,0,0,6,8,0,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step131543 : Forces 13 101 11 [1,3,10,0,6,8,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step206633 : Forces 13 101 12 [1,3,0,10,6,8,0,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step206634 : Forces 13 101 12 [1,3,11,10,6,8,0,0,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step298067 : Forces 13 101 13 [1,3,0,10,6,8,11,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298068 : Forces 13 101 13 [1,3,12,10,6,8,11,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step374607 : Forces 13 101 14 [1,3,0,10,6,8,11,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374608 : Forces 13 101 14 [1,3,13,10,6,8,11,12,9,0,5,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step437605 : Forces 13 101 16 [1,3,0,10,6,8,11,12,9,13,5,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step437606 : Forces 13 101 16 [1,3,15,10,6,8,11,12,9,13,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step416814 : Forces 13 101 15 [1,3,0,10,6,8,11,12,9,13,5,2] [] Required := by
  refine splitGap ?_ step437605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374609 : Forces 13 101 14 [1,3,0,10,6,8,11,12,9,13,5,2] [] Required := by
  refine advance 4 6 ?_ step416814
  decide +kernel

theorem step298069 : Forces 13 101 13 [1,3,0,10,6,8,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step374607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298070 : Forces 13 101 13 [1,3,0,10,6,8,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206635 : Forces 13 101 12 [1,3,0,10,6,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step298067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298069⟩, True.intro⟩, step298070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298071 : Forces 13 101 13 [1,3,0,10,6,8,0,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298072 : Forces 13 101 13 [1,3,12,10,6,8,0,11,9,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step298073 : Forces 13 101 13 [1,3,0,10,6,8,12,11,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step374610 : Forces 13 101 14 [1,3,0,10,6,8,0,11,9,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374611 : Forces 13 101 14 [1,3,13,10,6,8,0,11,9,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374612 : Forces 13 101 14 [1,3,0,10,6,8,13,11,9,12,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step298074 : Forces 13 101 13 [1,3,0,10,6,8,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step374610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206636 : Forces 13 101 12 [1,3,0,10,6,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step298071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298073⟩, True.intro⟩, True.intro⟩, step298074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206637 : Forces 13 101 12 [1,3,0,10,6,8,0,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131544 : Forces 13 101 11 [1,3,0,10,6,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step206633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206635⟩, step206636⟩, True.intro⟩, step206637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206638 : Forces 13 101 12 [1,3,0,0,6,8,10,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step206639 : Forces 13 101 12 [1,3,11,0,6,8,10,0,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step298075 : Forces 13 101 13 [1,3,0,11,6,8,10,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298076 : Forces 13 101 13 [1,3,12,11,6,8,10,0,9,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step374613 : Forces 13 101 14 [1,3,0,11,6,8,10,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374614 : Forces 13 101 14 [1,3,13,11,6,8,10,12,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step374615 : Forces 13 101 14 [1,3,0,11,6,8,10,12,9,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step298077 : Forces 13 101 13 [1,3,0,11,6,8,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step374613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298078 : Forces 13 101 13 [1,3,0,11,6,8,10,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step206640 : Forces 13 101 12 [1,3,0,11,6,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step298075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298077⟩, True.intro⟩, step298078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298079 : Forces 13 101 13 [1,3,0,0,6,8,10,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step374616 : Forces 13 101 14 [1,3,12,0,6,8,10,11,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step374617 : Forces 13 101 14 [1,3,12,13,6,8,10,11,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step374618 : Forces 13 101 14 [1,3,12,0,6,8,10,11,9,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step298080 : Forces 13 101 13 [1,3,12,0,6,8,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step374616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298081 : Forces 13 101 13 [1,3,0,12,6,8,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step298082 : Forces 13 101 13 [1,3,0,0,6,8,10,11,9,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206641 : Forces 13 101 12 [1,3,0,0,6,8,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step298079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298080⟩, step298081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206642 : Forces 13 101 12 [1,3,0,0,6,8,10,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step131545 : Forces 13 101 11 [1,3,0,0,6,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step206638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206639⟩, step206640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206641⟩, True.intro⟩, step206642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206643 : Forces 13 101 12 [1,3,0,0,6,8,0,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step206644 : Forces 13 101 12 [1,3,11,0,6,8,0,10,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step298083 : Forces 13 101 13 [1,3,0,11,6,8,0,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298084 : Forces 13 101 13 [1,3,12,11,6,8,0,10,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step374619 : Forces 13 101 14 [1,3,0,11,6,8,12,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374620 : Forces 13 101 14 [1,3,13,11,6,8,12,10,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step374621 : Forces 13 101 14 [1,3,0,11,6,8,12,10,9,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step298085 : Forces 13 101 13 [1,3,0,11,6,8,12,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step374619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298086 : Forces 13 101 13 [1,3,0,11,6,8,0,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206645 : Forces 13 101 12 [1,3,0,11,6,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step298083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298085⟩, True.intro⟩, True.intro⟩, step298086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206646 : Forces 13 101 12 [1,3,0,0,6,8,11,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step298087 : Forces 13 101 13 [1,3,0,0,6,8,0,10,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step298088 : Forces 13 101 13 [1,3,12,0,6,8,0,10,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298089 : Forces 13 101 13 [1,3,0,12,6,8,0,10,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step298090 : Forces 13 101 13 [1,3,0,0,6,8,12,10,9,11,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step206647 : Forces 13 101 12 [1,3,0,0,6,8,0,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step298087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298088⟩, step298089⟩, True.intro⟩, True.intro⟩, step298090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131546 : Forces 13 101 11 [1,3,0,0,6,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step206643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206644⟩, step206645⟩, True.intro⟩, True.intro⟩, step206646⟩, True.intro⟩, True.intro⟩, step206647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206648 : Forces 13 101 12 [1,3,0,0,6,8,0,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step206649 : Forces 13 101 12 [1,3,11,0,6,8,0,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step206650 : Forces 13 101 12 [1,3,0,11,6,8,0,0,9,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step206651 : Forces 13 101 12 [1,3,0,0,6,8,11,0,9,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step298091 : Forces 13 101 13 [1,3,0,0,6,8,0,11,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step298092 : Forces 13 101 13 [1,3,12,0,6,8,0,11,9,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step298093 : Forces 13 101 13 [1,3,0,12,6,8,0,11,9,10,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step298094 : Forces 13 101 13 [1,3,0,0,6,8,12,11,9,10,5,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step206652 : Forces 13 101 12 [1,3,0,0,6,8,0,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step298091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298092⟩, step298093⟩, True.intro⟩, True.intro⟩, step298094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131547 : Forces 13 101 11 [1,3,0,0,6,8,0,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step206648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206649⟩, step206650⟩, True.intro⟩, True.intro⟩, step206651⟩, step206652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72514 : Forces 13 101 10 [1,3,0,0,6,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step131542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131543⟩, step131544⟩, True.intro⟩, True.intro⟩, step131545⟩, step131546⟩, True.intro⟩, step131547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72515 : Forces 13 101 10 [1,3,0,0,6,8,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step33643 : Forces 13 101 9 [1,3,0,0,6,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step72509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72510⟩, step72511⟩, True.intro⟩, True.intro⟩, step72512⟩, step72513⟩, step72514⟩, step72515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72516 : Forces 13 101 10 [1,3,0,0,6,0,8,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step131548 : Forces 13 101 11 [1,3,9,0,6,0,8,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step131549 : Forces 13 101 11 [1,3,9,10,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step131550 : Forces 13 101 11 [1,3,9,0,6,10,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step206653 : Forces 13 101 12 [1,3,9,0,6,0,8,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step206654 : Forces 13 101 12 [1,3,9,11,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 5 [(1,p 0xcaa4a50252722398a),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step416815 : Forces 13 101 15 [1,3,9,0,6,11,8,10,0,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step416816 : Forces 13 101 15 [1,3,9,14,6,11,8,10,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step437607 : Forces 13 101 16 [1,3,9,0,6,11,8,10,14,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437608 : Forces 13 101 16 [1,3,9,15,6,11,8,10,14,0,5,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step437609 : Forces 13 101 16 [1,3,9,0,6,11,8,10,14,15,5,2] [] Required := by
  refine collision 5 8 8 10 29 ?_
  decide +kernel

theorem step416817 : Forces 13 101 15 [1,3,9,0,6,11,8,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step437607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416818 : Forces 13 101 15 [1,3,9,0,6,11,8,10,0,14,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step374622 : Forces 13 101 14 [1,3,9,0,6,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step416815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416817⟩, step416818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298095 : Forces 13 101 13 [1,3,9,0,6,11,8,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step374622
  decide +kernel

theorem step206655 : Forces 13 101 12 [1,3,9,0,6,11,8,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step298095
  decide +kernel

theorem step416819 : Forces 13 101 15 [1,3,9,0,6,0,8,10,11,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step416820 : Forces 13 101 15 [1,3,9,14,6,0,8,10,11,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step437610 : Forces 13 101 16 [1,3,9,0,6,14,8,10,11,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437611 : Forces 13 101 16 [1,3,9,15,6,14,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step437612 : Forces 13 101 16 [1,3,9,0,6,14,8,10,11,15,5,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step416821 : Forces 13 101 15 [1,3,9,0,6,14,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step437610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416822 : Forces 13 101 15 [1,3,9,0,6,0,8,10,11,14,5,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step374623 : Forces 13 101 14 [1,3,9,0,6,0,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step416819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416820⟩, True.intro⟩, step416821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298096 : Forces 13 101 13 [1,3,9,0,6,0,8,10,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step374623
  decide +kernel

theorem step206656 : Forces 13 101 12 [1,3,9,0,6,0,8,10,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step298096
  decide +kernel

theorem step206657 : Forces 13 101 12 [1,3,9,0,6,0,8,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131551 : Forces 13 101 11 [1,3,9,0,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step206653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step206654⟩, True.intro⟩, step206655⟩, True.intro⟩, True.intro⟩, step206656⟩, step206657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206658 : Forces 13 101 12 [1,3,9,0,6,0,8,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step206659 : Forces 13 101 12 [1,3,9,11,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step416823 : Forces 13 101 15 [1,3,9,0,6,11,8,0,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437613 : Forces 13 101 16 [1,3,9,14,6,11,8,0,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437614 : Forces 13 101 16 [1,3,9,14,6,11,8,15,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step437615 : Forces 13 101 16 [1,3,9,14,6,11,8,0,10,15,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step416824 : Forces 13 101 15 [1,3,9,14,6,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step437613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437614⟩, True.intro⟩, step437615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437616 : Forces 13 101 16 [1,3,9,0,6,11,8,14,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437617 : Forces 13 101 16 [1,3,9,15,6,11,8,14,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step437618 : Forces 13 101 16 [1,3,9,0,6,11,8,14,10,15,5,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step416825 : Forces 13 101 15 [1,3,9,0,6,11,8,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step437616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416826 : Forces 13 101 15 [1,3,9,0,6,11,8,0,10,14,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step374624 : Forces 13 101 14 [1,3,9,0,6,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step416823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416825⟩, True.intro⟩, step416826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298097 : Forces 13 101 13 [1,3,9,0,6,11,8,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step374624
  decide +kernel

theorem step206660 : Forces 13 101 12 [1,3,9,0,6,11,8,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step298097
  decide +kernel

theorem step416827 : Forces 13 101 15 [1,3,9,0,6,0,8,11,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step416828 : Forces 13 101 15 [1,3,9,14,6,0,8,11,10,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step437619 : Forces 13 101 16 [1,3,9,0,6,14,8,11,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437620 : Forces 13 101 16 [1,3,9,15,6,14,8,11,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step437621 : Forces 13 101 16 [1,3,9,0,6,14,8,11,10,15,5,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step416829 : Forces 13 101 15 [1,3,9,0,6,14,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step437619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416830 : Forces 13 101 15 [1,3,9,0,6,0,8,11,10,14,5,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step374625 : Forces 13 101 14 [1,3,9,0,6,0,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step416827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416828⟩, True.intro⟩, step416829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298098 : Forces 13 101 13 [1,3,9,0,6,0,8,11,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step374625
  decide +kernel

theorem step206661 : Forces 13 101 12 [1,3,9,0,6,0,8,11,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step298098
  decide +kernel

theorem step206662 : Forces 13 101 12 [1,3,9,0,6,0,8,0,10,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1084063182108)] ?_
  decide +kernel

theorem step131552 : Forces 13 101 11 [1,3,9,0,6,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step206658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step206659⟩, True.intro⟩, step206660⟩, True.intro⟩, step206661⟩, True.intro⟩, step206662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131553 : Forces 13 101 11 [1,3,9,0,6,0,8,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x99084063182108)] ?_
  decide +kernel

theorem step72517 : Forces 13 101 10 [1,3,9,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131549⟩, True.intro⟩, step131550⟩, True.intro⟩, step131551⟩, step131552⟩, step131553⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
