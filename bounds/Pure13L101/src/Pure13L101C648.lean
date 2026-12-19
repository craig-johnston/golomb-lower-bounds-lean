import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step64660 : Forces 13 101 10 [1,7,0,4,0,6,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step64661 : Forces 13 101 10 [1,7,9,4,0,6,0,0,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step119121 : Forces 13 101 11 [1,7,0,4,9,6,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step119122 : Forces 13 101 11 [1,7,10,4,9,6,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step189362 : Forces 13 101 12 [1,7,0,4,9,6,10,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step189363 : Forces 13 101 12 [1,7,11,4,9,6,10,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step276981 : Forces 13 101 13 [1,7,0,4,9,6,10,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step276982 : Forces 13 101 13 [1,7,12,4,9,6,10,11,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step410567 : Forces 13 101 15 [1,7,0,4,9,6,10,11,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410568 : Forces 13 101 15 [1,7,14,4,9,6,10,11,12,0,2,3] [] Required := by
  refine collision 2 6 6 9 33 ?_
  decide +kernel

theorem step410569 : Forces 13 101 15 [1,7,0,4,9,6,10,11,12,14,2,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step361991 : Forces 13 101 14 [1,7,0,4,9,6,10,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step410567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276983 : Forces 13 101 13 [1,7,0,4,9,6,10,11,12,0,2,3] [] Required := by
  refine advance 3 5 ?_ step361991
  decide +kernel

theorem step276984 : Forces 13 101 13 [1,7,0,4,9,6,10,11,0,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x6494a04a4e34518828c2),(4,p 0x4a52)] ?_
  decide +kernel

theorem step189364 : Forces 13 101 12 [1,7,0,4,9,6,10,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step276981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276983⟩, step276984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276985 : Forces 13 101 13 [1,7,0,4,9,6,10,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276986 : Forces 13 101 13 [1,7,12,4,9,6,10,0,11,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step410570 : Forces 13 101 15 [1,7,0,4,9,6,10,12,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410571 : Forces 13 101 15 [1,7,14,4,9,6,10,12,11,0,2,3] [] Required := by
  refine collision 2 6 6 9 33 ?_
  decide +kernel

theorem step410572 : Forces 13 101 15 [1,7,0,4,9,6,10,12,11,14,2,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step361992 : Forces 13 101 14 [1,7,0,4,9,6,10,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step410570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276987 : Forces 13 101 13 [1,7,0,4,9,6,10,12,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step361992
  decide +kernel

theorem step276988 : Forces 13 101 13 [1,7,0,4,9,6,10,0,11,12,2,3] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step189365 : Forces 13 101 12 [1,7,0,4,9,6,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step276985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276987⟩, True.intro⟩, step276988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189366 : Forces 13 101 12 [1,7,0,4,9,6,10,0,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step119123 : Forces 13 101 11 [1,7,0,4,9,6,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step189362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189364⟩, step189365⟩, step189366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189367 : Forces 13 101 12 [1,7,0,4,9,6,0,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step189368 : Forces 13 101 12 [1,7,11,4,9,6,0,10,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step276989 : Forces 13 101 13 [1,7,0,4,9,6,11,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step276990 : Forces 13 101 13 [1,7,12,4,9,6,11,10,0,0,2,3] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step410573 : Forces 13 101 15 [1,7,0,4,9,6,11,10,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410574 : Forces 13 101 15 [1,7,14,4,9,6,11,10,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step410575 : Forces 13 101 15 [1,7,0,4,9,6,11,10,12,14,2,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step361993 : Forces 13 101 14 [1,7,0,4,9,6,11,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step410573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276991 : Forces 13 101 13 [1,7,0,4,9,6,11,10,12,0,2,3] [] Required := by
  refine advance 3 5 ?_ step361993
  decide +kernel

theorem step276992 : Forces 13 101 13 [1,7,0,4,9,6,11,10,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189369 : Forces 13 101 12 [1,7,0,4,9,6,11,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step276989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276991⟩, step276992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276993 : Forces 13 101 13 [1,7,0,4,9,6,0,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step276994 : Forces 13 101 13 [1,7,12,4,9,6,0,10,11,0,2,3] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step410576 : Forces 13 101 15 [1,7,0,4,9,6,12,10,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410577 : Forces 13 101 15 [1,7,14,4,9,6,12,10,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step410578 : Forces 13 101 15 [1,7,0,4,9,6,12,10,11,14,2,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step361994 : Forces 13 101 14 [1,7,0,4,9,6,12,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step410576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276995 : Forces 13 101 13 [1,7,0,4,9,6,12,10,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step361994
  decide +kernel

theorem step445545 : Forces 13 101 17 [1,7,0,4,9,6,0,10,11,12,2,3] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step445546 : Forces 13 101 17 [1,7,16,4,9,6,0,10,11,12,2,3] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step445547 : Forces 13 101 17 [1,7,0,4,9,6,16,10,11,12,2,3] [] Required := by
  refine collision 3 7 7 11 35 ?_
  decide +kernel

theorem step435117 : Forces 13 101 16 [1,7,0,4,9,6,0,10,11,12,2,3] [] Required := by
  refine splitGap ?_ step445545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410579 : Forces 13 101 15 [1,7,0,4,9,6,0,10,11,12,2,3] [] Required := by
  refine advance 4 6 ?_ step435117
  decide +kernel

theorem step361995 : Forces 13 101 14 [1,7,0,4,9,6,0,10,11,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410579
  decide +kernel

theorem step276996 : Forces 13 101 13 [1,7,0,4,9,6,0,10,11,12,2,3] [] Required := by
  refine advance 3 5 ?_ step361995
  decide +kernel

theorem step189370 : Forces 13 101 12 [1,7,0,4,9,6,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step276993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276995⟩, True.intro⟩, True.intro⟩, step276996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189371 : Forces 13 101 12 [1,7,0,4,9,6,0,10,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119124 : Forces 13 101 11 [1,7,0,4,9,6,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step189367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189369⟩, True.intro⟩, step189370⟩, step189371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189372 : Forces 13 101 12 [1,7,0,4,9,6,0,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step189373 : Forces 13 101 12 [1,7,11,4,9,6,0,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step276997 : Forces 13 101 13 [1,7,0,4,9,6,11,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276998 : Forces 13 101 13 [1,7,12,4,9,6,11,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step410580 : Forces 13 101 15 [1,7,0,4,9,6,11,12,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410581 : Forces 13 101 15 [1,7,14,4,9,6,11,12,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step410582 : Forces 13 101 15 [1,7,0,4,9,6,11,12,10,14,2,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step361996 : Forces 13 101 14 [1,7,0,4,9,6,11,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step410580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276999 : Forces 13 101 13 [1,7,0,4,9,6,11,12,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step361996
  decide +kernel

theorem step277000 : Forces 13 101 13 [1,7,0,4,9,6,11,0,10,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189374 : Forces 13 101 12 [1,7,0,4,9,6,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step276997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276999⟩, True.intro⟩, step277000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277001 : Forces 13 101 13 [1,7,0,4,9,6,0,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step277002 : Forces 13 101 13 [1,7,12,4,9,6,0,11,10,0,2,3] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step410583 : Forces 13 101 15 [1,7,0,4,9,6,12,11,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410584 : Forces 13 101 15 [1,7,14,4,9,6,12,11,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step410585 : Forces 13 101 15 [1,7,0,4,9,6,12,11,10,14,2,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step361997 : Forces 13 101 14 [1,7,0,4,9,6,12,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step410583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277003 : Forces 13 101 13 [1,7,0,4,9,6,12,11,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step361997
  decide +kernel

theorem step445548 : Forces 13 101 17 [1,7,0,4,9,6,0,11,10,12,2,3] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step445549 : Forces 13 101 17 [1,7,16,4,9,6,0,11,10,12,2,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step445550 : Forces 13 101 17 [1,7,0,4,9,6,16,11,10,12,2,3] [] Required := by
  refine collision 6 8 8 12 27 ?_
  decide +kernel

theorem step435118 : Forces 13 101 16 [1,7,0,4,9,6,0,11,10,12,2,3] [] Required := by
  refine splitGap ?_ step445548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410586 : Forces 13 101 15 [1,7,0,4,9,6,0,11,10,12,2,3] [] Required := by
  refine advance 4 6 ?_ step435118
  decide +kernel

theorem step361998 : Forces 13 101 14 [1,7,0,4,9,6,0,11,10,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410586
  decide +kernel

theorem step277004 : Forces 13 101 13 [1,7,0,4,9,6,0,11,10,12,2,3] [] Required := by
  refine advance 3 5 ?_ step361998
  decide +kernel

theorem step189375 : Forces 13 101 12 [1,7,0,4,9,6,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step277001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277003⟩, True.intro⟩, True.intro⟩, step277004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189376 : Forces 13 101 12 [1,7,0,4,9,6,0,0,10,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119125 : Forces 13 101 11 [1,7,0,4,9,6,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step189372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189374⟩, step189375⟩, True.intro⟩, step189376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119126 : Forces 13 101 11 [1,7,0,4,9,6,0,0,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step64662 : Forces 13 101 10 [1,7,0,4,9,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119123⟩, step119124⟩, step119125⟩, step119126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119127 : Forces 13 101 11 [1,7,0,4,0,6,9,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step119128 : Forces 13 101 11 [1,7,10,4,0,6,9,0,0,0,2,3] [] Required := by
  refine priced 4 [(1,p 0x32aa6420e21061a3148)] ?_
  decide +kernel

theorem step189377 : Forces 13 101 12 [1,7,0,4,10,6,9,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step189378 : Forces 13 101 12 [1,7,11,4,10,6,9,0,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step189379 : Forces 13 101 12 [1,7,0,4,10,6,9,11,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step277005 : Forces 13 101 13 [1,7,0,4,10,6,9,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277006 : Forces 13 101 13 [1,7,12,4,10,6,9,0,11,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step361999 : Forces 13 101 14 [1,7,0,4,10,6,9,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362000 : Forces 13 101 14 [1,7,13,4,10,6,9,12,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step362001 : Forces 13 101 14 [1,7,0,4,10,6,9,12,11,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step277007 : Forces 13 101 13 [1,7,0,4,10,6,9,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step361999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277008 : Forces 13 101 13 [1,7,0,4,10,6,9,0,11,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189380 : Forces 13 101 12 [1,7,0,4,10,6,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step277005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277007⟩, True.intro⟩, step277008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189381 : Forces 13 101 12 [1,7,0,4,10,6,9,0,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step119129 : Forces 13 101 11 [1,7,0,4,10,6,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step189377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189379⟩, step189380⟩, step189381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189382 : Forces 13 101 12 [1,7,0,4,0,6,9,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189383 : Forces 13 101 12 [1,7,11,4,0,6,9,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step189384 : Forces 13 101 12 [1,7,0,4,11,6,9,10,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step277009 : Forces 13 101 13 [1,7,0,4,0,6,9,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277010 : Forces 13 101 13 [1,7,12,4,0,6,9,10,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step362002 : Forces 13 101 14 [1,7,0,4,12,6,9,10,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362003 : Forces 13 101 14 [1,7,13,4,12,6,9,10,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step362004 : Forces 13 101 14 [1,7,0,4,12,6,9,10,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step277011 : Forces 13 101 13 [1,7,0,4,12,6,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step362002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277012 : Forces 13 101 13 [1,7,0,4,0,6,9,10,11,12,2,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step189385 : Forces 13 101 12 [1,7,0,4,0,6,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step277009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277010⟩, True.intro⟩, step277011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277013 : Forces 13 101 13 [1,7,0,4,0,6,9,10,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step277014 : Forces 13 101 13 [1,7,12,4,0,6,9,10,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step277015 : Forces 13 101 13 [1,7,0,4,12,6,9,10,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step277016 : Forces 13 101 13 [1,7,0,4,0,6,9,10,12,11,2,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step189386 : Forces 13 101 12 [1,7,0,4,0,6,9,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step277013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277014⟩, True.intro⟩, step277015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119130 : Forces 13 101 11 [1,7,0,4,0,6,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step189382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189383⟩, True.intro⟩, step189384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189385⟩, step189386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189387 : Forces 13 101 12 [1,7,0,4,0,6,9,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step189388 : Forces 13 101 12 [1,7,11,4,0,6,9,0,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step189389 : Forces 13 101 12 [1,7,0,4,11,6,9,0,10,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step277017 : Forces 13 101 13 [1,7,0,4,0,6,9,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277018 : Forces 13 101 13 [1,7,12,4,0,6,9,11,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step362005 : Forces 13 101 14 [1,7,0,4,12,6,9,11,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362006 : Forces 13 101 14 [1,7,13,4,12,6,9,11,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step362007 : Forces 13 101 14 [1,7,0,4,12,6,9,11,10,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step277019 : Forces 13 101 13 [1,7,0,4,12,6,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step362005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362008 : Forces 13 101 14 [1,7,0,4,0,6,9,11,10,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step362009 : Forces 13 101 14 [1,7,13,4,0,6,9,11,10,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step362010 : Forces 13 101 14 [1,7,0,4,13,6,9,11,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step277020 : Forces 13 101 13 [1,7,0,4,0,6,9,11,10,12,2,3] [] Required := by
  refine splitGap ?_ step362008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362009⟩, True.intro⟩, step362010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189390 : Forces 13 101 12 [1,7,0,4,0,6,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step277017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277018⟩, True.intro⟩, step277019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277021 : Forces 13 101 13 [1,7,0,4,0,6,9,0,10,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step277022 : Forces 13 101 13 [1,7,12,4,0,6,9,0,10,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step277023 : Forces 13 101 13 [1,7,0,4,12,6,9,0,10,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step277024 : Forces 13 101 13 [1,7,0,4,0,6,9,12,10,11,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step189391 : Forces 13 101 12 [1,7,0,4,0,6,9,0,10,11,2,3] [] Required := by
  refine splitGap ?_ step277021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277022⟩, True.intro⟩, step277023⟩, True.intro⟩, True.intro⟩, step277024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119131 : Forces 13 101 11 [1,7,0,4,0,6,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step189387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189388⟩, True.intro⟩, step189389⟩, True.intro⟩, True.intro⟩, step189390⟩, True.intro⟩, step189391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119132 : Forces 13 101 11 [1,7,0,4,0,6,9,0,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64663 : Forces 13 101 10 [1,7,0,4,0,6,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119128⟩, True.intro⟩, step119129⟩, True.intro⟩, True.intro⟩, step119130⟩, step119131⟩, step119132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119133 : Forces 13 101 11 [1,7,0,4,0,6,0,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step119134 : Forces 13 101 11 [1,7,10,4,0,6,0,9,0,0,2,3] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step189392 : Forces 13 101 12 [1,7,0,4,10,6,0,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step189393 : Forces 13 101 12 [1,7,11,4,10,6,0,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step189394 : Forces 13 101 12 [1,7,0,4,10,6,11,9,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step189395 : Forces 13 101 12 [1,7,0,4,10,6,0,9,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step189396 : Forces 13 101 12 [1,7,0,4,10,6,0,9,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step119135 : Forces 13 101 11 [1,7,0,4,10,6,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step189392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189394⟩, True.intro⟩, step189395⟩, step189396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189397 : Forces 13 101 12 [1,7,0,4,0,6,10,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189398 : Forces 13 101 12 [1,7,11,4,0,6,10,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step277025 : Forces 13 101 13 [1,7,0,4,11,6,10,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277026 : Forces 13 101 13 [1,7,12,4,11,6,10,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step277027 : Forces 13 101 13 [1,7,0,4,11,6,10,9,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step277028 : Forces 13 101 13 [1,7,0,4,11,6,10,9,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step189399 : Forces 13 101 12 [1,7,0,4,11,6,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step277025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277027⟩, step277028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277029 : Forces 13 101 13 [1,7,0,4,0,6,10,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277030 : Forces 13 101 13 [1,7,12,4,0,6,10,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step277031 : Forces 13 101 13 [1,7,0,4,12,6,10,9,11,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step277032 : Forces 13 101 13 [1,7,0,4,0,6,10,9,11,12,2,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step189400 : Forces 13 101 12 [1,7,0,4,0,6,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step277029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277030⟩, True.intro⟩, step277031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189401 : Forces 13 101 12 [1,7,0,4,0,6,10,9,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step119136 : Forces 13 101 11 [1,7,0,4,0,6,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step189397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189398⟩, True.intro⟩, step189399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189400⟩, step189401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189402 : Forces 13 101 12 [1,7,0,4,0,6,0,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189403 : Forces 13 101 12 [1,7,11,4,0,6,0,9,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step277033 : Forces 13 101 13 [1,7,0,4,11,6,0,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step277034 : Forces 13 101 13 [1,7,12,4,11,6,0,9,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step277035 : Forces 13 101 13 [1,7,0,4,11,6,12,9,10,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step277036 : Forces 13 101 13 [1,7,0,4,11,6,0,9,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step189404 : Forces 13 101 12 [1,7,0,4,11,6,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step277033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277035⟩, True.intro⟩, True.intro⟩, step277036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277037 : Forces 13 101 13 [1,7,0,4,0,6,11,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277038 : Forces 13 101 13 [1,7,12,4,0,6,11,9,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step362011 : Forces 13 101 14 [1,7,0,4,12,6,11,9,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362012 : Forces 13 101 14 [1,7,13,4,12,6,11,9,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step362013 : Forces 13 101 14 [1,7,0,4,12,6,11,9,10,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step277039 : Forces 13 101 13 [1,7,0,4,12,6,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step362011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277040 : Forces 13 101 13 [1,7,0,4,0,6,11,9,10,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189405 : Forces 13 101 12 [1,7,0,4,0,6,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step277037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277038⟩, True.intro⟩, step277039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277041 : Forces 13 101 13 [1,7,0,4,0,6,0,9,10,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step277042 : Forces 13 101 13 [1,7,12,4,0,6,0,9,10,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step277043 : Forces 13 101 13 [1,7,0,4,12,6,0,9,10,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step277044 : Forces 13 101 13 [1,7,0,4,0,6,12,9,10,11,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step189406 : Forces 13 101 12 [1,7,0,4,0,6,0,9,10,11,2,3] [] Required := by
  refine splitGap ?_ step277041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277042⟩, True.intro⟩, step277043⟩, True.intro⟩, step277044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119137 : Forces 13 101 11 [1,7,0,4,0,6,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step189402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189403⟩, True.intro⟩, step189404⟩, True.intro⟩, step189405⟩, True.intro⟩, True.intro⟩, step189406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189407 : Forces 13 101 12 [1,7,0,4,0,6,0,9,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189408 : Forces 13 101 12 [1,7,11,4,0,6,0,9,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189409 : Forces 13 101 12 [1,7,0,4,11,6,0,9,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step362014 : Forces 13 101 14 [1,7,0,4,0,6,11,9,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step362015 : Forces 13 101 14 [1,7,13,4,0,6,11,9,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step362016 : Forces 13 101 14 [1,7,0,4,13,6,11,9,0,10,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step410587 : Forces 13 101 15 [1,7,0,4,0,6,11,9,13,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step410588 : Forces 13 101 15 [1,7,14,4,0,6,11,9,13,10,2,3] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step410589 : Forces 13 101 15 [1,7,0,4,14,6,11,9,13,10,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step362017 : Forces 13 101 14 [1,7,0,4,0,6,11,9,13,10,2,3] [] Required := by
  refine splitGap ?_ step410587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410588⟩, True.intro⟩, step410589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277045 : Forces 13 101 13 [1,7,0,4,0,6,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step362014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362015⟩, True.intro⟩, step362016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189410 : Forces 13 101 12 [1,7,0,4,0,6,11,9,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step277045
  decide +kernel

theorem step362018 : Forces 13 101 14 [1,7,0,4,0,6,0,9,11,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step362019 : Forces 13 101 14 [1,7,13,4,0,6,0,9,11,10,2,3] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step362020 : Forces 13 101 14 [1,7,0,4,13,6,0,9,11,10,2,3] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step410590 : Forces 13 101 15 [1,7,0,4,0,6,13,9,11,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step410591 : Forces 13 101 15 [1,7,14,4,0,6,13,9,11,10,2,3] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step410592 : Forces 13 101 15 [1,7,0,4,14,6,13,9,11,10,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step362021 : Forces 13 101 14 [1,7,0,4,0,6,13,9,11,10,2,3] [] Required := by
  refine splitGap ?_ step410590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410591⟩, True.intro⟩, step410592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277046 : Forces 13 101 13 [1,7,0,4,0,6,0,9,11,10,2,3] [] Required := by
  refine splitGap ?_ step362018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362019⟩, True.intro⟩, step362020⟩, True.intro⟩, step362021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189411 : Forces 13 101 12 [1,7,0,4,0,6,0,9,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step277046
  decide +kernel

theorem step119138 : Forces 13 101 11 [1,7,0,4,0,6,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step189407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189408⟩, True.intro⟩, step189409⟩, True.intro⟩, step189410⟩, True.intro⟩, step189411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64664 : Forces 13 101 10 [1,7,0,4,0,6,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step119133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119134⟩, True.intro⟩, step119135⟩, True.intro⟩, step119136⟩, True.intro⟩, step119137⟩, step119138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119139 : Forces 13 101 11 [1,7,0,4,0,6,0,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189412 : Forces 13 101 12 [1,7,10,4,0,6,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step189413 : Forces 13 101 12 [1,7,10,4,11,6,0,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step189414 : Forces 13 101 12 [1,7,10,4,0,6,11,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step277047 : Forces 13 101 13 [1,7,10,4,0,6,0,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step277048 : Forces 13 101 13 [1,7,10,4,12,6,0,11,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step277049 : Forces 13 101 13 [1,7,10,4,0,6,12,11,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step277050 : Forces 13 101 13 [1,7,10,4,0,6,0,11,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step189415 : Forces 13 101 12 [1,7,10,4,0,6,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step277047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277048⟩, True.intro⟩, step277049⟩, True.intro⟩, True.intro⟩, step277050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189416 : Forces 13 101 12 [1,7,10,4,0,6,0,0,9,11,2,3] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step119140 : Forces 13 101 11 [1,7,10,4,0,6,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step189412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189413⟩, True.intro⟩, step189414⟩, step189415⟩, True.intro⟩, step189416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189417 : Forces 13 101 12 [1,7,0,4,10,6,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step189418 : Forces 13 101 12 [1,7,11,4,10,6,0,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step277051 : Forces 13 101 13 [1,7,0,4,10,6,11,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277052 : Forces 13 101 13 [1,7,12,4,10,6,11,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step362022 : Forces 13 101 14 [1,7,0,4,10,6,11,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362023 : Forces 13 101 14 [1,7,13,4,10,6,11,12,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step362024 : Forces 13 101 14 [1,7,0,4,10,6,11,12,9,13,2,3] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step277053 : Forces 13 101 13 [1,7,0,4,10,6,11,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step362022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277054 : Forces 13 101 13 [1,7,0,4,10,6,11,0,9,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189419 : Forces 13 101 12 [1,7,0,4,10,6,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step277051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277053⟩, True.intro⟩, step277054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189420 : Forces 13 101 12 [1,7,0,4,10,6,0,11,9,0,2,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step189421 : Forces 13 101 12 [1,7,0,4,10,6,0,0,9,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step119141 : Forces 13 101 11 [1,7,0,4,10,6,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step189417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189419⟩, step189420⟩, True.intro⟩, step189421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189422 : Forces 13 101 12 [1,7,0,4,0,6,10,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step277055 : Forces 13 101 13 [1,7,11,4,0,6,10,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step277056 : Forces 13 101 13 [1,7,11,4,12,6,10,0,9,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step277057 : Forces 13 101 13 [1,7,11,4,0,6,10,12,9,0,2,3] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step277058 : Forces 13 101 13 [1,7,11,4,0,6,10,0,9,12,2,3] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step189423 : Forces 13 101 12 [1,7,11,4,0,6,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step277055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277056⟩, True.intro⟩, True.intro⟩, step277057⟩, True.intro⟩, step277058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277059 : Forces 13 101 13 [1,7,0,4,11,6,10,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277060 : Forces 13 101 13 [1,7,12,4,11,6,10,0,9,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step277061 : Forces 13 101 13 [1,7,0,4,11,6,10,12,9,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step277062 : Forces 13 101 13 [1,7,0,4,11,6,10,0,9,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step189424 : Forces 13 101 12 [1,7,0,4,11,6,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step277059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277061⟩, True.intro⟩, step277062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277063 : Forces 13 101 13 [1,7,0,4,0,6,10,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277064 : Forces 13 101 13 [1,7,12,4,0,6,10,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step277065 : Forces 13 101 13 [1,7,0,4,12,6,10,11,9,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step277066 : Forces 13 101 13 [1,7,0,4,0,6,10,11,9,12,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step189425 : Forces 13 101 12 [1,7,0,4,0,6,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step277063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277064⟩, True.intro⟩, step277065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189426 : Forces 13 101 12 [1,7,0,4,0,6,10,0,9,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step119142 : Forces 13 101 11 [1,7,0,4,0,6,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step189422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189423⟩, True.intro⟩, step189424⟩, True.intro⟩, True.intro⟩, step189425⟩, True.intro⟩, step189426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189427 : Forces 13 101 12 [1,7,0,4,0,6,0,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189428 : Forces 13 101 12 [1,7,11,4,0,6,0,10,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step277067 : Forces 13 101 13 [1,7,0,4,11,6,0,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step277068 : Forces 13 101 13 [1,7,12,4,11,6,0,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step362025 : Forces 13 101 14 [1,7,0,4,11,6,12,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362026 : Forces 13 101 14 [1,7,13,4,11,6,12,10,9,0,2,3] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step362027 : Forces 13 101 14 [1,7,0,4,11,6,12,10,9,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277069 : Forces 13 101 13 [1,7,0,4,11,6,12,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step362025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277070 : Forces 13 101 13 [1,7,0,4,11,6,0,10,9,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step189429 : Forces 13 101 12 [1,7,0,4,11,6,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step277067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277069⟩, True.intro⟩, True.intro⟩, step277070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277071 : Forces 13 101 13 [1,7,0,4,0,6,11,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277072 : Forces 13 101 13 [1,7,12,4,0,6,11,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step362028 : Forces 13 101 14 [1,7,0,4,12,6,11,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362029 : Forces 13 101 14 [1,7,13,4,12,6,11,10,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step362030 : Forces 13 101 14 [1,7,0,4,12,6,11,10,9,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step277073 : Forces 13 101 13 [1,7,0,4,12,6,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step362028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277074 : Forces 13 101 13 [1,7,0,4,0,6,11,10,9,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189430 : Forces 13 101 12 [1,7,0,4,0,6,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step277071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277072⟩, True.intro⟩, step277073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189431 : Forces 13 101 12 [1,7,0,4,0,6,0,10,9,11,2,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step119143 : Forces 13 101 11 [1,7,0,4,0,6,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step189427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189428⟩, True.intro⟩, step189429⟩, True.intro⟩, step189430⟩, True.intro⟩, True.intro⟩, step189431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189432 : Forces 13 101 12 [1,7,0,4,0,6,0,0,9,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189433 : Forces 13 101 12 [1,7,11,4,0,6,0,0,9,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189434 : Forces 13 101 12 [1,7,0,4,11,6,0,0,9,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step362031 : Forces 13 101 14 [1,7,0,4,0,6,11,0,9,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step362032 : Forces 13 101 14 [1,7,13,4,0,6,11,0,9,10,2,3] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step362033 : Forces 13 101 14 [1,7,0,4,13,6,11,0,9,10,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step362034 : Forces 13 101 14 [1,7,0,4,0,6,11,13,9,10,2,3] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step277075 : Forces 13 101 13 [1,7,0,4,0,6,11,0,9,10,2,3] [] Required := by
  refine splitGap ?_ step362031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362032⟩, True.intro⟩, step362033⟩, True.intro⟩, True.intro⟩, step362034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189435 : Forces 13 101 12 [1,7,0,4,0,6,11,0,9,10,2,3] [] Required := by
  refine advance 9 11 ?_ step277075
  decide +kernel

theorem step189436 : Forces 13 101 12 [1,7,0,4,0,6,0,11,9,10,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step119144 : Forces 13 101 11 [1,7,0,4,0,6,0,0,9,10,2,3] [] Required := by
  refine splitGap ?_ step189432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189433⟩, True.intro⟩, step189434⟩, True.intro⟩, step189435⟩, step189436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64665 : Forces 13 101 10 [1,7,0,4,0,6,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step119139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119140⟩, True.intro⟩, step119141⟩, True.intro⟩, step119142⟩, step119143⟩, True.intro⟩, step119144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119145 : Forces 13 101 11 [1,7,0,4,0,6,0,0,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step119146 : Forces 13 101 11 [1,7,10,4,0,6,0,0,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step119147 : Forces 13 101 11 [1,7,0,4,10,6,0,0,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step277076 : Forces 13 101 13 [1,7,0,4,0,6,10,0,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step277077 : Forces 13 101 13 [1,7,12,4,0,6,10,0,0,9,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step277078 : Forces 13 101 13 [1,7,0,4,12,6,10,0,0,9,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step362035 : Forces 13 101 14 [1,7,0,4,0,6,10,12,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step362036 : Forces 13 101 14 [1,7,13,4,0,6,10,12,0,9,2,3] [] Required := by
  refine priced 4 [(1,p 0x1725281a3148)] ?_
  decide +kernel

theorem step435119 : Forces 13 101 16 [1,7,0,4,13,6,10,12,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435120 : Forces 13 101 16 [1,7,15,4,13,6,10,12,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step435121 : Forces 13 101 16 [1,7,0,4,13,6,10,12,15,9,2,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step410593 : Forces 13 101 15 [1,7,0,4,13,6,10,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step435119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362037 : Forces 13 101 14 [1,7,0,4,13,6,10,12,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410593
  decide +kernel

theorem step362038 : Forces 13 101 14 [1,7,0,4,0,6,10,12,13,9,2,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step277079 : Forces 13 101 13 [1,7,0,4,0,6,10,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step362035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362036⟩, True.intro⟩, step362037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362039 : Forces 13 101 14 [1,7,0,4,0,6,10,0,12,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step362040 : Forces 13 101 14 [1,7,13,4,0,6,10,0,12,9,2,3] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step362041 : Forces 13 101 14 [1,7,0,4,13,6,10,0,12,9,2,3] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step362042 : Forces 13 101 14 [1,7,0,4,0,6,10,13,12,9,2,3] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step277080 : Forces 13 101 13 [1,7,0,4,0,6,10,0,12,9,2,3] [] Required := by
  refine splitGap ?_ step362039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362040⟩, True.intro⟩, step362041⟩, True.intro⟩, True.intro⟩, step362042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189437 : Forces 13 101 12 [1,7,0,4,0,6,10,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step277076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277077⟩, True.intro⟩, step277078⟩, True.intro⟩, True.intro⟩, step277079⟩, step277080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119148 : Forces 13 101 11 [1,7,0,4,0,6,10,0,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step189437
  decide +kernel

theorem step277081 : Forces 13 101 13 [1,7,0,4,0,6,0,10,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step277082 : Forces 13 101 13 [1,7,12,4,0,6,0,10,0,9,2,3] [] Required := by
  refine priced 5 [(1,p 0x1925282239cc3462902946)] ?_
  decide +kernel

theorem step362043 : Forces 13 101 14 [1,7,0,4,12,6,0,10,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step362044 : Forces 13 101 14 [1,7,13,4,12,6,0,10,0,9,2,3] [] Required := by
  refine priced 6 [(1,p 0x32525044839839ca)] ?_
  decide +kernel

theorem step435122 : Forces 13 101 16 [1,7,0,4,12,6,13,10,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435123 : Forces 13 101 16 [1,7,15,4,12,6,13,10,0,9,2,3] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step435124 : Forces 13 101 16 [1,7,0,4,12,6,13,10,15,9,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step410594 : Forces 13 101 15 [1,7,0,4,12,6,13,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step435122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362045 : Forces 13 101 14 [1,7,0,4,12,6,13,10,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410594
  decide +kernel

theorem step362046 : Forces 13 101 14 [1,7,0,4,12,6,0,10,13,9,2,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step277083 : Forces 13 101 13 [1,7,0,4,12,6,0,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step362043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362045⟩, True.intro⟩, step362046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362047 : Forces 13 101 14 [1,7,0,4,0,6,12,10,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step362048 : Forces 13 101 14 [1,7,13,4,0,6,12,10,0,9,2,3] [] Required := by
  refine priced 4 [(1,p 0x1725281a3148)] ?_
  decide +kernel

theorem step435125 : Forces 13 101 16 [1,7,0,4,13,6,12,10,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435126 : Forces 13 101 16 [1,7,15,4,13,6,12,10,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step445551 : Forces 13 101 17 [1,7,0,4,13,6,12,10,15,9,2,3] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step445552 : Forces 13 101 17 [1,7,16,4,13,6,12,10,15,9,2,3] [] Required := by
  refine collision 0 3 8 10 24 ?_
  decide +kernel

theorem step435127 : Forces 13 101 16 [1,7,0,4,13,6,12,10,15,9,2,3] [] Required := by
  refine splitGap ?_ step445551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410595 : Forces 13 101 15 [1,7,0,4,13,6,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step435125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362049 : Forces 13 101 14 [1,7,0,4,13,6,12,10,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410595
  decide +kernel

theorem step362050 : Forces 13 101 14 [1,7,0,4,0,6,12,10,13,9,2,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step277084 : Forces 13 101 13 [1,7,0,4,0,6,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step362047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362048⟩, True.intro⟩, step362049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362051 : Forces 13 101 14 [1,7,0,4,0,6,0,10,12,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step362052 : Forces 13 101 14 [1,7,13,4,0,6,0,10,12,9,2,3] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step362053 : Forces 13 101 14 [1,7,0,4,13,6,0,10,12,9,2,3] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step362054 : Forces 13 101 14 [1,7,0,4,0,6,13,10,12,9,2,3] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step277085 : Forces 13 101 13 [1,7,0,4,0,6,0,10,12,9,2,3] [] Required := by
  refine splitGap ?_ step362051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362052⟩, True.intro⟩, step362053⟩, True.intro⟩, step362054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189438 : Forces 13 101 12 [1,7,0,4,0,6,0,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step277081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277082⟩, True.intro⟩, step277083⟩, True.intro⟩, step277084⟩, True.intro⟩, step277085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119149 : Forces 13 101 11 [1,7,0,4,0,6,0,10,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step189438
  decide +kernel

theorem step277086 : Forces 13 101 13 [1,7,0,4,0,6,0,0,10,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step277087 : Forces 13 101 13 [1,7,12,4,0,6,0,0,10,9,2,3] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step277088 : Forces 13 101 13 [1,7,0,4,12,6,0,0,10,9,2,3] [] Required := by
  refine priced 4 [(1,p 0x9a239cc24318818c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step362055 : Forces 13 101 14 [1,7,0,4,0,6,12,0,10,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step362056 : Forces 13 101 14 [1,7,13,4,0,6,12,0,10,9,2,3] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step362057 : Forces 13 101 14 [1,7,0,4,13,6,12,0,10,9,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step435128 : Forces 13 101 16 [1,7,0,4,0,6,12,13,10,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step435129 : Forces 13 101 16 [1,7,15,4,0,6,12,13,10,9,2,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step435130 : Forces 13 101 16 [1,7,0,4,15,6,12,13,10,9,2,3] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step410596 : Forces 13 101 15 [1,7,0,4,0,6,12,13,10,9,2,3] [] Required := by
  refine splitGap ?_ step435128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435129⟩, True.intro⟩, step435130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362058 : Forces 13 101 14 [1,7,0,4,0,6,12,13,10,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410596
  decide +kernel

theorem step277089 : Forces 13 101 13 [1,7,0,4,0,6,12,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step362055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362056⟩, True.intro⟩, step362057⟩, True.intro⟩, True.intro⟩, step362058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277090 : Forces 13 101 13 [1,7,0,4,0,6,0,12,10,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step189439 : Forces 13 101 12 [1,7,0,4,0,6,0,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step277086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277087⟩, True.intro⟩, step277088⟩, True.intro⟩, step277089⟩, step277090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119150 : Forces 13 101 11 [1,7,0,4,0,6,0,0,10,9,2,3] [] Required := by
  refine advance 9 11 ?_ step189439
  decide +kernel

theorem step64666 : Forces 13 101 10 [1,7,0,4,0,6,0,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step119145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119146⟩, True.intro⟩, step119147⟩, True.intro⟩, step119148⟩, step119149⟩, step119150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30516 : Forces 13 101 9 [1,7,0,4,0,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64661⟩, True.intro⟩, step64662⟩, True.intro⟩, step64663⟩, step64664⟩, step64665⟩, step64666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14007 : Forces 13 101 8 [1,7,0,4,0,6,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step30516
  decide +kernel

end Pure13L101
