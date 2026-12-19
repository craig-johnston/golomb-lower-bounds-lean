import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93893 : Forces 13 101 10 [3,1,0,8,0,6,0,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93894 : Forces 13 101 10 [3,1,9,8,0,6,0,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step157719 : Forces 13 101 11 [3,1,0,8,9,6,0,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step157720 : Forces 13 101 11 [3,1,10,8,9,6,0,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step240552 : Forces 13 101 12 [3,1,0,8,9,6,10,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step240553 : Forces 13 101 12 [3,1,11,8,9,6,10,0,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step335994 : Forces 13 101 13 [3,1,0,8,9,6,10,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335995 : Forces 13 101 13 [3,1,12,8,9,6,10,11,0,0,2,5] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step335996 : Forces 13 101 13 [3,1,0,8,9,6,10,11,12,0,2,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step397270 : Forces 13 101 14 [3,1,0,8,9,6,10,11,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397271 : Forces 13 101 14 [3,1,13,8,9,6,10,11,0,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397272 : Forces 13 101 14 [3,1,0,8,9,6,10,11,13,12,2,5] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step335997 : Forces 13 101 13 [3,1,0,8,9,6,10,11,0,12,2,5] [] Required := by
  refine splitGap ?_ step397270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240554 : Forces 13 101 12 [3,1,0,8,9,6,10,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step335994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335996⟩, step335997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335998 : Forces 13 101 13 [3,1,0,8,9,6,10,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335999 : Forces 13 101 13 [3,1,12,8,9,6,10,0,11,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336000 : Forces 13 101 13 [3,1,0,8,9,6,10,12,11,0,2,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step336001 : Forces 13 101 13 [3,1,0,8,9,6,10,0,11,12,2,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step240555 : Forces 13 101 12 [3,1,0,8,9,6,10,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step335998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336000⟩, True.intro⟩, step336001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240556 : Forces 13 101 12 [3,1,0,8,9,6,10,0,0,11,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x194c841c420c24418820c2),(1666,p 0x264210),(1667,p 0x4210)] ?_
  decide +kernel

theorem step157721 : Forces 13 101 11 [3,1,0,8,9,6,10,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step240552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240554⟩, step240555⟩, step240556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240557 : Forces 13 101 12 [3,1,0,8,9,6,0,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step240558 : Forces 13 101 12 [3,1,11,8,9,6,0,10,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step240559 : Forces 13 101 12 [3,1,0,8,9,6,11,10,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step336002 : Forces 13 101 13 [3,1,0,8,9,6,0,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step336003 : Forces 13 101 13 [3,1,12,8,9,6,0,10,11,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step336004 : Forces 13 101 13 [3,1,0,8,9,6,12,10,11,0,2,5] [] Required := by
  refine priced 12 [(1,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step336005 : Forces 13 101 13 [3,1,0,8,9,6,0,10,11,12,2,5] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step240560 : Forces 13 101 12 [3,1,0,8,9,6,0,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step336002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336004⟩, True.intro⟩, True.intro⟩, step336005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336006 : Forces 13 101 13 [3,1,0,8,9,6,0,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step336007 : Forces 13 101 13 [3,1,12,8,9,6,0,10,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step336008 : Forces 13 101 13 [3,1,0,8,9,6,12,10,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step336009 : Forces 13 101 13 [3,1,0,8,9,6,0,10,12,11,2,5] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step240561 : Forces 13 101 12 [3,1,0,8,9,6,0,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step336006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336008⟩, True.intro⟩, step336009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157722 : Forces 13 101 11 [3,1,0,8,9,6,0,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step240557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240559⟩, True.intro⟩, step240560⟩, step240561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240562 : Forces 13 101 12 [3,1,0,8,9,6,0,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step240563 : Forces 13 101 12 [3,1,11,8,9,6,0,0,10,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step240564 : Forces 13 101 12 [3,1,0,8,9,6,11,0,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step336010 : Forces 13 101 13 [3,1,0,8,9,6,0,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step336011 : Forces 13 101 13 [3,1,12,8,9,6,0,11,10,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step336012 : Forces 13 101 13 [3,1,0,8,9,6,12,11,10,0,2,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step397273 : Forces 13 101 14 [3,1,0,8,9,6,0,11,10,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step397274 : Forces 13 101 14 [3,1,13,8,9,6,0,11,10,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397275 : Forces 13 101 14 [3,1,0,8,9,6,13,11,10,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step336013 : Forces 13 101 13 [3,1,0,8,9,6,0,11,10,12,2,5] [] Required := by
  refine splitGap ?_ step397273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240565 : Forces 13 101 12 [3,1,0,8,9,6,0,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step336010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336012⟩, True.intro⟩, True.intro⟩, step336013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240566 : Forces 13 101 12 [3,1,0,8,9,6,0,0,10,11,2,5] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step157723 : Forces 13 101 11 [3,1,0,8,9,6,0,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step240562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240564⟩, step240565⟩, True.intro⟩, step240566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157724 : Forces 13 101 11 [3,1,0,8,9,6,0,0,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step93895 : Forces 13 101 10 [3,1,0,8,9,6,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step157719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157721⟩, step157722⟩, step157723⟩, step157724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157725 : Forces 13 101 11 [3,1,0,8,0,6,9,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step157726 : Forces 13 101 11 [3,1,10,8,0,6,9,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step240567 : Forces 13 101 12 [3,1,0,8,10,6,9,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step240568 : Forces 13 101 12 [3,1,11,8,10,6,9,0,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336014 : Forces 13 101 13 [3,1,0,8,10,6,9,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336015 : Forces 13 101 13 [3,1,12,8,10,6,9,11,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step397276 : Forces 13 101 14 [3,1,0,8,10,6,9,11,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397277 : Forces 13 101 14 [3,1,13,8,10,6,9,11,12,0,2,5] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step397278 : Forces 13 101 14 [3,1,0,8,10,6,9,11,12,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step336016 : Forces 13 101 13 [3,1,0,8,10,6,9,11,12,0,2,5] [] Required := by
  refine splitGap ?_ step397276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397279 : Forces 13 101 14 [3,1,0,8,10,6,9,11,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397280 : Forces 13 101 14 [3,1,13,8,10,6,9,11,0,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397281 : Forces 13 101 14 [3,1,0,8,10,6,9,11,13,12,2,5] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step336017 : Forces 13 101 13 [3,1,0,8,10,6,9,11,0,12,2,5] [] Required := by
  refine splitGap ?_ step397279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240569 : Forces 13 101 12 [3,1,0,8,10,6,9,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step336014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336016⟩, step336017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336018 : Forces 13 101 13 [3,1,0,8,10,6,9,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336019 : Forces 13 101 13 [3,1,12,8,10,6,9,0,11,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step397282 : Forces 13 101 14 [3,1,0,8,10,6,9,12,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397283 : Forces 13 101 14 [3,1,13,8,10,6,9,12,11,0,2,5] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step397284 : Forces 13 101 14 [3,1,0,8,10,6,9,12,11,13,2,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step336020 : Forces 13 101 13 [3,1,0,8,10,6,9,12,11,0,2,5] [] Required := by
  refine splitGap ?_ step397282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336021 : Forces 13 101 13 [3,1,0,8,10,6,9,0,11,12,2,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step240570 : Forces 13 101 12 [3,1,0,8,10,6,9,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step336018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336020⟩, True.intro⟩, step336021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240571 : Forces 13 101 12 [3,1,0,8,10,6,9,0,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step157727 : Forces 13 101 11 [3,1,0,8,10,6,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step240567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240569⟩, step240570⟩, step240571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240572 : Forces 13 101 12 [3,1,0,8,0,6,9,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step240573 : Forces 13 101 12 [3,1,11,8,0,6,9,10,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step240574 : Forces 13 101 12 [3,1,0,8,11,6,9,10,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step336022 : Forces 13 101 13 [3,1,0,8,0,6,9,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336023 : Forces 13 101 13 [3,1,12,8,0,6,9,10,11,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step397285 : Forces 13 101 14 [3,1,0,8,12,6,9,10,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397286 : Forces 13 101 14 [3,1,13,8,12,6,9,10,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step397287 : Forces 13 101 14 [3,1,0,8,12,6,9,10,11,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step336024 : Forces 13 101 13 [3,1,0,8,12,6,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step397285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336025 : Forces 13 101 13 [3,1,0,8,0,6,9,10,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240575 : Forces 13 101 12 [3,1,0,8,0,6,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step336022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336023⟩, True.intro⟩, step336024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336026 : Forces 13 101 13 [3,1,0,8,0,6,9,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step336027 : Forces 13 101 13 [3,1,12,8,0,6,9,10,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step336028 : Forces 13 101 13 [3,1,0,8,12,6,9,10,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step336029 : Forces 13 101 13 [3,1,0,8,0,6,9,10,12,11,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step240576 : Forces 13 101 12 [3,1,0,8,0,6,9,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step336026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336027⟩, True.intro⟩, step336028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157728 : Forces 13 101 11 [3,1,0,8,0,6,9,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step240572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240573⟩, True.intro⟩, step240574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240575⟩, step240576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240577 : Forces 13 101 12 [3,1,0,8,0,6,9,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step240578 : Forces 13 101 12 [3,1,11,8,0,6,9,0,10,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336030 : Forces 13 101 13 [3,1,0,8,11,6,9,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336031 : Forces 13 101 13 [3,1,12,8,11,6,9,0,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step397288 : Forces 13 101 14 [3,1,0,8,11,6,9,12,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397289 : Forces 13 101 14 [3,1,13,8,11,6,9,12,10,0,2,5] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step397290 : Forces 13 101 14 [3,1,0,8,11,6,9,12,10,13,2,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step336032 : Forces 13 101 13 [3,1,0,8,11,6,9,12,10,0,2,5] [] Required := by
  refine splitGap ?_ step397288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336033 : Forces 13 101 13 [3,1,0,8,11,6,9,0,10,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240579 : Forces 13 101 12 [3,1,0,8,11,6,9,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step336030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336032⟩, True.intro⟩, step336033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336034 : Forces 13 101 13 [3,1,0,8,0,6,9,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336035 : Forces 13 101 13 [3,1,12,8,0,6,9,11,10,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step336036 : Forces 13 101 13 [3,1,0,8,12,6,9,11,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step336037 : Forces 13 101 13 [3,1,0,8,0,6,9,11,10,12,2,5] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step240580 : Forces 13 101 12 [3,1,0,8,0,6,9,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step336034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336035⟩, True.intro⟩, step336036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240581 : Forces 13 101 12 [3,1,0,8,0,6,9,0,10,11,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step157729 : Forces 13 101 11 [3,1,0,8,0,6,9,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step240577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240578⟩, True.intro⟩, step240579⟩, True.intro⟩, True.intro⟩, step240580⟩, True.intro⟩, step240581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157730 : Forces 13 101 11 [3,1,0,8,0,6,9,0,0,10,2,5] [] Required := by
  refine priced 10002 [(1667,p 0xca64a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step93896 : Forces 13 101 10 [3,1,0,8,0,6,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step157725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157726⟩, True.intro⟩, step157727⟩, True.intro⟩, True.intro⟩, step157728⟩, step157729⟩, step157730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157731 : Forces 13 101 11 [3,1,0,8,0,6,0,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157732 : Forces 13 101 11 [3,1,10,8,0,6,0,9,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step240582 : Forces 13 101 12 [3,1,0,8,10,6,0,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step240583 : Forces 13 101 12 [3,1,11,8,10,6,0,9,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step336038 : Forces 13 101 13 [3,1,0,8,10,6,11,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336039 : Forces 13 101 13 [3,1,12,8,10,6,11,9,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step397291 : Forces 13 101 14 [3,1,0,8,10,6,11,9,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397292 : Forces 13 101 14 [3,1,13,8,10,6,11,9,12,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step397293 : Forces 13 101 14 [3,1,0,8,10,6,11,9,12,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step336040 : Forces 13 101 13 [3,1,0,8,10,6,11,9,12,0,2,5] [] Required := by
  refine splitGap ?_ step397291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397294 : Forces 13 101 14 [3,1,0,8,10,6,11,9,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397295 : Forces 13 101 14 [3,1,13,8,10,6,11,9,0,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397296 : Forces 13 101 14 [3,1,0,8,10,6,11,9,13,12,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step336041 : Forces 13 101 13 [3,1,0,8,10,6,11,9,0,12,2,5] [] Required := by
  refine splitGap ?_ step397294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240584 : Forces 13 101 12 [3,1,0,8,10,6,11,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step336038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336040⟩, step336041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336042 : Forces 13 101 13 [3,1,0,8,10,6,0,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step336043 : Forces 13 101 13 [3,1,12,8,10,6,0,9,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step336044 : Forces 13 101 13 [3,1,0,8,10,6,12,9,11,0,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step397297 : Forces 13 101 14 [3,1,0,8,10,6,0,9,11,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step397298 : Forces 13 101 14 [3,1,13,8,10,6,0,9,11,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397299 : Forces 13 101 14 [3,1,0,8,10,6,13,9,11,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step336045 : Forces 13 101 13 [3,1,0,8,10,6,0,9,11,12,2,5] [] Required := by
  refine splitGap ?_ step397297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240585 : Forces 13 101 12 [3,1,0,8,10,6,0,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step336042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336044⟩, True.intro⟩, True.intro⟩, step336045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240586 : Forces 13 101 12 [3,1,0,8,10,6,0,9,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step157733 : Forces 13 101 11 [3,1,0,8,10,6,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240584⟩, True.intro⟩, step240585⟩, step240586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240587 : Forces 13 101 12 [3,1,0,8,0,6,10,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step240588 : Forces 13 101 12 [3,1,11,8,0,6,10,9,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step240589 : Forces 13 101 12 [3,1,0,8,11,6,10,9,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step336046 : Forces 13 101 13 [3,1,0,8,0,6,10,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336047 : Forces 13 101 13 [3,1,12,8,0,6,10,9,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step336048 : Forces 13 101 13 [3,1,0,8,12,6,10,9,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step336049 : Forces 13 101 13 [3,1,0,8,0,6,10,9,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240590 : Forces 13 101 12 [3,1,0,8,0,6,10,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step336046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336047⟩, True.intro⟩, step336048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336050 : Forces 13 101 13 [3,1,0,8,0,6,10,9,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step336051 : Forces 13 101 13 [3,1,12,8,0,6,10,9,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step336052 : Forces 13 101 13 [3,1,0,8,12,6,10,9,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step336053 : Forces 13 101 13 [3,1,0,8,0,6,10,9,12,11,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step240591 : Forces 13 101 12 [3,1,0,8,0,6,10,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step336050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336051⟩, True.intro⟩, step336052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157734 : Forces 13 101 11 [3,1,0,8,0,6,10,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240588⟩, True.intro⟩, step240589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240590⟩, step240591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240592 : Forces 13 101 12 [3,1,0,8,0,6,0,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240593 : Forces 13 101 12 [3,1,11,8,0,6,0,9,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step240594 : Forces 13 101 12 [3,1,0,8,11,6,0,9,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step336054 : Forces 13 101 13 [3,1,0,8,0,6,11,9,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336055 : Forces 13 101 13 [3,1,12,8,0,6,11,9,10,0,2,5] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step336056 : Forces 13 101 13 [3,1,0,8,12,6,11,9,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step336057 : Forces 13 101 13 [3,1,0,8,0,6,11,9,10,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240595 : Forces 13 101 12 [3,1,0,8,0,6,11,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step336054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336055⟩, True.intro⟩, step336056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240596 : Forces 13 101 12 [3,1,0,8,0,6,0,9,10,11,2,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step157735 : Forces 13 101 11 [3,1,0,8,0,6,0,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step240592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240593⟩, True.intro⟩, step240594⟩, True.intro⟩, step240595⟩, True.intro⟩, True.intro⟩, step240596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240597 : Forces 13 101 12 [3,1,0,8,0,6,0,9,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240598 : Forces 13 101 12 [3,1,11,8,0,6,0,9,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step240599 : Forces 13 101 12 [3,1,0,8,11,6,0,9,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step240600 : Forces 13 101 12 [3,1,0,8,0,6,11,9,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step240601 : Forces 13 101 12 [3,1,0,8,0,6,0,9,11,10,2,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step157736 : Forces 13 101 11 [3,1,0,8,0,6,0,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step240597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240598⟩, True.intro⟩, step240599⟩, True.intro⟩, step240600⟩, True.intro⟩, step240601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93897 : Forces 13 101 10 [3,1,0,8,0,6,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step157731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157732⟩, True.intro⟩, step157733⟩, True.intro⟩, step157734⟩, True.intro⟩, step157735⟩, step157736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157737 : Forces 13 101 11 [3,1,0,8,0,6,0,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157738 : Forces 13 101 11 [3,1,10,8,0,6,0,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step240602 : Forces 13 101 12 [3,1,0,8,10,6,0,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step240603 : Forces 13 101 12 [3,1,11,8,10,6,0,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step336058 : Forces 13 101 13 [3,1,0,8,10,6,11,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336059 : Forces 13 101 13 [3,1,12,8,10,6,11,0,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step397300 : Forces 13 101 14 [3,1,0,8,10,6,11,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397301 : Forces 13 101 14 [3,1,13,8,10,6,11,12,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step397302 : Forces 13 101 14 [3,1,0,8,10,6,11,12,9,13,2,5] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step336060 : Forces 13 101 13 [3,1,0,8,10,6,11,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step397300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397303 : Forces 13 101 14 [3,1,0,8,10,6,11,0,9,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step397304 : Forces 13 101 14 [3,1,13,8,10,6,11,0,9,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397305 : Forces 13 101 14 [3,1,0,8,10,6,11,13,9,12,2,5] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step336061 : Forces 13 101 13 [3,1,0,8,10,6,11,0,9,12,2,5] [] Required := by
  refine splitGap ?_ step397303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240604 : Forces 13 101 12 [3,1,0,8,10,6,11,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step336058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336060⟩, True.intro⟩, step336061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336062 : Forces 13 101 13 [3,1,0,8,10,6,0,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step336063 : Forces 13 101 13 [3,1,12,8,10,6,0,11,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step336064 : Forces 13 101 13 [3,1,0,8,10,6,12,11,9,0,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step336065 : Forces 13 101 13 [3,1,0,8,10,6,0,11,9,12,2,5] [] Required := by
  refine priced 9999 [(667,p 0x992730839439c82c518828c2),(666,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step240605 : Forces 13 101 12 [3,1,0,8,10,6,0,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step336062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336064⟩, True.intro⟩, True.intro⟩, step336065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240606 : Forces 13 101 12 [3,1,0,8,10,6,0,0,9,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step157739 : Forces 13 101 11 [3,1,0,8,10,6,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step240602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240604⟩, step240605⟩, True.intro⟩, step240606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240607 : Forces 13 101 12 [3,1,0,8,0,6,10,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step240608 : Forces 13 101 12 [3,1,11,8,0,6,10,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step336066 : Forces 13 101 13 [3,1,0,8,11,6,10,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336067 : Forces 13 101 13 [3,1,12,8,11,6,10,0,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step397306 : Forces 13 101 14 [3,1,0,8,11,6,10,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397307 : Forces 13 101 14 [3,1,13,8,11,6,10,12,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step397308 : Forces 13 101 14 [3,1,0,8,11,6,10,12,9,13,2,5] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step336068 : Forces 13 101 13 [3,1,0,8,11,6,10,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step397306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336069 : Forces 13 101 13 [3,1,0,8,11,6,10,0,9,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240609 : Forces 13 101 12 [3,1,0,8,11,6,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step336066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336068⟩, True.intro⟩, step336069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336070 : Forces 13 101 13 [3,1,0,8,0,6,10,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336071 : Forces 13 101 13 [3,1,12,8,0,6,10,11,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step336072 : Forces 13 101 13 [3,1,0,8,12,6,10,11,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step336073 : Forces 13 101 13 [3,1,0,8,0,6,10,11,9,12,2,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step240610 : Forces 13 101 12 [3,1,0,8,0,6,10,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step336070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336071⟩, True.intro⟩, step336072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240611 : Forces 13 101 12 [3,1,0,8,0,6,10,0,9,11,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step157740 : Forces 13 101 11 [3,1,0,8,0,6,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step240607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240608⟩, True.intro⟩, step240609⟩, True.intro⟩, True.intro⟩, step240610⟩, True.intro⟩, step240611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240612 : Forces 13 101 12 [3,1,0,8,0,6,0,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240613 : Forces 13 101 12 [3,1,11,8,0,6,0,10,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step240614 : Forces 13 101 12 [3,1,0,8,11,6,0,10,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step336074 : Forces 13 101 13 [3,1,0,8,0,6,11,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336075 : Forces 13 101 13 [3,1,12,8,0,6,11,10,9,0,2,5] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step397309 : Forces 13 101 14 [3,1,0,8,12,6,11,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397310 : Forces 13 101 14 [3,1,13,8,12,6,11,10,9,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step397311 : Forces 13 101 14 [3,1,0,8,12,6,11,10,9,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step336076 : Forces 13 101 13 [3,1,0,8,12,6,11,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step397309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336077 : Forces 13 101 13 [3,1,0,8,0,6,11,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240615 : Forces 13 101 12 [3,1,0,8,0,6,11,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step336074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336075⟩, True.intro⟩, step336076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240616 : Forces 13 101 12 [3,1,0,8,0,6,0,10,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157741 : Forces 13 101 11 [3,1,0,8,0,6,0,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step240612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240613⟩, True.intro⟩, step240614⟩, True.intro⟩, step240615⟩, True.intro⟩, True.intro⟩, step240616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157742 : Forces 13 101 11 [3,1,0,8,0,6,0,0,9,10,2,5] [] Required := by
  refine priced 10002 [(556,p 0x5d320e61e314824418820c2),(1111,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step93898 : Forces 13 101 10 [3,1,0,8,0,6,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step157737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157738⟩, True.intro⟩, step157739⟩, True.intro⟩, step157740⟩, step157741⟩, True.intro⟩, step157742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93899 : Forces 13 101 10 [3,1,0,8,0,6,0,0,0,9,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x194d120e61e314824418820c2),(1666,p 0x1344739c294a)] ?_
  decide +kernel

theorem step45783 : Forces 13 101 9 [3,1,0,8,0,6,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step93893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93894⟩, True.intro⟩, step93895⟩, True.intro⟩, step93896⟩, step93897⟩, step93898⟩, step93899⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
