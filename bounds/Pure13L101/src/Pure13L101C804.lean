import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step67750 : Forces 13 101 10 [1,3,0,5,0,7,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67751 : Forces 13 101 10 [1,3,9,5,0,7,0,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step123890 : Forces 13 101 11 [1,3,0,5,9,7,0,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step123891 : Forces 13 101 11 [1,3,10,5,9,7,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step197619 : Forces 13 101 12 [1,3,0,5,9,7,10,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step197620 : Forces 13 101 12 [1,3,11,5,9,7,10,0,0,0,6,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step197621 : Forces 13 101 12 [1,3,0,5,9,7,10,11,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step286999 : Forces 13 101 13 [1,3,0,5,9,7,10,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287000 : Forces 13 101 13 [1,3,12,5,9,7,10,0,11,0,6,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step367331 : Forces 13 101 14 [1,3,0,5,9,7,10,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367332 : Forces 13 101 14 [1,3,13,5,9,7,10,12,11,0,6,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step367333 : Forces 13 101 14 [1,3,0,5,9,7,10,12,11,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step287001 : Forces 13 101 13 [1,3,0,5,9,7,10,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step367331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287002 : Forces 13 101 13 [1,3,0,5,9,7,10,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step197622 : Forces 13 101 12 [1,3,0,5,9,7,10,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step286999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287001⟩, True.intro⟩, step287002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197623 : Forces 13 101 12 [1,3,0,5,9,7,10,0,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step123892 : Forces 13 101 11 [1,3,0,5,9,7,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step197619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197621⟩, step197622⟩, step197623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197624 : Forces 13 101 12 [1,3,0,5,9,7,0,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step197625 : Forces 13 101 12 [1,3,11,5,9,7,0,10,0,0,6,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step197626 : Forces 13 101 12 [1,3,0,5,9,7,11,10,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step197627 : Forces 13 101 12 [1,3,0,5,9,7,0,10,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step287003 : Forces 13 101 13 [1,3,0,5,9,7,0,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step287004 : Forces 13 101 13 [1,3,12,5,9,7,0,10,0,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step287005 : Forces 13 101 13 [1,3,0,5,9,7,12,10,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step367334 : Forces 13 101 14 [1,3,0,5,9,7,0,10,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step367335 : Forces 13 101 14 [1,3,13,5,9,7,0,10,12,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367336 : Forces 13 101 14 [1,3,0,5,9,7,13,10,12,11,6,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step287006 : Forces 13 101 13 [1,3,0,5,9,7,0,10,12,11,6,2] [] Required := by
  refine splitGap ?_ step367334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197628 : Forces 13 101 12 [1,3,0,5,9,7,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step287003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287005⟩, True.intro⟩, step287006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123893 : Forces 13 101 11 [1,3,0,5,9,7,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step197624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197626⟩, True.intro⟩, step197627⟩, step197628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197629 : Forces 13 101 12 [1,3,0,5,9,7,0,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step197630 : Forces 13 101 12 [1,3,11,5,9,7,0,0,10,0,6,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step287007 : Forces 13 101 13 [1,3,0,5,9,7,11,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287008 : Forces 13 101 13 [1,3,12,5,9,7,11,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step367337 : Forces 13 101 14 [1,3,0,5,9,7,11,12,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367338 : Forces 13 101 14 [1,3,13,5,9,7,11,12,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step367339 : Forces 13 101 14 [1,3,0,5,9,7,11,12,10,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step287009 : Forces 13 101 13 [1,3,0,5,9,7,11,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step367337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287010 : Forces 13 101 13 [1,3,0,5,9,7,11,0,10,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step197631 : Forces 13 101 12 [1,3,0,5,9,7,11,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step287007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287009⟩, True.intro⟩, step287010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197632 : Forces 13 101 12 [1,3,0,5,9,7,0,11,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step197633 : Forces 13 101 12 [1,3,0,5,9,7,0,0,10,11,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step123894 : Forces 13 101 11 [1,3,0,5,9,7,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step197629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197631⟩, step197632⟩, True.intro⟩, step197633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123895 : Forces 13 101 11 [1,3,0,5,9,7,0,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step67752 : Forces 13 101 10 [1,3,0,5,9,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step123890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123892⟩, step123893⟩, step123894⟩, step123895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123896 : Forces 13 101 11 [1,3,0,5,0,7,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step123897 : Forces 13 101 11 [1,3,10,5,0,7,9,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step197634 : Forces 13 101 12 [1,3,0,5,10,7,9,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step197635 : Forces 13 101 12 [1,3,11,5,10,7,9,0,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step287011 : Forces 13 101 13 [1,3,0,5,10,7,9,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287012 : Forces 13 101 13 [1,3,12,5,10,7,9,11,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step367340 : Forces 13 101 14 [1,3,0,5,10,7,9,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367341 : Forces 13 101 14 [1,3,13,5,10,7,9,11,12,0,6,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step367342 : Forces 13 101 14 [1,3,0,5,10,7,9,11,12,13,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step287013 : Forces 13 101 13 [1,3,0,5,10,7,9,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step367340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287014 : Forces 13 101 13 [1,3,0,5,10,7,9,11,0,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step197636 : Forces 13 101 12 [1,3,0,5,10,7,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step287011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287013⟩, step287014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287015 : Forces 13 101 13 [1,3,0,5,10,7,9,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287016 : Forces 13 101 13 [1,3,12,5,10,7,9,0,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step367343 : Forces 13 101 14 [1,3,0,5,10,7,9,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367344 : Forces 13 101 14 [1,3,13,5,10,7,9,12,11,0,6,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step367345 : Forces 13 101 14 [1,3,0,5,10,7,9,12,11,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step287017 : Forces 13 101 13 [1,3,0,5,10,7,9,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step367343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287018 : Forces 13 101 13 [1,3,0,5,10,7,9,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step197637 : Forces 13 101 12 [1,3,0,5,10,7,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step287015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287017⟩, True.intro⟩, step287018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197638 : Forces 13 101 12 [1,3,0,5,10,7,9,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step123898 : Forces 13 101 11 [1,3,0,5,10,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step197634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197636⟩, step197637⟩, step197638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197639 : Forces 13 101 12 [1,3,0,5,0,7,9,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step197640 : Forces 13 101 12 [1,3,11,5,0,7,9,10,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step197641 : Forces 13 101 12 [1,3,0,5,11,7,9,10,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step287019 : Forces 13 101 13 [1,3,0,5,0,7,9,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287020 : Forces 13 101 13 [1,3,12,5,0,7,9,10,11,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step287021 : Forces 13 101 13 [1,3,0,5,12,7,9,10,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step367346 : Forces 13 101 14 [1,3,0,5,0,7,9,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step367347 : Forces 13 101 14 [1,3,13,5,0,7,9,10,11,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step367348 : Forces 13 101 14 [1,3,0,5,13,7,9,10,11,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step287022 : Forces 13 101 13 [1,3,0,5,0,7,9,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step367346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367347⟩, True.intro⟩, step367348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197642 : Forces 13 101 12 [1,3,0,5,0,7,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step287019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287020⟩, True.intro⟩, step287021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197643 : Forces 13 101 12 [1,3,0,5,0,7,9,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step123899 : Forces 13 101 11 [1,3,0,5,0,7,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step197639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197640⟩, True.intro⟩, step197641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197642⟩, step197643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197644 : Forces 13 101 12 [1,3,0,5,0,7,9,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step197645 : Forces 13 101 12 [1,3,11,5,0,7,9,0,10,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step197646 : Forces 13 101 12 [1,3,0,5,11,7,9,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step287023 : Forces 13 101 13 [1,3,0,5,0,7,9,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287024 : Forces 13 101 13 [1,3,12,5,0,7,9,11,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step367349 : Forces 13 101 14 [1,3,0,5,12,7,9,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367350 : Forces 13 101 14 [1,3,13,5,12,7,9,11,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step367351 : Forces 13 101 14 [1,3,0,5,12,7,9,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step287025 : Forces 13 101 13 [1,3,0,5,12,7,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step367349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287026 : Forces 13 101 13 [1,3,0,5,0,7,9,11,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step197647 : Forces 13 101 12 [1,3,0,5,0,7,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step287023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287024⟩, True.intro⟩, step287025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287027 : Forces 13 101 13 [1,3,0,5,0,7,9,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step287028 : Forces 13 101 13 [1,3,12,5,0,7,9,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step287029 : Forces 13 101 13 [1,3,0,5,12,7,9,0,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step287030 : Forces 13 101 13 [1,3,0,5,0,7,9,12,10,11,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step197648 : Forces 13 101 12 [1,3,0,5,0,7,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step287027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287028⟩, True.intro⟩, step287029⟩, True.intro⟩, True.intro⟩, step287030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123900 : Forces 13 101 11 [1,3,0,5,0,7,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step197644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197645⟩, True.intro⟩, step197646⟩, True.intro⟩, True.intro⟩, step197647⟩, True.intro⟩, step197648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123901 : Forces 13 101 11 [1,3,0,5,0,7,9,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step67753 : Forces 13 101 10 [1,3,0,5,0,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step123896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123897⟩, True.intro⟩, step123898⟩, True.intro⟩, True.intro⟩, step123899⟩, step123900⟩, step123901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123902 : Forces 13 101 11 [1,3,0,5,0,7,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123903 : Forces 13 101 11 [1,3,10,5,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step197649 : Forces 13 101 12 [1,3,0,5,10,7,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step197650 : Forces 13 101 12 [1,3,11,5,10,7,0,9,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step287031 : Forces 13 101 13 [1,3,0,5,10,7,11,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287032 : Forces 13 101 13 [1,3,12,5,10,7,11,9,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step367352 : Forces 13 101 14 [1,3,0,5,10,7,11,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367353 : Forces 13 101 14 [1,3,13,5,10,7,11,9,12,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step367354 : Forces 13 101 14 [1,3,0,5,10,7,11,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step287033 : Forces 13 101 13 [1,3,0,5,10,7,11,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step367352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287034 : Forces 13 101 13 [1,3,0,5,10,7,11,9,0,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step197651 : Forces 13 101 12 [1,3,0,5,10,7,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step287031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287033⟩, step287034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287035 : Forces 13 101 13 [1,3,0,5,10,7,0,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step287036 : Forces 13 101 13 [1,3,12,5,10,7,0,9,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step367355 : Forces 13 101 14 [1,3,0,5,10,7,12,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367356 : Forces 13 101 14 [1,3,13,5,10,7,12,9,11,0,6,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step367357 : Forces 13 101 14 [1,3,0,5,10,7,12,9,11,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step287037 : Forces 13 101 13 [1,3,0,5,10,7,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step367355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287038 : Forces 13 101 13 [1,3,0,5,10,7,0,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step197652 : Forces 13 101 12 [1,3,0,5,10,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step287035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287037⟩, True.intro⟩, True.intro⟩, step287038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197653 : Forces 13 101 12 [1,3,0,5,10,7,0,9,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step123904 : Forces 13 101 11 [1,3,0,5,10,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step197649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197651⟩, True.intro⟩, step197652⟩, step197653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197654 : Forces 13 101 12 [1,3,0,5,0,7,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step197655 : Forces 13 101 12 [1,3,11,5,0,7,10,9,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step287039 : Forces 13 101 13 [1,3,0,5,11,7,10,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287040 : Forces 13 101 13 [1,3,12,5,11,7,10,9,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step367358 : Forces 13 101 14 [1,3,0,5,11,7,10,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367359 : Forces 13 101 14 [1,3,13,5,11,7,10,9,12,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step367360 : Forces 13 101 14 [1,3,0,5,11,7,10,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step287041 : Forces 13 101 13 [1,3,0,5,11,7,10,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step367358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287042 : Forces 13 101 13 [1,3,0,5,11,7,10,9,0,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step197656 : Forces 13 101 12 [1,3,0,5,11,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step287039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287041⟩, step287042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287043 : Forces 13 101 13 [1,3,0,5,0,7,10,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287044 : Forces 13 101 13 [1,3,12,5,0,7,10,9,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step287045 : Forces 13 101 13 [1,3,0,5,12,7,10,9,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step287046 : Forces 13 101 13 [1,3,0,5,0,7,10,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step197657 : Forces 13 101 12 [1,3,0,5,0,7,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step287043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287044⟩, True.intro⟩, step287045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197658 : Forces 13 101 12 [1,3,0,5,0,7,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step123905 : Forces 13 101 11 [1,3,0,5,0,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step197654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197655⟩, True.intro⟩, step197656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197657⟩, step197658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197659 : Forces 13 101 12 [1,3,0,5,0,7,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197660 : Forces 13 101 12 [1,3,11,5,0,7,0,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step287047 : Forces 13 101 13 [1,3,0,5,11,7,0,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step287048 : Forces 13 101 13 [1,3,12,5,11,7,0,9,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step287049 : Forces 13 101 13 [1,3,0,5,11,7,12,9,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step287050 : Forces 13 101 13 [1,3,0,5,11,7,0,9,10,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step197661 : Forces 13 101 12 [1,3,0,5,11,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step287047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287049⟩, True.intro⟩, True.intro⟩, step287050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287051 : Forces 13 101 13 [1,3,0,5,0,7,11,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287052 : Forces 13 101 13 [1,3,12,5,0,7,11,9,10,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step287053 : Forces 13 101 13 [1,3,0,5,12,7,11,9,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step287054 : Forces 13 101 13 [1,3,0,5,0,7,11,9,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step197662 : Forces 13 101 12 [1,3,0,5,0,7,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step287051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287052⟩, True.intro⟩, step287053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197663 : Forces 13 101 12 [1,3,0,5,0,7,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step123906 : Forces 13 101 11 [1,3,0,5,0,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step197659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197660⟩, True.intro⟩, step197661⟩, True.intro⟩, step197662⟩, True.intro⟩, True.intro⟩, step197663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197664 : Forces 13 101 12 [1,3,0,5,0,7,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197665 : Forces 13 101 12 [1,3,11,5,0,7,0,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197666 : Forces 13 101 12 [1,3,0,5,11,7,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step197667 : Forces 13 101 12 [1,3,0,5,0,7,11,9,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step287055 : Forces 13 101 13 [1,3,0,5,0,7,0,9,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step287056 : Forces 13 101 13 [1,3,12,5,0,7,0,9,11,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step367361 : Forces 13 101 14 [1,3,0,5,12,7,0,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step367362 : Forces 13 101 14 [1,3,13,5,12,7,0,9,11,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step367363 : Forces 13 101 14 [1,3,0,5,12,7,13,9,11,10,6,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step287057 : Forces 13 101 13 [1,3,0,5,12,7,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step367361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287058 : Forces 13 101 13 [1,3,0,5,0,7,12,9,11,10,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step197668 : Forces 13 101 12 [1,3,0,5,0,7,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step287055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287056⟩, True.intro⟩, step287057⟩, True.intro⟩, step287058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123907 : Forces 13 101 11 [1,3,0,5,0,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step197664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197665⟩, True.intro⟩, step197666⟩, True.intro⟩, step197667⟩, True.intro⟩, step197668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67754 : Forces 13 101 10 [1,3,0,5,0,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step123902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123903⟩, True.intro⟩, step123904⟩, True.intro⟩, step123905⟩, True.intro⟩, step123906⟩, step123907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123908 : Forces 13 101 11 [1,3,0,5,0,7,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123909 : Forces 13 101 11 [1,3,10,5,0,7,0,0,9,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step197669 : Forces 13 101 12 [1,3,0,5,10,7,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step197670 : Forces 13 101 12 [1,3,11,5,10,7,0,0,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step287059 : Forces 13 101 13 [1,3,0,5,10,7,11,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287060 : Forces 13 101 13 [1,3,12,5,10,7,11,0,9,0,6,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step367364 : Forces 13 101 14 [1,3,0,5,10,7,11,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367365 : Forces 13 101 14 [1,3,13,5,10,7,11,12,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step367366 : Forces 13 101 14 [1,3,0,5,10,7,11,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step287061 : Forces 13 101 13 [1,3,0,5,10,7,11,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step367364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287062 : Forces 13 101 13 [1,3,0,5,10,7,11,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step197671 : Forces 13 101 12 [1,3,0,5,10,7,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step287059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287061⟩, True.intro⟩, step287062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287063 : Forces 13 101 13 [1,3,0,5,10,7,0,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step287064 : Forces 13 101 13 [1,3,12,5,10,7,0,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step367367 : Forces 13 101 14 [1,3,0,5,10,7,12,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367368 : Forces 13 101 14 [1,3,13,5,10,7,12,11,9,0,6,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step367369 : Forces 13 101 14 [1,3,0,5,10,7,12,11,9,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step287065 : Forces 13 101 13 [1,3,0,5,10,7,12,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step367367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287066 : Forces 13 101 13 [1,3,0,5,10,7,0,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step197672 : Forces 13 101 12 [1,3,0,5,10,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step287063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287065⟩, True.intro⟩, True.intro⟩, step287066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197673 : Forces 13 101 12 [1,3,0,5,10,7,0,0,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step123910 : Forces 13 101 11 [1,3,0,5,10,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step197669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197671⟩, step197672⟩, True.intro⟩, step197673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197674 : Forces 13 101 12 [1,3,0,5,0,7,10,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step197675 : Forces 13 101 12 [1,3,11,5,0,7,10,0,9,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step287067 : Forces 13 101 13 [1,3,0,5,11,7,10,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287068 : Forces 13 101 13 [1,3,12,5,11,7,10,0,9,0,6,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step367370 : Forces 13 101 14 [1,3,0,5,11,7,10,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367371 : Forces 13 101 14 [1,3,13,5,11,7,10,12,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step367372 : Forces 13 101 14 [1,3,0,5,11,7,10,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step287069 : Forces 13 101 13 [1,3,0,5,11,7,10,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step367370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287070 : Forces 13 101 13 [1,3,0,5,11,7,10,0,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step197676 : Forces 13 101 12 [1,3,0,5,11,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step287067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287069⟩, True.intro⟩, step287070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287071 : Forces 13 101 13 [1,3,0,5,0,7,10,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287072 : Forces 13 101 13 [1,3,12,5,0,7,10,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step287073 : Forces 13 101 13 [1,3,0,5,12,7,10,11,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step287074 : Forces 13 101 13 [1,3,0,5,0,7,10,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step197677 : Forces 13 101 12 [1,3,0,5,0,7,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step287071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287072⟩, True.intro⟩, step287073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197678 : Forces 13 101 12 [1,3,0,5,0,7,10,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step123911 : Forces 13 101 11 [1,3,0,5,0,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step197674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197675⟩, True.intro⟩, step197676⟩, True.intro⟩, True.intro⟩, step197677⟩, True.intro⟩, step197678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197679 : Forces 13 101 12 [1,3,0,5,0,7,0,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197680 : Forces 13 101 12 [1,3,11,5,0,7,0,10,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step287075 : Forces 13 101 13 [1,3,0,5,11,7,0,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step287076 : Forces 13 101 13 [1,3,12,5,11,7,0,10,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step287077 : Forces 13 101 13 [1,3,0,5,11,7,12,10,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step287078 : Forces 13 101 13 [1,3,0,5,11,7,0,10,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step197681 : Forces 13 101 12 [1,3,0,5,11,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step287075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287077⟩, True.intro⟩, True.intro⟩, step287078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287079 : Forces 13 101 13 [1,3,0,5,0,7,11,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287080 : Forces 13 101 13 [1,3,12,5,0,7,11,10,9,0,6,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step287081 : Forces 13 101 13 [1,3,0,5,12,7,11,10,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step287082 : Forces 13 101 13 [1,3,0,5,0,7,11,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step197682 : Forces 13 101 12 [1,3,0,5,0,7,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step287079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287080⟩, True.intro⟩, step287081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197683 : Forces 13 101 12 [1,3,0,5,0,7,0,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step123912 : Forces 13 101 11 [1,3,0,5,0,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step197679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197680⟩, True.intro⟩, step197681⟩, True.intro⟩, step197682⟩, True.intro⟩, True.intro⟩, step197683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197684 : Forces 13 101 12 [1,3,0,5,0,7,0,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197685 : Forces 13 101 12 [1,3,11,5,0,7,0,0,9,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197686 : Forces 13 101 12 [1,3,0,5,11,7,0,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step197687 : Forces 13 101 12 [1,3,0,5,0,7,11,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step287083 : Forces 13 101 13 [1,3,0,5,0,7,0,11,9,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step287084 : Forces 13 101 13 [1,3,12,5,0,7,0,11,9,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step287085 : Forces 13 101 13 [1,3,0,5,12,7,0,11,9,10,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step287086 : Forces 13 101 13 [1,3,0,5,0,7,12,11,9,10,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step197688 : Forces 13 101 12 [1,3,0,5,0,7,0,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step287083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287084⟩, True.intro⟩, step287085⟩, True.intro⟩, step287086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123913 : Forces 13 101 11 [1,3,0,5,0,7,0,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step197684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197685⟩, True.intro⟩, step197686⟩, True.intro⟩, step197687⟩, step197688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67755 : Forces 13 101 10 [1,3,0,5,0,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step123908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123909⟩, True.intro⟩, step123910⟩, True.intro⟩, step123911⟩, step123912⟩, True.intro⟩, step123913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123914 : Forces 13 101 11 [1,3,0,5,0,7,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123915 : Forces 13 101 11 [1,3,10,5,0,7,0,0,0,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123916 : Forces 13 101 11 [1,3,0,5,10,7,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step123917 : Forces 13 101 11 [1,3,0,5,0,7,10,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step197689 : Forces 13 101 12 [1,3,0,5,0,7,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197690 : Forces 13 101 12 [1,3,11,5,0,7,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step287087 : Forces 13 101 13 [1,3,0,5,11,7,0,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step287088 : Forces 13 101 13 [1,3,12,5,11,7,0,10,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step367373 : Forces 13 101 14 [1,3,0,5,11,7,12,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step367374 : Forces 13 101 14 [1,3,13,5,11,7,12,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367375 : Forces 13 101 14 [1,3,0,5,11,7,12,10,13,9,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step287089 : Forces 13 101 13 [1,3,0,5,11,7,12,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step367373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367376 : Forces 13 101 14 [1,3,0,5,11,7,0,10,12,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step367377 : Forces 13 101 14 [1,3,13,5,11,7,0,10,12,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367378 : Forces 13 101 14 [1,3,0,5,11,7,13,10,12,9,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step287090 : Forces 13 101 13 [1,3,0,5,11,7,0,10,12,9,6,2] [] Required := by
  refine splitGap ?_ step367376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197691 : Forces 13 101 12 [1,3,0,5,11,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step287087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287089⟩, True.intro⟩, step287090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287091 : Forces 13 101 13 [1,3,0,5,0,7,11,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step287092 : Forces 13 101 13 [1,3,12,5,0,7,11,10,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step287093 : Forces 13 101 13 [1,3,0,5,12,7,11,10,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step287094 : Forces 13 101 13 [1,3,0,5,0,7,11,10,12,9,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step197692 : Forces 13 101 12 [1,3,0,5,0,7,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step287091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287092⟩, True.intro⟩, step287093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287095 : Forces 13 101 13 [1,3,0,5,0,7,0,10,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step287096 : Forces 13 101 13 [1,3,12,5,0,7,0,10,11,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step287097 : Forces 13 101 13 [1,3,0,5,12,7,0,10,11,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step367379 : Forces 13 101 14 [1,3,0,5,0,7,12,10,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step367380 : Forces 13 101 14 [1,3,13,5,0,7,12,10,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367381 : Forces 13 101 14 [1,3,0,5,13,7,12,10,11,9,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step287098 : Forces 13 101 13 [1,3,0,5,0,7,12,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step367379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367380⟩, True.intro⟩, step367381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197693 : Forces 13 101 12 [1,3,0,5,0,7,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step287095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287096⟩, True.intro⟩, step287097⟩, True.intro⟩, step287098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123918 : Forces 13 101 11 [1,3,0,5,0,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step197689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197690⟩, True.intro⟩, step197691⟩, True.intro⟩, step197692⟩, True.intro⟩, step197693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197694 : Forces 13 101 12 [1,3,0,5,0,7,0,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197695 : Forces 13 101 12 [1,3,11,5,0,7,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step287099 : Forces 13 101 13 [1,3,0,5,11,7,0,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step287100 : Forces 13 101 13 [1,3,12,5,11,7,0,0,10,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step287101 : Forces 13 101 13 [1,3,0,5,11,7,12,0,10,9,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step367382 : Forces 13 101 14 [1,3,0,5,11,7,0,12,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step367383 : Forces 13 101 14 [1,3,13,5,11,7,0,12,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367384 : Forces 13 101 14 [1,3,0,5,11,7,13,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step287102 : Forces 13 101 13 [1,3,0,5,11,7,0,12,10,9,6,2] [] Required := by
  refine splitGap ?_ step367382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197696 : Forces 13 101 12 [1,3,0,5,11,7,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step287099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287101⟩, step287102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287103 : Forces 13 101 13 [1,3,0,5,0,7,11,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step287104 : Forces 13 101 13 [1,3,12,5,0,7,11,0,10,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step287105 : Forces 13 101 13 [1,3,0,5,12,7,11,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step367385 : Forces 13 101 14 [1,3,0,5,0,7,11,12,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step367386 : Forces 13 101 14 [1,3,13,5,0,7,11,12,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367387 : Forces 13 101 14 [1,3,0,5,13,7,11,12,10,9,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step287106 : Forces 13 101 13 [1,3,0,5,0,7,11,12,10,9,6,2] [] Required := by
  refine splitGap ?_ step367385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367386⟩, True.intro⟩, step367387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197697 : Forces 13 101 12 [1,3,0,5,0,7,11,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step287103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287104⟩, True.intro⟩, step287105⟩, True.intro⟩, True.intro⟩, step287106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287107 : Forces 13 101 13 [1,3,0,5,0,7,0,11,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step287108 : Forces 13 101 13 [1,3,12,5,0,7,0,11,10,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step287109 : Forces 13 101 13 [1,3,0,5,12,7,0,11,10,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step287110 : Forces 13 101 13 [1,3,0,5,0,7,12,11,10,9,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step197698 : Forces 13 101 12 [1,3,0,5,0,7,0,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step287107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287108⟩, True.intro⟩, step287109⟩, True.intro⟩, step287110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123919 : Forces 13 101 11 [1,3,0,5,0,7,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step197694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197695⟩, True.intro⟩, step197696⟩, True.intro⟩, step197697⟩, step197698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67756 : Forces 13 101 10 [1,3,0,5,0,7,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step123914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123915⟩, True.intro⟩, step123916⟩, True.intro⟩, step123917⟩, step123918⟩, step123919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31906 : Forces 13 101 9 [1,3,0,5,0,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step67750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67751⟩, True.intro⟩, step67752⟩, True.intro⟩, step67753⟩, step67754⟩, step67755⟩, step67756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14382 : Forces 13 101 8 [1,3,0,5,0,7,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step31906
  decide +kernel

end Pure13L101
