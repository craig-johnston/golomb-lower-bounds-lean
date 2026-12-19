import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24510 : Forces 13 101 9 [1,2,0,0,6,7,0,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step24511 : Forces 13 101 9 [1,2,8,0,6,7,0,0,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x55344739c2108)] ?_
  decide +kernel

theorem step106263 : Forces 13 101 11 [1,2,0,8,6,7,0,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step106264 : Forces 13 101 11 [1,2,10,8,6,7,0,0,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step171684 : Forces 13 101 12 [1,2,0,8,6,7,10,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step171685 : Forces 13 101 12 [1,2,11,8,6,7,10,0,0,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step171686 : Forces 13 101 12 [1,2,0,8,6,7,10,11,0,0,5,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step259465 : Forces 13 101 13 [1,2,0,8,6,7,10,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259466 : Forces 13 101 13 [1,2,12,8,6,7,10,0,11,0,5,4] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step259467 : Forces 13 101 13 [1,2,0,8,6,7,10,12,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step259468 : Forces 13 101 13 [1,2,0,8,6,7,10,0,11,12,5,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step171687 : Forces 13 101 12 [1,2,0,8,6,7,10,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step259465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259467⟩, True.intro⟩, step259468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259469 : Forces 13 101 13 [1,2,0,8,6,7,10,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step259470 : Forces 13 101 13 [1,2,12,8,6,7,10,0,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step432658 : Forces 13 101 16 [1,2,0,8,6,7,10,12,0,11,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432659 : Forces 13 101 16 [1,2,15,8,6,7,10,12,0,11,5,4] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step432660 : Forces 13 101 16 [1,2,0,8,6,7,10,12,15,11,5,4] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step405219 : Forces 13 101 15 [1,2,0,8,6,7,10,12,0,11,5,4] [] Required := by
  refine splitGap ?_ step432658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351813 : Forces 13 101 14 [1,2,0,8,6,7,10,12,0,11,5,4] [] Required := by
  refine advance 3 5 ?_ step405219
  decide +kernel

theorem step259471 : Forces 13 101 13 [1,2,0,8,6,7,10,12,0,11,5,4] [] Required := by
  refine advance 4 6 ?_ step351813
  decide +kernel

theorem step259472 : Forces 13 101 13 [1,2,0,8,6,7,10,0,12,11,5,4] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step171688 : Forces 13 101 12 [1,2,0,8,6,7,10,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step259469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259471⟩, step259472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106265 : Forces 13 101 11 [1,2,0,8,6,7,10,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step171684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171686⟩, step171687⟩, step171688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106266 : Forces 13 101 11 [1,2,0,8,6,7,0,10,0,0,5,4] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0992730839441c834618830c2),(834,p 0x5c94a439ce),(833,p 0x5494a439ce)] ?_
  decide +kernel

theorem step171689 : Forces 13 101 12 [1,2,0,8,6,7,0,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step171690 : Forces 13 101 12 [1,2,11,8,6,7,0,0,10,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step259473 : Forces 13 101 13 [1,2,0,8,6,7,11,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259474 : Forces 13 101 13 [1,2,12,8,6,7,11,0,10,0,5,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step259475 : Forces 13 101 13 [1,2,0,8,6,7,11,12,10,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step259476 : Forces 13 101 13 [1,2,0,8,6,7,11,0,10,12,5,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step171691 : Forces 13 101 12 [1,2,0,8,6,7,11,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step259473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259475⟩, True.intro⟩, step259476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171692 : Forces 13 101 12 [1,2,0,8,6,7,0,11,10,0,5,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step171693 : Forces 13 101 12 [1,2,0,8,6,7,0,0,10,11,5,4] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step106267 : Forces 13 101 11 [1,2,0,8,6,7,0,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step171689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171691⟩, step171692⟩, True.intro⟩, step171693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106268 : Forces 13 101 11 [1,2,0,8,6,7,0,0,0,10,5,4] [] Required := by
  refine priced 9998 [(833,p 0xcae990730839439c834618830c2),(3334,p 0x9a239ce)] ?_
  decide +kernel

theorem step54961 : Forces 13 101 10 [1,2,0,8,6,7,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106265⟩, step106266⟩, step106267⟩, step106268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24512 : Forces 13 101 9 [1,2,0,8,6,7,0,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54961
  decide +kernel

theorem step106269 : Forces 13 101 11 [1,2,0,0,6,7,8,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step106270 : Forces 13 101 11 [1,2,10,0,6,7,8,0,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step171694 : Forces 13 101 12 [1,2,0,10,6,7,8,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step171695 : Forces 13 101 12 [1,2,11,10,6,7,8,0,0,0,5,4] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step259477 : Forces 13 101 13 [1,2,0,10,6,7,8,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259478 : Forces 13 101 13 [1,2,12,10,6,7,8,11,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step259479 : Forces 13 101 13 [1,2,0,10,6,7,8,11,12,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step259480 : Forces 13 101 13 [1,2,0,10,6,7,8,11,0,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step171696 : Forces 13 101 12 [1,2,0,10,6,7,8,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step259477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259479⟩, step259480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259481 : Forces 13 101 13 [1,2,0,10,6,7,8,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259482 : Forces 13 101 13 [1,2,12,10,6,7,8,0,11,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step259483 : Forces 13 101 13 [1,2,0,10,6,7,8,12,11,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step259484 : Forces 13 101 13 [1,2,0,10,6,7,8,0,11,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step171697 : Forces 13 101 12 [1,2,0,10,6,7,8,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step259481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259483⟩, True.intro⟩, step259484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171698 : Forces 13 101 12 [1,2,0,10,6,7,8,0,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106271 : Forces 13 101 11 [1,2,0,10,6,7,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step171694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171696⟩, step171697⟩, step171698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171699 : Forces 13 101 12 [1,2,0,0,6,7,8,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step171700 : Forces 13 101 12 [1,2,11,0,6,7,8,10,0,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step259485 : Forces 13 101 13 [1,2,0,11,6,7,8,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259486 : Forces 13 101 13 [1,2,12,11,6,7,8,10,0,0,5,4] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step405220 : Forces 13 101 15 [1,2,0,11,6,7,8,10,12,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405221 : Forces 13 101 15 [1,2,14,11,6,7,8,10,12,0,5,4] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step405222 : Forces 13 101 15 [1,2,0,11,6,7,8,10,12,14,5,4] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step351814 : Forces 13 101 14 [1,2,0,11,6,7,8,10,12,0,5,4] [] Required := by
  refine splitGap ?_ step405220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259487 : Forces 13 101 13 [1,2,0,11,6,7,8,10,12,0,5,4] [] Required := by
  refine advance 4 6 ?_ step351814
  decide +kernel

theorem step259488 : Forces 13 101 13 [1,2,0,11,6,7,8,10,0,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step171701 : Forces 13 101 12 [1,2,0,11,6,7,8,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step259485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259487⟩, step259488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171702 : Forces 13 101 12 [1,2,0,0,6,7,8,10,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step171703 : Forces 13 101 12 [1,2,0,0,6,7,8,10,0,11,5,4] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step106272 : Forces 13 101 11 [1,2,0,0,6,7,8,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step171699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171700⟩, step171701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171702⟩, step171703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171704 : Forces 13 101 12 [1,2,0,0,6,7,8,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step171705 : Forces 13 101 12 [1,2,11,0,6,7,8,0,10,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step259489 : Forces 13 101 13 [1,2,0,11,6,7,8,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259490 : Forces 13 101 13 [1,2,12,11,6,7,8,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step405223 : Forces 13 101 15 [1,2,0,11,6,7,8,12,10,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405224 : Forces 13 101 15 [1,2,14,11,6,7,8,12,10,0,5,4] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step405225 : Forces 13 101 15 [1,2,0,11,6,7,8,12,10,14,5,4] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step351815 : Forces 13 101 14 [1,2,0,11,6,7,8,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step405223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259491 : Forces 13 101 13 [1,2,0,11,6,7,8,12,10,0,5,4] [] Required := by
  refine advance 4 6 ?_ step351815
  decide +kernel

theorem step259492 : Forces 13 101 13 [1,2,0,11,6,7,8,0,10,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step171706 : Forces 13 101 12 [1,2,0,11,6,7,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step259489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259491⟩, True.intro⟩, step259492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171707 : Forces 13 101 12 [1,2,0,0,6,7,8,11,10,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step171708 : Forces 13 101 12 [1,2,0,0,6,7,8,0,10,11,5,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step106273 : Forces 13 101 11 [1,2,0,0,6,7,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step171704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171705⟩, step171706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171707⟩, True.intro⟩, step171708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106274 : Forces 13 101 11 [1,2,0,0,6,7,8,0,0,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step54962 : Forces 13 101 10 [1,2,0,0,6,7,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106270⟩, step106271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106272⟩, step106273⟩, step106274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24513 : Forces 13 101 9 [1,2,0,0,6,7,8,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54962
  decide +kernel

theorem step106275 : Forces 13 101 11 [1,2,0,0,6,7,0,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step106276 : Forces 13 101 11 [1,2,10,0,6,7,0,8,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step171709 : Forces 13 101 12 [1,2,0,10,6,7,0,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171710 : Forces 13 101 12 [1,2,11,10,6,7,0,8,0,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step259493 : Forces 13 101 13 [1,2,0,10,6,7,11,8,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259494 : Forces 13 101 13 [1,2,12,10,6,7,11,8,0,0,5,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step259495 : Forces 13 101 13 [1,2,0,10,6,7,11,8,12,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step405226 : Forces 13 101 15 [1,2,0,10,6,7,11,8,0,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405227 : Forces 13 101 15 [1,2,14,10,6,7,11,8,0,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step405228 : Forces 13 101 15 [1,2,0,10,6,7,11,8,14,12,5,4] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step351816 : Forces 13 101 14 [1,2,0,10,6,7,11,8,0,12,5,4] [] Required := by
  refine splitGap ?_ step405226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259496 : Forces 13 101 13 [1,2,0,10,6,7,11,8,0,12,5,4] [] Required := by
  refine advance 4 6 ?_ step351816
  decide +kernel

theorem step171711 : Forces 13 101 12 [1,2,0,10,6,7,11,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step259493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259495⟩, step259496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259497 : Forces 13 101 13 [1,2,0,10,6,7,0,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259498 : Forces 13 101 13 [1,2,12,10,6,7,0,8,11,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step259499 : Forces 13 101 13 [1,2,0,10,6,7,12,8,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step259500 : Forces 13 101 13 [1,2,0,10,6,7,0,8,11,12,5,4] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step171712 : Forces 13 101 12 [1,2,0,10,6,7,0,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step259497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259499⟩, True.intro⟩, True.intro⟩, step259500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171713 : Forces 13 101 12 [1,2,0,10,6,7,0,8,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106277 : Forces 13 101 11 [1,2,0,10,6,7,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step171709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171711⟩, True.intro⟩, step171712⟩, step171713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171714 : Forces 13 101 12 [1,2,0,0,6,7,10,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step171715 : Forces 13 101 12 [1,2,11,0,6,7,10,8,0,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step171716 : Forces 13 101 12 [1,2,0,11,6,7,10,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step259501 : Forces 13 101 13 [1,2,0,0,6,7,10,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step259502 : Forces 13 101 13 [1,2,12,0,6,7,10,8,11,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step259503 : Forces 13 101 13 [1,2,0,12,6,7,10,8,11,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259504 : Forces 13 101 13 [1,2,0,0,6,7,10,8,11,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step171717 : Forces 13 101 12 [1,2,0,0,6,7,10,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step259501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259502⟩, step259503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259505 : Forces 13 101 13 [1,2,0,0,6,7,10,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step259506 : Forces 13 101 13 [1,2,12,0,6,7,10,8,0,11,5,4] [] Required := by
  refine priced 5 [(1,p 0x5494a02908),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step259507 : Forces 13 101 13 [1,2,0,12,6,7,10,8,0,11,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259508 : Forces 13 101 13 [1,2,0,0,6,7,10,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step171718 : Forces 13 101 12 [1,2,0,0,6,7,10,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step259505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259506⟩, step259507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106278 : Forces 13 101 11 [1,2,0,0,6,7,10,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step171714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171715⟩, step171716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171717⟩, step171718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171719 : Forces 13 101 12 [1,2,0,0,6,7,0,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step171720 : Forces 13 101 12 [1,2,11,0,6,7,0,8,10,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step259509 : Forces 13 101 13 [1,2,0,11,6,7,0,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259510 : Forces 13 101 13 [1,2,12,11,6,7,0,8,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step405229 : Forces 13 101 15 [1,2,0,11,6,7,12,8,10,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405230 : Forces 13 101 15 [1,2,14,11,6,7,12,8,10,0,5,4] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step405231 : Forces 13 101 15 [1,2,0,11,6,7,12,8,10,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step351817 : Forces 13 101 14 [1,2,0,11,6,7,12,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step405229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259511 : Forces 13 101 13 [1,2,0,11,6,7,12,8,10,0,5,4] [] Required := by
  refine advance 4 6 ?_ step351817
  decide +kernel

theorem step259512 : Forces 13 101 13 [1,2,0,11,6,7,0,8,10,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step171721 : Forces 13 101 12 [1,2,0,11,6,7,0,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step259509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259511⟩, True.intro⟩, True.intro⟩, step259512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171722 : Forces 13 101 12 [1,2,0,0,6,7,11,8,10,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step259513 : Forces 13 101 13 [1,2,0,0,6,7,0,8,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step259514 : Forces 13 101 13 [1,2,12,0,6,7,0,8,10,11,5,4] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step259515 : Forces 13 101 13 [1,2,0,12,6,7,0,8,10,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step259516 : Forces 13 101 13 [1,2,0,0,6,7,12,8,10,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step171723 : Forces 13 101 12 [1,2,0,0,6,7,0,8,10,11,5,4] [] Required := by
  refine splitGap ?_ step259513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259514⟩, step259515⟩, True.intro⟩, True.intro⟩, step259516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106279 : Forces 13 101 11 [1,2,0,0,6,7,0,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step171719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171720⟩, step171721⟩, True.intro⟩, True.intro⟩, step171722⟩, True.intro⟩, True.intro⟩, step171723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171724 : Forces 13 101 12 [1,2,0,0,6,7,0,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step171725 : Forces 13 101 12 [1,2,11,0,6,7,0,8,0,10,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step259517 : Forces 13 101 13 [1,2,0,11,6,7,0,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step259518 : Forces 13 101 13 [1,2,12,11,6,7,0,8,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259519 : Forces 13 101 13 [1,2,0,11,6,7,12,8,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step405232 : Forces 13 101 15 [1,2,0,11,6,7,0,8,12,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step405233 : Forces 13 101 15 [1,2,14,11,6,7,0,8,12,10,5,4] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step405234 : Forces 13 101 15 [1,2,0,11,6,7,14,8,12,10,5,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step351818 : Forces 13 101 14 [1,2,0,11,6,7,0,8,12,10,5,4] [] Required := by
  refine splitGap ?_ step405232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259520 : Forces 13 101 13 [1,2,0,11,6,7,0,8,12,10,5,4] [] Required := by
  refine advance 4 6 ?_ step351818
  decide +kernel

theorem step171726 : Forces 13 101 12 [1,2,0,11,6,7,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step259517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259519⟩, True.intro⟩, step259520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171727 : Forces 13 101 12 [1,2,0,0,6,7,11,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step171728 : Forces 13 101 12 [1,2,0,0,6,7,0,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106280 : Forces 13 101 11 [1,2,0,0,6,7,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step171724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171725⟩, step171726⟩, True.intro⟩, True.intro⟩, step171727⟩, True.intro⟩, step171728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54963 : Forces 13 101 10 [1,2,0,0,6,7,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step106275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106276⟩, step106277⟩, True.intro⟩, True.intro⟩, step106278⟩, True.intro⟩, step106279⟩, step106280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24514 : Forces 13 101 9 [1,2,0,0,6,7,0,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54963
  decide +kernel

theorem step106281 : Forces 13 101 11 [1,2,0,0,6,7,0,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step106282 : Forces 13 101 11 [1,2,10,0,6,7,0,0,8,0,5,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step171729 : Forces 13 101 12 [1,2,0,10,6,7,0,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step171730 : Forces 13 101 12 [1,2,11,10,6,7,0,0,8,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step259521 : Forces 13 101 13 [1,2,0,10,6,7,11,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259522 : Forces 13 101 13 [1,2,12,10,6,7,11,0,8,0,5,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step259523 : Forces 13 101 13 [1,2,0,10,6,7,11,12,8,0,5,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step405235 : Forces 13 101 15 [1,2,0,10,6,7,11,0,8,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step405236 : Forces 13 101 15 [1,2,14,10,6,7,11,0,8,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step405237 : Forces 13 101 15 [1,2,0,10,6,7,11,14,8,12,5,4] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step351819 : Forces 13 101 14 [1,2,0,10,6,7,11,0,8,12,5,4] [] Required := by
  refine splitGap ?_ step405235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259524 : Forces 13 101 13 [1,2,0,10,6,7,11,0,8,12,5,4] [] Required := by
  refine advance 4 6 ?_ step351819
  decide +kernel

theorem step171731 : Forces 13 101 12 [1,2,0,10,6,7,11,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step259521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259523⟩, True.intro⟩, step259524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259525 : Forces 13 101 13 [1,2,0,10,6,7,0,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259526 : Forces 13 101 13 [1,2,12,10,6,7,0,11,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step259527 : Forces 13 101 13 [1,2,0,10,6,7,12,11,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step405238 : Forces 13 101 15 [1,2,0,10,6,7,0,11,8,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step405239 : Forces 13 101 15 [1,2,14,10,6,7,0,11,8,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step405240 : Forces 13 101 15 [1,2,0,10,6,7,14,11,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step351820 : Forces 13 101 14 [1,2,0,10,6,7,0,11,8,12,5,4] [] Required := by
  refine splitGap ?_ step405238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259528 : Forces 13 101 13 [1,2,0,10,6,7,0,11,8,12,5,4] [] Required := by
  refine advance 4 6 ?_ step351820
  decide +kernel

theorem step171732 : Forces 13 101 12 [1,2,0,10,6,7,0,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step259525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259527⟩, True.intro⟩, True.intro⟩, step259528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171733 : Forces 13 101 12 [1,2,0,10,6,7,0,0,8,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106283 : Forces 13 101 11 [1,2,0,10,6,7,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step171729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171731⟩, step171732⟩, True.intro⟩, step171733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171734 : Forces 13 101 12 [1,2,0,0,6,7,10,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step171735 : Forces 13 101 12 [1,2,11,0,6,7,10,0,8,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step171736 : Forces 13 101 12 [1,2,0,11,6,7,10,0,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step259529 : Forces 13 101 13 [1,2,0,0,6,7,10,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444634 : Forces 13 101 17 [1,2,12,0,6,7,10,11,8,0,5,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444635 : Forces 13 101 17 [1,2,12,16,6,7,10,11,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step444636 : Forces 13 101 17 [1,2,12,0,6,7,10,11,8,16,5,4] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step432661 : Forces 13 101 16 [1,2,12,0,6,7,10,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step444634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405241 : Forces 13 101 15 [1,2,12,0,6,7,10,11,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step432661
  decide +kernel

theorem step351821 : Forces 13 101 14 [1,2,12,0,6,7,10,11,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step405241
  decide +kernel

theorem step259530 : Forces 13 101 13 [1,2,12,0,6,7,10,11,8,0,5,4] [] Required := by
  refine advance 4 6 ?_ step351821
  decide +kernel

theorem step405242 : Forces 13 101 15 [1,2,0,12,6,7,10,11,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405243 : Forces 13 101 15 [1,2,14,12,6,7,10,11,8,0,5,4] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step405244 : Forces 13 101 15 [1,2,0,12,6,7,10,11,8,14,5,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step351822 : Forces 13 101 14 [1,2,0,12,6,7,10,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step405242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259531 : Forces 13 101 13 [1,2,0,12,6,7,10,11,8,0,5,4] [] Required := by
  refine advance 4 6 ?_ step351822
  decide +kernel

theorem step259532 : Forces 13 101 13 [1,2,0,0,6,7,10,11,8,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step171737 : Forces 13 101 12 [1,2,0,0,6,7,10,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step259529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259530⟩, step259531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259533 : Forces 13 101 13 [1,2,0,0,6,7,10,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step259534 : Forces 13 101 13 [1,2,12,0,6,7,10,0,8,11,5,4] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step405245 : Forces 13 101 15 [1,2,0,12,6,7,10,0,8,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step405246 : Forces 13 101 15 [1,2,14,12,6,7,10,0,8,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step405247 : Forces 13 101 15 [1,2,0,12,6,7,10,14,8,11,5,4] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step351823 : Forces 13 101 14 [1,2,0,12,6,7,10,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step405245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259535 : Forces 13 101 13 [1,2,0,12,6,7,10,0,8,11,5,4] [] Required := by
  refine advance 4 6 ?_ step351823
  decide +kernel

theorem step259536 : Forces 13 101 13 [1,2,0,0,6,7,10,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step171738 : Forces 13 101 12 [1,2,0,0,6,7,10,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step259533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259534⟩, step259535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106284 : Forces 13 101 11 [1,2,0,0,6,7,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step171734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171735⟩, step171736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171737⟩, True.intro⟩, step171738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171739 : Forces 13 101 12 [1,2,0,0,6,7,0,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step171740 : Forces 13 101 12 [1,2,11,0,6,7,0,10,8,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step259537 : Forces 13 101 13 [1,2,0,11,6,7,0,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259538 : Forces 13 101 13 [1,2,12,11,6,7,0,10,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step405248 : Forces 13 101 15 [1,2,0,11,6,7,12,10,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405249 : Forces 13 101 15 [1,2,14,11,6,7,12,10,8,0,5,4] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step405250 : Forces 13 101 15 [1,2,0,11,6,7,12,10,8,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step351824 : Forces 13 101 14 [1,2,0,11,6,7,12,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step405248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259539 : Forces 13 101 13 [1,2,0,11,6,7,12,10,8,0,5,4] [] Required := by
  refine advance 4 6 ?_ step351824
  decide +kernel

theorem step259540 : Forces 13 101 13 [1,2,0,11,6,7,0,10,8,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step171741 : Forces 13 101 12 [1,2,0,11,6,7,0,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step259537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259539⟩, True.intro⟩, True.intro⟩, step259540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171742 : Forces 13 101 12 [1,2,0,0,6,7,11,10,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step259541 : Forces 13 101 13 [1,2,0,0,6,7,0,10,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step259542 : Forces 13 101 13 [1,2,12,0,6,7,0,10,8,11,5,4] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step259543 : Forces 13 101 13 [1,2,0,12,6,7,0,10,8,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step259544 : Forces 13 101 13 [1,2,0,0,6,7,12,10,8,11,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step171743 : Forces 13 101 12 [1,2,0,0,6,7,0,10,8,11,5,4] [] Required := by
  refine splitGap ?_ step259541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259542⟩, step259543⟩, True.intro⟩, True.intro⟩, step259544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106285 : Forces 13 101 11 [1,2,0,0,6,7,0,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step171739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171740⟩, step171741⟩, True.intro⟩, True.intro⟩, step171742⟩, True.intro⟩, True.intro⟩, step171743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171744 : Forces 13 101 12 [1,2,0,0,6,7,0,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step171745 : Forces 13 101 12 [1,2,11,0,6,7,0,0,8,10,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step259545 : Forces 13 101 13 [1,2,0,11,6,7,0,0,8,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step259546 : Forces 13 101 13 [1,2,12,11,6,7,0,0,8,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259547 : Forces 13 101 13 [1,2,0,11,6,7,12,0,8,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step405251 : Forces 13 101 15 [1,2,0,11,6,7,0,12,8,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step405252 : Forces 13 101 15 [1,2,14,11,6,7,0,12,8,10,5,4] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step405253 : Forces 13 101 15 [1,2,0,11,6,7,14,12,8,10,5,4] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step351825 : Forces 13 101 14 [1,2,0,11,6,7,0,12,8,10,5,4] [] Required := by
  refine splitGap ?_ step405251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259548 : Forces 13 101 13 [1,2,0,11,6,7,0,12,8,10,5,4] [] Required := by
  refine advance 4 6 ?_ step351825
  decide +kernel

theorem step171746 : Forces 13 101 12 [1,2,0,11,6,7,0,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step259545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259547⟩, step259548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171747 : Forces 13 101 12 [1,2,0,0,6,7,11,0,8,10,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step171748 : Forces 13 101 12 [1,2,0,0,6,7,0,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106286 : Forces 13 101 11 [1,2,0,0,6,7,0,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step171744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171745⟩, step171746⟩, True.intro⟩, True.intro⟩, step171747⟩, step171748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54964 : Forces 13 101 10 [1,2,0,0,6,7,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step106281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106282⟩, step106283⟩, True.intro⟩, True.intro⟩, step106284⟩, step106285⟩, True.intro⟩, step106286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24515 : Forces 13 101 9 [1,2,0,0,6,7,0,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54964
  decide +kernel

theorem step24516 : Forces 13 101 9 [1,2,0,0,6,7,0,0,0,8,5,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step11048 : Forces 13 101 8 [1,2,0,0,6,7,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step24510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24511⟩, step24512⟩, True.intro⟩, True.intro⟩, step24513⟩, step24514⟩, step24515⟩, step24516⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
