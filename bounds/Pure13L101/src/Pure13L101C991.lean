import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step131500 : Forces 13 101 11 [1,3,0,8,6,9,0,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step131501 : Forces 13 101 11 [1,3,10,8,6,9,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step206508 : Forces 13 101 12 [1,3,0,8,6,9,10,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step206509 : Forces 13 101 12 [1,3,11,8,6,9,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step297823 : Forces 13 101 13 [1,3,0,8,6,9,10,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297824 : Forces 13 101 13 [1,3,12,8,6,9,10,11,0,0,5,2] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step297825 : Forces 13 101 13 [1,3,0,8,6,9,10,11,12,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step297826 : Forces 13 101 13 [1,3,0,8,6,9,10,11,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206510 : Forces 13 101 12 [1,3,0,8,6,9,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step297823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297825⟩, step297826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297827 : Forces 13 101 13 [1,3,0,8,6,9,10,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297828 : Forces 13 101 13 [1,3,12,8,6,9,10,0,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step297829 : Forces 13 101 13 [1,3,0,8,6,9,10,12,11,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step297830 : Forces 13 101 13 [1,3,0,8,6,9,10,0,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206511 : Forces 13 101 12 [1,3,0,8,6,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step297827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297829⟩, True.intro⟩, step297830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297831 : Forces 13 101 13 [1,3,0,8,6,9,10,0,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step297832 : Forces 13 101 13 [1,3,12,8,6,9,10,0,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step374457 : Forces 13 101 14 [1,3,0,8,6,9,10,12,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374458 : Forces 13 101 14 [1,3,13,8,6,9,10,12,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374459 : Forces 13 101 14 [1,3,0,8,6,9,10,12,13,11,5,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step297833 : Forces 13 101 13 [1,3,0,8,6,9,10,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step374457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297834 : Forces 13 101 13 [1,3,0,8,6,9,10,0,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step206512 : Forces 13 101 12 [1,3,0,8,6,9,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step297831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297833⟩, step297834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131502 : Forces 13 101 11 [1,3,0,8,6,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step206508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206510⟩, step206511⟩, step206512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206513 : Forces 13 101 12 [1,3,0,8,6,9,0,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step206514 : Forces 13 101 12 [1,3,11,8,6,9,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step297835 : Forces 13 101 13 [1,3,0,8,6,9,11,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297836 : Forces 13 101 13 [1,3,12,8,6,9,11,10,0,0,5,2] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step374460 : Forces 13 101 14 [1,3,0,8,6,9,11,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374461 : Forces 13 101 14 [1,3,13,8,6,9,11,10,12,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step374462 : Forces 13 101 14 [1,3,0,8,6,9,11,10,12,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step297837 : Forces 13 101 13 [1,3,0,8,6,9,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step374460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374463 : Forces 13 101 14 [1,3,0,8,6,9,11,10,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374464 : Forces 13 101 14 [1,3,13,8,6,9,11,10,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374465 : Forces 13 101 14 [1,3,0,8,6,9,11,10,13,12,5,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step297838 : Forces 13 101 13 [1,3,0,8,6,9,11,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step374463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206515 : Forces 13 101 12 [1,3,0,8,6,9,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step297835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297837⟩, step297838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297839 : Forces 13 101 13 [1,3,0,8,6,9,0,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297840 : Forces 13 101 13 [1,3,12,8,6,9,0,10,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step297841 : Forces 13 101 13 [1,3,0,8,6,9,12,10,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step297842 : Forces 13 101 13 [1,3,0,8,6,9,0,10,11,12,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step206516 : Forces 13 101 12 [1,3,0,8,6,9,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step297839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297841⟩, True.intro⟩, True.intro⟩, step297842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297843 : Forces 13 101 13 [1,3,0,8,6,9,0,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step297844 : Forces 13 101 13 [1,3,12,8,6,9,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step374466 : Forces 13 101 14 [1,3,0,8,6,9,12,10,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374467 : Forces 13 101 14 [1,3,13,8,6,9,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374468 : Forces 13 101 14 [1,3,0,8,6,9,12,10,13,11,5,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step297845 : Forces 13 101 13 [1,3,0,8,6,9,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step374466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297846 : Forces 13 101 13 [1,3,0,8,6,9,0,10,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step206517 : Forces 13 101 12 [1,3,0,8,6,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step297843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297845⟩, True.intro⟩, step297846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131503 : Forces 13 101 11 [1,3,0,8,6,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step206513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206515⟩, True.intro⟩, step206516⟩, step206517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206518 : Forces 13 101 12 [1,3,0,8,6,9,0,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step206519 : Forces 13 101 12 [1,3,11,8,6,9,0,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step297847 : Forces 13 101 13 [1,3,0,8,6,9,11,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297848 : Forces 13 101 13 [1,3,12,8,6,9,11,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step297849 : Forces 13 101 13 [1,3,0,8,6,9,11,12,10,0,5,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step374469 : Forces 13 101 14 [1,3,0,8,6,9,11,0,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step374470 : Forces 13 101 14 [1,3,13,8,6,9,11,0,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374471 : Forces 13 101 14 [1,3,0,8,6,9,11,13,10,12,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step297850 : Forces 13 101 13 [1,3,0,8,6,9,11,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step374469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206520 : Forces 13 101 12 [1,3,0,8,6,9,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step297847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297849⟩, True.intro⟩, step297850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297851 : Forces 13 101 13 [1,3,0,8,6,9,0,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297852 : Forces 13 101 13 [1,3,12,8,6,9,0,11,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step297853 : Forces 13 101 13 [1,3,0,8,6,9,12,11,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step374472 : Forces 13 101 14 [1,3,0,8,6,9,0,11,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374473 : Forces 13 101 14 [1,3,13,8,6,9,0,11,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374474 : Forces 13 101 14 [1,3,0,8,6,9,13,11,10,12,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step297854 : Forces 13 101 13 [1,3,0,8,6,9,0,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step374472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206521 : Forces 13 101 12 [1,3,0,8,6,9,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step297851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297853⟩, True.intro⟩, True.intro⟩, step297854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297855 : Forces 13 101 13 [1,3,0,8,6,9,0,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step297856 : Forces 13 101 13 [1,3,12,8,6,9,0,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step297857 : Forces 13 101 13 [1,3,0,8,6,9,12,0,10,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step374475 : Forces 13 101 14 [1,3,0,8,6,9,0,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374476 : Forces 13 101 14 [1,3,13,8,6,9,0,12,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374477 : Forces 13 101 14 [1,3,0,8,6,9,13,12,10,11,5,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step297858 : Forces 13 101 13 [1,3,0,8,6,9,0,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step374475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206522 : Forces 13 101 12 [1,3,0,8,6,9,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step297855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297857⟩, step297858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131504 : Forces 13 101 11 [1,3,0,8,6,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step206518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206520⟩, step206521⟩, True.intro⟩, step206522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131505 : Forces 13 101 11 [1,3,0,8,6,9,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step72504 : Forces 13 101 10 [1,3,0,8,6,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131502⟩, step131503⟩, step131504⟩, step131505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131506 : Forces 13 101 11 [1,3,0,8,6,0,9,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step131507 : Forces 13 101 11 [1,3,10,8,6,0,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step206523 : Forces 13 101 12 [1,3,0,8,6,10,9,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step206524 : Forces 13 101 12 [1,3,11,8,6,10,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step297859 : Forces 13 101 13 [1,3,0,8,6,10,9,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297860 : Forces 13 101 13 [1,3,12,8,6,10,9,11,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step374478 : Forces 13 101 14 [1,3,0,8,6,10,9,11,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374479 : Forces 13 101 14 [1,3,13,8,6,10,9,11,12,0,5,2] [] Required := by
  refine collision 1 5 5 8 30 ?_
  decide +kernel

theorem step374480 : Forces 13 101 14 [1,3,0,8,6,10,9,11,12,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step297861 : Forces 13 101 13 [1,3,0,8,6,10,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step374478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297862 : Forces 13 101 13 [1,3,0,8,6,10,9,11,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206525 : Forces 13 101 12 [1,3,0,8,6,10,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step297859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297861⟩, step297862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297863 : Forces 13 101 13 [1,3,0,8,6,10,9,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297864 : Forces 13 101 13 [1,3,12,8,6,10,9,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step374481 : Forces 13 101 14 [1,3,0,8,6,10,9,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374482 : Forces 13 101 14 [1,3,13,8,6,10,9,12,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step374483 : Forces 13 101 14 [1,3,0,8,6,10,9,12,11,13,5,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step297865 : Forces 13 101 13 [1,3,0,8,6,10,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step374481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297866 : Forces 13 101 13 [1,3,0,8,6,10,9,0,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206526 : Forces 13 101 12 [1,3,0,8,6,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step297863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297865⟩, True.intro⟩, step297866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206527 : Forces 13 101 12 [1,3,0,8,6,10,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131508 : Forces 13 101 11 [1,3,0,8,6,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step206523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206525⟩, step206526⟩, step206527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206528 : Forces 13 101 12 [1,3,0,8,6,0,9,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step206529 : Forces 13 101 12 [1,3,11,8,6,0,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step297867 : Forces 13 101 13 [1,3,0,8,6,11,9,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297868 : Forces 13 101 13 [1,3,12,8,6,11,9,10,0,0,5,2] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step374484 : Forces 13 101 14 [1,3,0,8,6,11,9,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374485 : Forces 13 101 14 [1,3,13,8,6,11,9,10,12,0,5,2] [] Required := by
  refine collision 0 5 6 9 31 ?_
  decide +kernel

theorem step374486 : Forces 13 101 14 [1,3,0,8,6,11,9,10,12,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step297869 : Forces 13 101 13 [1,3,0,8,6,11,9,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step374484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297870 : Forces 13 101 13 [1,3,0,8,6,11,9,10,0,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206530 : Forces 13 101 12 [1,3,0,8,6,11,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step297867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297869⟩, step297870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297871 : Forces 13 101 13 [1,3,0,8,6,0,9,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297872 : Forces 13 101 13 [1,3,12,8,6,0,9,10,11,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step297873 : Forces 13 101 13 [1,3,0,8,6,12,9,10,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step297874 : Forces 13 101 13 [1,3,0,8,6,0,9,10,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206531 : Forces 13 101 12 [1,3,0,8,6,0,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step297871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297872⟩, True.intro⟩, True.intro⟩, step297873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297875 : Forces 13 101 13 [1,3,0,8,6,0,9,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step297876 : Forces 13 101 13 [1,3,12,8,6,0,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step297877 : Forces 13 101 13 [1,3,0,8,6,12,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step374487 : Forces 13 101 14 [1,3,0,8,6,0,9,10,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374488 : Forces 13 101 14 [1,3,13,8,6,0,9,10,12,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374489 : Forces 13 101 14 [1,3,0,8,6,13,9,10,12,11,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step297878 : Forces 13 101 13 [1,3,0,8,6,0,9,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step374487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374488⟩, True.intro⟩, True.intro⟩, step374489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206532 : Forces 13 101 12 [1,3,0,8,6,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step297875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297876⟩, True.intro⟩, True.intro⟩, step297877⟩, True.intro⟩, True.intro⟩, step297878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131509 : Forces 13 101 11 [1,3,0,8,6,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step206528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206529⟩, True.intro⟩, True.intro⟩, step206530⟩, True.intro⟩, True.intro⟩, step206531⟩, step206532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206533 : Forces 13 101 12 [1,3,0,8,6,0,9,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step206534 : Forces 13 101 12 [1,3,11,8,6,0,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step297879 : Forces 13 101 13 [1,3,0,8,6,11,9,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297880 : Forces 13 101 13 [1,3,12,8,6,11,9,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step374490 : Forces 13 101 14 [1,3,0,8,6,11,9,12,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374491 : Forces 13 101 14 [1,3,13,8,6,11,9,12,10,0,5,2] [] Required := by
  refine collision 0 5 6 9 31 ?_
  decide +kernel

theorem step374492 : Forces 13 101 14 [1,3,0,8,6,11,9,12,10,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step297881 : Forces 13 101 13 [1,3,0,8,6,11,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step374490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297882 : Forces 13 101 13 [1,3,0,8,6,11,9,0,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step206535 : Forces 13 101 12 [1,3,0,8,6,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step297879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297881⟩, True.intro⟩, step297882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297883 : Forces 13 101 13 [1,3,0,8,6,0,9,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297884 : Forces 13 101 13 [1,3,12,8,6,0,9,11,10,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step297885 : Forces 13 101 13 [1,3,0,8,6,12,9,11,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step374493 : Forces 13 101 14 [1,3,0,8,6,0,9,11,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374494 : Forces 13 101 14 [1,3,13,8,6,0,9,11,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374495 : Forces 13 101 14 [1,3,0,8,6,13,9,11,10,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step297886 : Forces 13 101 13 [1,3,0,8,6,0,9,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step374493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374494⟩, True.intro⟩, True.intro⟩, step374495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206536 : Forces 13 101 12 [1,3,0,8,6,0,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step297883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297884⟩, True.intro⟩, True.intro⟩, step297885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297887 : Forces 13 101 13 [1,3,0,8,6,0,9,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step297888 : Forces 13 101 13 [1,3,12,8,6,0,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step297889 : Forces 13 101 13 [1,3,0,8,6,12,9,0,10,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step297890 : Forces 13 101 13 [1,3,0,8,6,0,9,12,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206537 : Forces 13 101 12 [1,3,0,8,6,0,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step297887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297888⟩, True.intro⟩, True.intro⟩, step297889⟩, True.intro⟩, step297890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131510 : Forces 13 101 11 [1,3,0,8,6,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step206533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206534⟩, True.intro⟩, True.intro⟩, step206535⟩, True.intro⟩, step206536⟩, True.intro⟩, step206537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206538 : Forces 13 101 12 [1,3,0,8,6,0,9,0,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step206539 : Forces 13 101 12 [1,3,11,8,6,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step206540 : Forces 13 101 12 [1,3,0,8,6,11,9,0,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step297891 : Forces 13 101 13 [1,3,0,8,6,0,9,11,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step297892 : Forces 13 101 13 [1,3,12,8,6,0,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step374496 : Forces 13 101 14 [1,3,0,8,6,12,9,11,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374497 : Forces 13 101 14 [1,3,13,8,6,12,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step446210 : Forces 13 101 17 [1,3,0,8,6,12,9,11,13,10,5,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step446211 : Forces 13 101 17 [1,3,16,8,6,12,9,11,13,10,5,2] [] Required := by
  refine collision 2 5 8 12 30 ?_
  decide +kernel

theorem step437604 : Forces 13 101 16 [1,3,0,8,6,12,9,11,13,10,5,2] [] Required := by
  refine splitGap ?_ step446210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416813 : Forces 13 101 15 [1,3,0,8,6,12,9,11,13,10,5,2] [] Required := by
  refine advance 9 11 ?_ step437604
  decide +kernel

theorem step374498 : Forces 13 101 14 [1,3,0,8,6,12,9,11,13,10,5,2] [] Required := by
  refine advance 3 5 ?_ step416813
  decide +kernel

theorem step297893 : Forces 13 101 13 [1,3,0,8,6,12,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step374496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374499 : Forces 13 101 14 [1,3,0,8,6,0,9,11,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374500 : Forces 13 101 14 [1,3,13,8,6,0,9,11,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374501 : Forces 13 101 14 [1,3,0,8,6,13,9,11,12,10,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step297894 : Forces 13 101 13 [1,3,0,8,6,0,9,11,12,10,5,2] [] Required := by
  refine splitGap ?_ step374499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374500⟩, True.intro⟩, True.intro⟩, step374501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206541 : Forces 13 101 12 [1,3,0,8,6,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step297891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297892⟩, True.intro⟩, True.intro⟩, step297893⟩, True.intro⟩, True.intro⟩, step297894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297895 : Forces 13 101 13 [1,3,0,8,6,0,9,0,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step297896 : Forces 13 101 13 [1,3,12,8,6,0,9,0,11,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297897 : Forces 13 101 13 [1,3,0,8,6,12,9,0,11,10,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step297898 : Forces 13 101 13 [1,3,0,8,6,0,9,12,11,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206542 : Forces 13 101 12 [1,3,0,8,6,0,9,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step297895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297896⟩, True.intro⟩, True.intro⟩, step297897⟩, True.intro⟩, step297898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131511 : Forces 13 101 11 [1,3,0,8,6,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step206538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206539⟩, True.intro⟩, True.intro⟩, step206540⟩, True.intro⟩, step206541⟩, step206542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72505 : Forces 13 101 10 [1,3,0,8,6,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131507⟩, True.intro⟩, True.intro⟩, step131508⟩, True.intro⟩, step131509⟩, step131510⟩, step131511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131512 : Forces 13 101 11 [1,3,0,8,6,0,0,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step131513 : Forces 13 101 11 [1,3,10,8,6,0,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step206543 : Forces 13 101 12 [1,3,0,8,6,10,0,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step206544 : Forces 13 101 12 [1,3,11,8,6,10,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step297899 : Forces 13 101 13 [1,3,0,8,6,10,11,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297900 : Forces 13 101 13 [1,3,12,8,6,10,11,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step297901 : Forces 13 101 13 [1,3,0,8,6,10,11,9,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step374502 : Forces 13 101 14 [1,3,0,8,6,10,11,9,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374503 : Forces 13 101 14 [1,3,13,8,6,10,11,9,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374504 : Forces 13 101 14 [1,3,0,8,6,10,11,9,13,12,5,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step297902 : Forces 13 101 13 [1,3,0,8,6,10,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step374502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206545 : Forces 13 101 12 [1,3,0,8,6,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step297899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297901⟩, step297902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297903 : Forces 13 101 13 [1,3,0,8,6,10,0,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297904 : Forces 13 101 13 [1,3,12,8,6,10,0,9,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step374505 : Forces 13 101 14 [1,3,0,8,6,10,12,9,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374506 : Forces 13 101 14 [1,3,13,8,6,10,12,9,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step374507 : Forces 13 101 14 [1,3,0,8,6,10,12,9,11,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step297905 : Forces 13 101 13 [1,3,0,8,6,10,12,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step374505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374508 : Forces 13 101 14 [1,3,0,8,6,10,0,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374509 : Forces 13 101 14 [1,3,13,8,6,10,0,9,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374510 : Forces 13 101 14 [1,3,0,8,6,10,13,9,11,12,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step297906 : Forces 13 101 13 [1,3,0,8,6,10,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step374508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206546 : Forces 13 101 12 [1,3,0,8,6,10,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step297903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297905⟩, True.intro⟩, True.intro⟩, step297906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206547 : Forces 13 101 12 [1,3,0,8,6,10,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131514 : Forces 13 101 11 [1,3,0,8,6,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step206543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206545⟩, True.intro⟩, step206546⟩, step206547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206548 : Forces 13 101 12 [1,3,0,8,6,0,10,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step206549 : Forces 13 101 12 [1,3,11,8,6,0,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step297907 : Forces 13 101 13 [1,3,0,8,6,11,10,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297908 : Forces 13 101 13 [1,3,12,8,6,11,10,9,0,0,5,2] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step297909 : Forces 13 101 13 [1,3,0,8,6,11,10,9,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step297910 : Forces 13 101 13 [1,3,0,8,6,11,10,9,0,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206550 : Forces 13 101 12 [1,3,0,8,6,11,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step297907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297909⟩, step297910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297911 : Forces 13 101 13 [1,3,0,8,6,0,10,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297912 : Forces 13 101 13 [1,3,12,8,6,0,10,9,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step374511 : Forces 13 101 14 [1,3,0,8,6,12,10,9,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374512 : Forces 13 101 14 [1,3,13,8,6,12,10,9,11,0,5,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step374513 : Forces 13 101 14 [1,3,0,8,6,12,10,9,11,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step297913 : Forces 13 101 13 [1,3,0,8,6,12,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step374511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297914 : Forces 13 101 13 [1,3,0,8,6,0,10,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206551 : Forces 13 101 12 [1,3,0,8,6,0,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step297911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297912⟩, True.intro⟩, True.intro⟩, step297913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297915 : Forces 13 101 13 [1,3,0,8,6,0,10,9,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step297916 : Forces 13 101 13 [1,3,12,8,6,0,10,9,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step297917 : Forces 13 101 13 [1,3,0,8,6,12,10,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step374514 : Forces 13 101 14 [1,3,0,8,6,0,10,9,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374515 : Forces 13 101 14 [1,3,13,8,6,0,10,9,12,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374516 : Forces 13 101 14 [1,3,0,8,6,13,10,9,12,11,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step297918 : Forces 13 101 13 [1,3,0,8,6,0,10,9,12,11,5,2] [] Required := by
  refine splitGap ?_ step374514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374515⟩, True.intro⟩, True.intro⟩, step374516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206552 : Forces 13 101 12 [1,3,0,8,6,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step297915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297916⟩, True.intro⟩, True.intro⟩, step297917⟩, True.intro⟩, True.intro⟩, step297918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131515 : Forces 13 101 11 [1,3,0,8,6,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step206548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206549⟩, True.intro⟩, True.intro⟩, step206550⟩, True.intro⟩, True.intro⟩, step206551⟩, step206552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206553 : Forces 13 101 12 [1,3,0,8,6,0,0,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step206554 : Forces 13 101 12 [1,3,11,8,6,0,0,9,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step297919 : Forces 13 101 13 [1,3,0,8,6,11,0,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297920 : Forces 13 101 13 [1,3,12,8,6,11,0,9,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step374517 : Forces 13 101 14 [1,3,0,8,6,11,12,9,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374518 : Forces 13 101 14 [1,3,13,8,6,11,12,9,10,0,5,2] [] Required := by
  refine collision 0 5 6 9 31 ?_
  decide +kernel

theorem step374519 : Forces 13 101 14 [1,3,0,8,6,11,12,9,10,13,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step297921 : Forces 13 101 13 [1,3,0,8,6,11,12,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step374517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297922 : Forces 13 101 13 [1,3,0,8,6,11,0,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206555 : Forces 13 101 12 [1,3,0,8,6,11,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step297919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297921⟩, True.intro⟩, True.intro⟩, step297922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297923 : Forces 13 101 13 [1,3,0,8,6,0,11,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297924 : Forces 13 101 13 [1,3,12,8,6,0,11,9,10,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step374520 : Forces 13 101 14 [1,3,0,8,6,12,11,9,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374521 : Forces 13 101 14 [1,3,13,8,6,12,11,9,10,0,5,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step374522 : Forces 13 101 14 [1,3,0,8,6,12,11,9,10,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step297925 : Forces 13 101 13 [1,3,0,8,6,12,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step374520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297926 : Forces 13 101 13 [1,3,0,8,6,0,11,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206556 : Forces 13 101 12 [1,3,0,8,6,0,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step297923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297924⟩, True.intro⟩, True.intro⟩, step297925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297927 : Forces 13 101 13 [1,3,0,8,6,0,0,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step297928 : Forces 13 101 13 [1,3,12,8,6,0,0,9,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step297929 : Forces 13 101 13 [1,3,0,8,6,12,0,9,10,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step297930 : Forces 13 101 13 [1,3,0,8,6,0,12,9,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206557 : Forces 13 101 12 [1,3,0,8,6,0,0,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step297927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297928⟩, True.intro⟩, True.intro⟩, step297929⟩, step297930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131516 : Forces 13 101 11 [1,3,0,8,6,0,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step206553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206554⟩, True.intro⟩, True.intro⟩, step206555⟩, step206556⟩, True.intro⟩, True.intro⟩, step206557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206558 : Forces 13 101 12 [1,3,0,8,6,0,0,9,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step206559 : Forces 13 101 12 [1,3,11,8,6,0,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step206560 : Forces 13 101 12 [1,3,0,8,6,11,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step297931 : Forces 13 101 13 [1,3,0,8,6,0,11,9,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step297932 : Forces 13 101 13 [1,3,12,8,6,0,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step374523 : Forces 13 101 14 [1,3,0,8,6,12,11,9,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374524 : Forces 13 101 14 [1,3,13,8,6,12,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374525 : Forces 13 101 14 [1,3,0,8,6,12,11,9,13,10,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step297933 : Forces 13 101 13 [1,3,0,8,6,12,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step374523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374526 : Forces 13 101 14 [1,3,0,8,6,0,11,9,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374527 : Forces 13 101 14 [1,3,13,8,6,0,11,9,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374528 : Forces 13 101 14 [1,3,0,8,6,13,11,9,12,10,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step297934 : Forces 13 101 13 [1,3,0,8,6,0,11,9,12,10,5,2] [] Required := by
  refine splitGap ?_ step374526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374527⟩, True.intro⟩, True.intro⟩, step374528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206561 : Forces 13 101 12 [1,3,0,8,6,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step297931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297932⟩, True.intro⟩, True.intro⟩, step297933⟩, True.intro⟩, True.intro⟩, step297934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297935 : Forces 13 101 13 [1,3,0,8,6,0,0,9,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step297936 : Forces 13 101 13 [1,3,12,8,6,0,0,9,11,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297937 : Forces 13 101 13 [1,3,0,8,6,12,0,9,11,10,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step297938 : Forces 13 101 13 [1,3,0,8,6,0,12,9,11,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206562 : Forces 13 101 12 [1,3,0,8,6,0,0,9,11,10,5,2] [] Required := by
  refine splitGap ?_ step297935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297936⟩, True.intro⟩, True.intro⟩, step297937⟩, step297938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131517 : Forces 13 101 11 [1,3,0,8,6,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step206558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206559⟩, True.intro⟩, True.intro⟩, step206560⟩, step206561⟩, True.intro⟩, step206562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72506 : Forces 13 101 10 [1,3,0,8,6,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step131512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131513⟩, True.intro⟩, True.intro⟩, step131514⟩, step131515⟩, True.intro⟩, step131516⟩, step131517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131518 : Forces 13 101 11 [1,3,0,8,6,0,0,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step131519 : Forces 13 101 11 [1,3,10,8,6,0,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step206563 : Forces 13 101 12 [1,3,0,8,6,10,0,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step206564 : Forces 13 101 12 [1,3,11,8,6,10,0,0,9,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step297939 : Forces 13 101 13 [1,3,0,8,6,10,11,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297940 : Forces 13 101 13 [1,3,12,8,6,10,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step297941 : Forces 13 101 13 [1,3,0,8,6,10,11,12,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step297942 : Forces 13 101 13 [1,3,0,8,6,10,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step206565 : Forces 13 101 12 [1,3,0,8,6,10,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step297939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297941⟩, True.intro⟩, step297942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297943 : Forces 13 101 13 [1,3,0,8,6,10,0,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297944 : Forces 13 101 13 [1,3,12,8,6,10,0,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step374529 : Forces 13 101 14 [1,3,0,8,6,10,12,11,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374530 : Forces 13 101 14 [1,3,13,8,6,10,12,11,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step374531 : Forces 13 101 14 [1,3,0,8,6,10,12,11,9,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step297945 : Forces 13 101 13 [1,3,0,8,6,10,12,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step374529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374532 : Forces 13 101 14 [1,3,0,8,6,10,0,11,9,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374533 : Forces 13 101 14 [1,3,13,8,6,10,0,11,9,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374534 : Forces 13 101 14 [1,3,0,8,6,10,13,11,9,12,5,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step297946 : Forces 13 101 13 [1,3,0,8,6,10,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step374532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206566 : Forces 13 101 12 [1,3,0,8,6,10,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step297943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297945⟩, True.intro⟩, True.intro⟩, step297946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206567 : Forces 13 101 12 [1,3,0,8,6,10,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131520 : Forces 13 101 11 [1,3,0,8,6,10,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step206563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206565⟩, step206566⟩, True.intro⟩, step206567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206568 : Forces 13 101 12 [1,3,0,8,6,0,10,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step206569 : Forces 13 101 12 [1,3,11,8,6,0,10,0,9,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step297947 : Forces 13 101 13 [1,3,0,8,6,11,10,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297948 : Forces 13 101 13 [1,3,12,8,6,11,10,0,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step297949 : Forces 13 101 13 [1,3,0,8,6,11,10,12,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step297950 : Forces 13 101 13 [1,3,0,8,6,11,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step206570 : Forces 13 101 12 [1,3,0,8,6,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step297947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297949⟩, True.intro⟩, step297950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297951 : Forces 13 101 13 [1,3,0,8,6,0,10,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297952 : Forces 13 101 13 [1,3,12,8,6,0,10,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step374535 : Forces 13 101 14 [1,3,0,8,6,12,10,11,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374536 : Forces 13 101 14 [1,3,13,8,6,12,10,11,9,0,5,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step374537 : Forces 13 101 14 [1,3,0,8,6,12,10,11,9,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step297953 : Forces 13 101 13 [1,3,0,8,6,12,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step374535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297954 : Forces 13 101 13 [1,3,0,8,6,0,10,11,9,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206571 : Forces 13 101 12 [1,3,0,8,6,0,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step297951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297952⟩, True.intro⟩, True.intro⟩, step297953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297955 : Forces 13 101 13 [1,3,0,8,6,0,10,0,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step297956 : Forces 13 101 13 [1,3,12,8,6,0,10,0,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step297957 : Forces 13 101 13 [1,3,0,8,6,12,10,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step374538 : Forces 13 101 14 [1,3,0,8,6,0,10,12,9,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374539 : Forces 13 101 14 [1,3,13,8,6,0,10,12,9,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374540 : Forces 13 101 14 [1,3,0,8,6,13,10,12,9,11,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step297958 : Forces 13 101 13 [1,3,0,8,6,0,10,12,9,11,5,2] [] Required := by
  refine splitGap ?_ step374538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374539⟩, True.intro⟩, True.intro⟩, step374540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206572 : Forces 13 101 12 [1,3,0,8,6,0,10,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step297955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297956⟩, True.intro⟩, True.intro⟩, step297957⟩, True.intro⟩, step297958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131521 : Forces 13 101 11 [1,3,0,8,6,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step206568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206569⟩, True.intro⟩, True.intro⟩, step206570⟩, True.intro⟩, step206571⟩, True.intro⟩, step206572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206573 : Forces 13 101 12 [1,3,0,8,6,0,0,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step206574 : Forces 13 101 12 [1,3,11,8,6,0,0,10,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step297959 : Forces 13 101 13 [1,3,0,8,6,11,0,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297960 : Forces 13 101 13 [1,3,12,8,6,11,0,10,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step374541 : Forces 13 101 14 [1,3,0,8,6,11,12,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374542 : Forces 13 101 14 [1,3,13,8,6,11,12,10,9,0,5,2] [] Required := by
  refine collision 0 5 6 9 31 ?_
  decide +kernel

theorem step374543 : Forces 13 101 14 [1,3,0,8,6,11,12,10,9,13,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step297961 : Forces 13 101 13 [1,3,0,8,6,11,12,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step374541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297962 : Forces 13 101 13 [1,3,0,8,6,11,0,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206575 : Forces 13 101 12 [1,3,0,8,6,11,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step297959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297961⟩, True.intro⟩, True.intro⟩, step297962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297963 : Forces 13 101 13 [1,3,0,8,6,0,11,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297964 : Forces 13 101 13 [1,3,12,8,6,0,11,10,9,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step374544 : Forces 13 101 14 [1,3,0,8,6,12,11,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374545 : Forces 13 101 14 [1,3,13,8,6,12,11,10,9,0,5,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step374546 : Forces 13 101 14 [1,3,0,8,6,12,11,10,9,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step297965 : Forces 13 101 13 [1,3,0,8,6,12,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step374544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297966 : Forces 13 101 13 [1,3,0,8,6,0,11,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206576 : Forces 13 101 12 [1,3,0,8,6,0,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step297963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297964⟩, True.intro⟩, True.intro⟩, step297965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297967 : Forces 13 101 13 [1,3,0,8,6,0,0,10,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step297968 : Forces 13 101 13 [1,3,12,8,6,0,0,10,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step297969 : Forces 13 101 13 [1,3,0,8,6,12,0,10,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step374547 : Forces 13 101 14 [1,3,0,8,6,0,12,10,9,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374548 : Forces 13 101 14 [1,3,13,8,6,0,12,10,9,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374549 : Forces 13 101 14 [1,3,0,8,6,13,12,10,9,11,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step297970 : Forces 13 101 13 [1,3,0,8,6,0,12,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step374547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374548⟩, True.intro⟩, True.intro⟩, step374549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206577 : Forces 13 101 12 [1,3,0,8,6,0,0,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step297967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297968⟩, True.intro⟩, True.intro⟩, step297969⟩, step297970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131522 : Forces 13 101 11 [1,3,0,8,6,0,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step206573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206574⟩, True.intro⟩, True.intro⟩, step206575⟩, step206576⟩, True.intro⟩, True.intro⟩, step206577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206578 : Forces 13 101 12 [1,3,0,8,6,0,0,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step206579 : Forces 13 101 12 [1,3,11,8,6,0,0,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step206580 : Forces 13 101 12 [1,3,0,8,6,11,0,0,9,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step297971 : Forces 13 101 13 [1,3,0,8,6,0,11,0,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step297972 : Forces 13 101 13 [1,3,12,8,6,0,11,0,9,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297973 : Forces 13 101 13 [1,3,0,8,6,12,11,0,9,10,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step374550 : Forces 13 101 14 [1,3,0,8,6,0,11,12,9,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374551 : Forces 13 101 14 [1,3,13,8,6,0,11,12,9,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374552 : Forces 13 101 14 [1,3,0,8,6,13,11,12,9,10,5,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step297974 : Forces 13 101 13 [1,3,0,8,6,0,11,12,9,10,5,2] [] Required := by
  refine splitGap ?_ step374550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374551⟩, True.intro⟩, True.intro⟩, step374552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206581 : Forces 13 101 12 [1,3,0,8,6,0,11,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step297971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297972⟩, True.intro⟩, True.intro⟩, step297973⟩, True.intro⟩, step297974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297975 : Forces 13 101 13 [1,3,0,8,6,0,0,11,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step297976 : Forces 13 101 13 [1,3,12,8,6,0,0,11,9,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297977 : Forces 13 101 13 [1,3,0,8,6,12,0,11,9,10,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step374553 : Forces 13 101 14 [1,3,0,8,6,0,12,11,9,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374554 : Forces 13 101 14 [1,3,13,8,6,0,12,11,9,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374555 : Forces 13 101 14 [1,3,0,8,6,13,12,11,9,10,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step297978 : Forces 13 101 13 [1,3,0,8,6,0,12,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step374553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374554⟩, True.intro⟩, True.intro⟩, step374555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206582 : Forces 13 101 12 [1,3,0,8,6,0,0,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step297975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297976⟩, True.intro⟩, True.intro⟩, step297977⟩, step297978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131523 : Forces 13 101 11 [1,3,0,8,6,0,0,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step206578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206579⟩, True.intro⟩, True.intro⟩, step206580⟩, step206581⟩, step206582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72507 : Forces 13 101 10 [1,3,0,8,6,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step131518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131519⟩, True.intro⟩, True.intro⟩, step131520⟩, step131521⟩, step131522⟩, True.intro⟩, step131523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72508 : Forces 13 101 10 [1,3,0,8,6,0,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

end Pure13L101
