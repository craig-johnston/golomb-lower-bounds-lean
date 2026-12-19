import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96906 : Forces 13 101 10 [3,1,0,0,6,8,0,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step96907 : Forces 13 101 10 [3,1,9,0,6,8,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x32caa992730839478c41862083102),(416,p 0x32caa890730739468c41862082902),(4167,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step162084 : Forces 13 101 11 [3,1,0,9,6,8,0,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step162085 : Forces 13 101 11 [3,1,10,9,6,8,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step247406 : Forces 13 101 12 [3,1,0,9,6,8,10,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step247407 : Forces 13 101 12 [3,1,11,9,6,8,10,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step343821 : Forces 13 101 13 [3,1,0,9,6,8,10,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343822 : Forces 13 101 13 [3,1,12,9,6,8,10,11,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step343823 : Forces 13 101 13 [3,1,0,9,6,8,10,11,12,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step401381 : Forces 13 101 14 [3,1,0,9,6,8,10,11,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401382 : Forces 13 101 14 [3,1,13,9,6,8,10,11,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401383 : Forces 13 101 14 [3,1,0,9,6,8,10,11,13,12,5,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step343824 : Forces 13 101 13 [3,1,0,9,6,8,10,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step401381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247408 : Forces 13 101 12 [3,1,0,9,6,8,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step343821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343823⟩, step343824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343825 : Forces 13 101 13 [3,1,0,9,6,8,10,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343826 : Forces 13 101 13 [3,1,12,9,6,8,10,0,11,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step343827 : Forces 13 101 13 [3,1,0,9,6,8,10,12,11,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step343828 : Forces 13 101 13 [3,1,0,9,6,8,10,0,11,12,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step247409 : Forces 13 101 12 [3,1,0,9,6,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step343825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343827⟩, True.intro⟩, step343828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247410 : Forces 13 101 12 [3,1,0,9,6,8,10,0,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162086 : Forces 13 101 11 [3,1,0,9,6,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step247406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247408⟩, step247409⟩, step247410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247411 : Forces 13 101 12 [3,1,0,9,6,8,0,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step247412 : Forces 13 101 12 [3,1,11,9,6,8,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step343829 : Forces 13 101 13 [3,1,0,9,6,8,11,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343830 : Forces 13 101 13 [3,1,12,9,6,8,11,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step401384 : Forces 13 101 14 [3,1,0,9,6,8,11,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401385 : Forces 13 101 14 [3,1,13,9,6,8,11,10,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step401386 : Forces 13 101 14 [3,1,0,9,6,8,11,10,12,13,5,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step343831 : Forces 13 101 13 [3,1,0,9,6,8,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step401384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343832 : Forces 13 101 13 [3,1,0,9,6,8,11,10,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247413 : Forces 13 101 12 [3,1,0,9,6,8,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step343829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343831⟩, step343832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343833 : Forces 13 101 13 [3,1,0,9,6,8,0,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343834 : Forces 13 101 13 [3,1,12,9,6,8,0,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step401387 : Forces 13 101 14 [3,1,0,9,6,8,12,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401388 : Forces 13 101 14 [3,1,13,9,6,8,12,10,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step401389 : Forces 13 101 14 [3,1,0,9,6,8,12,10,11,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step343835 : Forces 13 101 13 [3,1,0,9,6,8,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step401387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343836 : Forces 13 101 13 [3,1,0,9,6,8,0,10,11,12,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step247414 : Forces 13 101 12 [3,1,0,9,6,8,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step343833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343835⟩, True.intro⟩, True.intro⟩, step343836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343837 : Forces 13 101 13 [3,1,0,9,6,8,0,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step343838 : Forces 13 101 13 [3,1,12,9,6,8,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step401390 : Forces 13 101 14 [3,1,0,9,6,8,12,10,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401391 : Forces 13 101 14 [3,1,13,9,6,8,12,10,0,11,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step401392 : Forces 13 101 14 [3,1,0,9,6,8,12,10,13,11,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step343839 : Forces 13 101 13 [3,1,0,9,6,8,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step401390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343840 : Forces 13 101 13 [3,1,0,9,6,8,0,10,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step247415 : Forces 13 101 12 [3,1,0,9,6,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step343837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343839⟩, True.intro⟩, step343840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162087 : Forces 13 101 11 [3,1,0,9,6,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step247411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247413⟩, True.intro⟩, step247414⟩, step247415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247416 : Forces 13 101 12 [3,1,0,9,6,8,0,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step247417 : Forces 13 101 12 [3,1,11,9,6,8,0,0,10,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step343841 : Forces 13 101 13 [3,1,0,9,6,8,11,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343842 : Forces 13 101 13 [3,1,12,9,6,8,11,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step343843 : Forces 13 101 13 [3,1,0,9,6,8,11,12,10,0,5,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step343844 : Forces 13 101 13 [3,1,0,9,6,8,11,0,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247418 : Forces 13 101 12 [3,1,0,9,6,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step343841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343843⟩, True.intro⟩, step343844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343845 : Forces 13 101 13 [3,1,0,9,6,8,0,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343846 : Forces 13 101 13 [3,1,12,9,6,8,0,11,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step343847 : Forces 13 101 13 [3,1,0,9,6,8,12,11,10,0,5,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step401393 : Forces 13 101 14 [3,1,0,9,6,8,0,11,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401394 : Forces 13 101 14 [3,1,13,9,6,8,0,11,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401395 : Forces 13 101 14 [3,1,0,9,6,8,13,11,10,12,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step343848 : Forces 13 101 13 [3,1,0,9,6,8,0,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step401393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247419 : Forces 13 101 12 [3,1,0,9,6,8,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step343845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343847⟩, True.intro⟩, True.intro⟩, step343848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343849 : Forces 13 101 13 [3,1,0,9,6,8,0,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step343850 : Forces 13 101 13 [3,1,12,9,6,8,0,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step343851 : Forces 13 101 13 [3,1,0,9,6,8,12,0,10,11,5,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step401396 : Forces 13 101 14 [3,1,0,9,6,8,0,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401397 : Forces 13 101 14 [3,1,13,9,6,8,0,12,10,11,5,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step401398 : Forces 13 101 14 [3,1,0,9,6,8,13,12,10,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step343852 : Forces 13 101 13 [3,1,0,9,6,8,0,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step401396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247420 : Forces 13 101 12 [3,1,0,9,6,8,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step343849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343851⟩, step343852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162088 : Forces 13 101 11 [3,1,0,9,6,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step247416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247418⟩, step247419⟩, True.intro⟩, step247420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162089 : Forces 13 101 11 [3,1,0,9,6,8,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step96908 : Forces 13 101 10 [3,1,0,9,6,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162086⟩, step162087⟩, step162088⟩, step162089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162090 : Forces 13 101 11 [3,1,0,0,6,8,9,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step162091 : Forces 13 101 11 [3,1,10,0,6,8,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step247421 : Forces 13 101 12 [3,1,0,10,6,8,9,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step247422 : Forces 13 101 12 [3,1,11,10,6,8,9,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step343853 : Forces 13 101 13 [3,1,0,10,6,8,9,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343854 : Forces 13 101 13 [3,1,12,10,6,8,9,11,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step343855 : Forces 13 101 13 [3,1,0,10,6,8,9,11,12,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step343856 : Forces 13 101 13 [3,1,0,10,6,8,9,11,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step247423 : Forces 13 101 12 [3,1,0,10,6,8,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step343853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343855⟩, step343856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343857 : Forces 13 101 13 [3,1,0,10,6,8,9,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343858 : Forces 13 101 13 [3,1,12,10,6,8,9,0,11,0,5,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step343859 : Forces 13 101 13 [3,1,0,10,6,8,9,12,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step343860 : Forces 13 101 13 [3,1,0,10,6,8,9,0,11,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step247424 : Forces 13 101 12 [3,1,0,10,6,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step343857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343859⟩, True.intro⟩, step343860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247425 : Forces 13 101 12 [3,1,0,10,6,8,9,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step162092 : Forces 13 101 11 [3,1,0,10,6,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step247421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247423⟩, step247424⟩, step247425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247426 : Forces 13 101 12 [3,1,0,0,6,8,9,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step247427 : Forces 13 101 12 [3,1,11,0,6,8,9,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step247428 : Forces 13 101 12 [3,1,0,11,6,8,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step343861 : Forces 13 101 13 [3,1,0,0,6,8,9,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444007 : Forces 13 101 16 [3,1,12,0,6,8,9,10,11,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444008 : Forces 13 101 16 [3,1,12,15,6,8,9,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step444009 : Forces 13 101 16 [3,1,12,0,6,8,9,10,11,15,5,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step431041 : Forces 13 101 15 [3,1,12,0,6,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step444007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401399 : Forces 13 101 14 [3,1,12,0,6,8,9,10,11,0,5,2] [] Required := by
  refine advance 4 6 ?_ step431041
  decide +kernel

theorem step343862 : Forces 13 101 13 [3,1,12,0,6,8,9,10,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step401399
  decide +kernel

theorem step401400 : Forces 13 101 14 [3,1,0,12,6,8,9,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401401 : Forces 13 101 14 [3,1,13,12,6,8,9,10,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step401402 : Forces 13 101 14 [3,1,0,12,6,8,9,10,11,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step343863 : Forces 13 101 13 [3,1,0,12,6,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step401400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343864 : Forces 13 101 13 [3,1,0,0,6,8,9,10,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247429 : Forces 13 101 12 [3,1,0,0,6,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step343861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343862⟩, step343863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343865 : Forces 13 101 13 [3,1,0,0,6,8,9,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step343866 : Forces 13 101 13 [3,1,12,0,6,8,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step343867 : Forces 13 101 13 [3,1,0,12,6,8,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step343868 : Forces 13 101 13 [3,1,0,0,6,8,9,10,12,11,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step247430 : Forces 13 101 12 [3,1,0,0,6,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step343865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343866⟩, step343867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162093 : Forces 13 101 11 [3,1,0,0,6,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step247426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247427⟩, step247428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247429⟩, step247430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247431 : Forces 13 101 12 [3,1,0,0,6,8,9,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step247432 : Forces 13 101 12 [3,1,11,0,6,8,9,0,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step247433 : Forces 13 101 12 [3,1,0,11,6,8,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step343869 : Forces 13 101 13 [3,1,0,0,6,8,9,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444010 : Forces 13 101 16 [3,1,12,0,6,8,9,11,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444011 : Forces 13 101 16 [3,1,12,15,6,8,9,11,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step444012 : Forces 13 101 16 [3,1,12,0,6,8,9,11,10,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step431042 : Forces 13 101 15 [3,1,12,0,6,8,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step444010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401403 : Forces 13 101 14 [3,1,12,0,6,8,9,11,10,0,5,2] [] Required := by
  refine advance 4 6 ?_ step431042
  decide +kernel

theorem step343870 : Forces 13 101 13 [3,1,12,0,6,8,9,11,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step401403
  decide +kernel

theorem step401404 : Forces 13 101 14 [3,1,0,12,6,8,9,11,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401405 : Forces 13 101 14 [3,1,13,12,6,8,9,11,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step401406 : Forces 13 101 14 [3,1,0,12,6,8,9,11,10,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step343871 : Forces 13 101 13 [3,1,0,12,6,8,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step401404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343872 : Forces 13 101 13 [3,1,0,0,6,8,9,11,10,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step247434 : Forces 13 101 12 [3,1,0,0,6,8,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step343869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343870⟩, step343871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343873 : Forces 13 101 13 [3,1,0,0,6,8,9,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step343874 : Forces 13 101 13 [3,1,12,0,6,8,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step343875 : Forces 13 101 13 [3,1,0,12,6,8,9,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step343876 : Forces 13 101 13 [3,1,0,0,6,8,9,12,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247435 : Forces 13 101 12 [3,1,0,0,6,8,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step343873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343874⟩, step343875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162094 : Forces 13 101 11 [3,1,0,0,6,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step247431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247432⟩, step247433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247434⟩, True.intro⟩, step247435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162095 : Forces 13 101 11 [3,1,0,0,6,8,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step96909 : Forces 13 101 10 [3,1,0,0,6,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162091⟩, step162092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162093⟩, step162094⟩, step162095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162096 : Forces 13 101 11 [3,1,0,0,6,8,0,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step162097 : Forces 13 101 11 [3,1,10,0,6,8,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step247436 : Forces 13 101 12 [3,1,0,10,6,8,0,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step247437 : Forces 13 101 12 [3,1,11,10,6,8,0,9,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step343877 : Forces 13 101 13 [3,1,0,10,6,8,11,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343878 : Forces 13 101 13 [3,1,12,10,6,8,11,9,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step401407 : Forces 13 101 14 [3,1,0,10,6,8,11,9,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401408 : Forces 13 101 14 [3,1,13,10,6,8,11,9,12,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step401409 : Forces 13 101 14 [3,1,0,10,6,8,11,9,12,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step343879 : Forces 13 101 13 [3,1,0,10,6,8,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step401407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343880 : Forces 13 101 13 [3,1,0,10,6,8,11,9,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247438 : Forces 13 101 12 [3,1,0,10,6,8,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step343877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343879⟩, step343880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343881 : Forces 13 101 13 [3,1,0,10,6,8,0,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343882 : Forces 13 101 13 [3,1,12,10,6,8,0,9,11,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step343883 : Forces 13 101 13 [3,1,0,10,6,8,12,9,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step401410 : Forces 13 101 14 [3,1,0,10,6,8,0,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401411 : Forces 13 101 14 [3,1,13,10,6,8,0,9,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401412 : Forces 13 101 14 [3,1,0,10,6,8,13,9,11,12,5,2] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step343884 : Forces 13 101 13 [3,1,0,10,6,8,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step401410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247439 : Forces 13 101 12 [3,1,0,10,6,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step343881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343883⟩, True.intro⟩, True.intro⟩, step343884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247440 : Forces 13 101 12 [3,1,0,10,6,8,0,9,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step162098 : Forces 13 101 11 [3,1,0,10,6,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step247436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247438⟩, True.intro⟩, step247439⟩, step247440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247441 : Forces 13 101 12 [3,1,0,0,6,8,10,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step247442 : Forces 13 101 12 [3,1,11,0,6,8,10,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step343885 : Forces 13 101 13 [3,1,0,11,6,8,10,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343886 : Forces 13 101 13 [3,1,12,11,6,8,10,9,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step401413 : Forces 13 101 14 [3,1,0,11,6,8,10,9,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401414 : Forces 13 101 14 [3,1,13,11,6,8,10,9,12,0,5,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step401415 : Forces 13 101 14 [3,1,0,11,6,8,10,9,12,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step343887 : Forces 13 101 13 [3,1,0,11,6,8,10,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step401413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343888 : Forces 13 101 13 [3,1,0,11,6,8,10,9,0,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247443 : Forces 13 101 12 [3,1,0,11,6,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step343885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343887⟩, step343888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343889 : Forces 13 101 13 [3,1,0,0,6,8,10,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444013 : Forces 13 101 16 [3,1,12,0,6,8,10,9,11,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444014 : Forces 13 101 16 [3,1,12,15,6,8,10,9,11,0,5,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step444015 : Forces 13 101 16 [3,1,12,0,6,8,10,9,11,15,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step431043 : Forces 13 101 15 [3,1,12,0,6,8,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step444013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401416 : Forces 13 101 14 [3,1,12,0,6,8,10,9,11,0,5,2] [] Required := by
  refine advance 4 6 ?_ step431043
  decide +kernel

theorem step343890 : Forces 13 101 13 [3,1,12,0,6,8,10,9,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step401416
  decide +kernel

theorem step343891 : Forces 13 101 13 [3,1,0,12,6,8,10,9,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step343892 : Forces 13 101 13 [3,1,0,0,6,8,10,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247444 : Forces 13 101 12 [3,1,0,0,6,8,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step343889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343890⟩, step343891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247445 : Forces 13 101 12 [3,1,0,0,6,8,10,9,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162099 : Forces 13 101 11 [3,1,0,0,6,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step247441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247442⟩, step247443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247444⟩, step247445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247446 : Forces 13 101 12 [3,1,0,0,6,8,0,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step247447 : Forces 13 101 12 [3,1,11,0,6,8,0,9,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step343893 : Forces 13 101 13 [3,1,0,11,6,8,0,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343894 : Forces 13 101 13 [3,1,12,11,6,8,0,9,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step401417 : Forces 13 101 14 [3,1,0,11,6,8,12,9,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401418 : Forces 13 101 14 [3,1,13,11,6,8,12,9,10,0,5,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step401419 : Forces 13 101 14 [3,1,0,11,6,8,12,9,10,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step343895 : Forces 13 101 13 [3,1,0,11,6,8,12,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step401417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343896 : Forces 13 101 13 [3,1,0,11,6,8,0,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247448 : Forces 13 101 12 [3,1,0,11,6,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step343893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343895⟩, True.intro⟩, True.intro⟩, step343896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247449 : Forces 13 101 12 [3,1,0,0,6,8,11,9,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step343897 : Forces 13 101 13 [3,1,0,0,6,8,0,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step343898 : Forces 13 101 13 [3,1,12,0,6,8,0,9,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step343899 : Forces 13 101 13 [3,1,0,12,6,8,0,9,10,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step343900 : Forces 13 101 13 [3,1,0,0,6,8,12,9,10,11,5,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step247450 : Forces 13 101 12 [3,1,0,0,6,8,0,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step343897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343898⟩, step343899⟩, True.intro⟩, True.intro⟩, step343900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162100 : Forces 13 101 11 [3,1,0,0,6,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step247446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247447⟩, step247448⟩, True.intro⟩, True.intro⟩, step247449⟩, True.intro⟩, True.intro⟩, step247450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247451 : Forces 13 101 12 [3,1,0,0,6,8,0,9,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step247452 : Forces 13 101 12 [3,1,11,0,6,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step247453 : Forces 13 101 12 [3,1,0,11,6,8,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step343901 : Forces 13 101 13 [3,1,0,0,6,8,11,9,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step343902 : Forces 13 101 13 [3,1,12,0,6,8,11,9,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step401420 : Forces 13 101 14 [3,1,0,12,6,8,11,9,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401421 : Forces 13 101 14 [3,1,13,12,6,8,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401422 : Forces 13 101 14 [3,1,0,12,6,8,11,9,13,10,5,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step343903 : Forces 13 101 13 [3,1,0,12,6,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step401420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401423 : Forces 13 101 14 [3,1,0,0,6,8,11,9,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step401424 : Forces 13 101 14 [3,1,13,0,6,8,11,9,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401425 : Forces 13 101 14 [3,1,0,13,6,8,11,9,12,10,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step343904 : Forces 13 101 13 [3,1,0,0,6,8,11,9,12,10,5,2] [] Required := by
  refine splitGap ?_ step401423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401424⟩, step401425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247454 : Forces 13 101 12 [3,1,0,0,6,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step343901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343902⟩, step343903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343905 : Forces 13 101 13 [3,1,0,0,6,8,0,9,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step343906 : Forces 13 101 13 [3,1,12,0,6,8,0,9,11,10,5,2] [] Required := by
  refine priced 2 [(1,p 0x3c73982908)] ?_
  decide +kernel

theorem step343907 : Forces 13 101 13 [3,1,0,12,6,8,0,9,11,10,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step343908 : Forces 13 101 13 [3,1,0,0,6,8,12,9,11,10,5,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step247455 : Forces 13 101 12 [3,1,0,0,6,8,0,9,11,10,5,2] [] Required := by
  refine splitGap ?_ step343905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343906⟩, step343907⟩, True.intro⟩, True.intro⟩, step343908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162101 : Forces 13 101 11 [3,1,0,0,6,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step247451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247452⟩, step247453⟩, True.intro⟩, True.intro⟩, step247454⟩, True.intro⟩, step247455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96910 : Forces 13 101 10 [3,1,0,0,6,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step162096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162097⟩, step162098⟩, True.intro⟩, True.intro⟩, step162099⟩, True.intro⟩, step162100⟩, step162101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162102 : Forces 13 101 11 [3,1,0,0,6,8,0,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step162103 : Forces 13 101 11 [3,1,10,0,6,8,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step247456 : Forces 13 101 12 [3,1,0,10,6,8,0,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step247457 : Forces 13 101 12 [3,1,11,10,6,8,0,0,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step343909 : Forces 13 101 13 [3,1,0,10,6,8,11,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343910 : Forces 13 101 13 [3,1,12,10,6,8,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step401426 : Forces 13 101 14 [3,1,0,10,6,8,11,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401427 : Forces 13 101 14 [3,1,13,10,6,8,11,12,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step444016 : Forces 13 101 16 [3,1,0,10,6,8,11,12,9,13,5,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step444017 : Forces 13 101 16 [3,1,15,10,6,8,11,12,9,13,5,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step431044 : Forces 13 101 15 [3,1,0,10,6,8,11,12,9,13,5,2] [] Required := by
  refine splitGap ?_ step444016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401428 : Forces 13 101 14 [3,1,0,10,6,8,11,12,9,13,5,2] [] Required := by
  refine advance 4 6 ?_ step431044
  decide +kernel

theorem step343911 : Forces 13 101 13 [3,1,0,10,6,8,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step401426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343912 : Forces 13 101 13 [3,1,0,10,6,8,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247458 : Forces 13 101 12 [3,1,0,10,6,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step343909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343911⟩, True.intro⟩, step343912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343913 : Forces 13 101 13 [3,1,0,10,6,8,0,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343914 : Forces 13 101 13 [3,1,12,10,6,8,0,11,9,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step343915 : Forces 13 101 13 [3,1,0,10,6,8,12,11,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step401429 : Forces 13 101 14 [3,1,0,10,6,8,0,11,9,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401430 : Forces 13 101 14 [3,1,13,10,6,8,0,11,9,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401431 : Forces 13 101 14 [3,1,0,10,6,8,13,11,9,12,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step343916 : Forces 13 101 13 [3,1,0,10,6,8,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step401429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247459 : Forces 13 101 12 [3,1,0,10,6,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step343913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343915⟩, True.intro⟩, True.intro⟩, step343916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247460 : Forces 13 101 12 [3,1,0,10,6,8,0,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step162104 : Forces 13 101 11 [3,1,0,10,6,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step247456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247458⟩, step247459⟩, True.intro⟩, step247460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247461 : Forces 13 101 12 [3,1,0,0,6,8,10,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step247462 : Forces 13 101 12 [3,1,11,0,6,8,10,0,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step343917 : Forces 13 101 13 [3,1,0,11,6,8,10,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343918 : Forces 13 101 13 [3,1,12,11,6,8,10,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step401432 : Forces 13 101 14 [3,1,0,11,6,8,10,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401433 : Forces 13 101 14 [3,1,13,11,6,8,10,12,9,0,5,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step401434 : Forces 13 101 14 [3,1,0,11,6,8,10,12,9,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step343919 : Forces 13 101 13 [3,1,0,11,6,8,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step401432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343920 : Forces 13 101 13 [3,1,0,11,6,8,10,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step247463 : Forces 13 101 12 [3,1,0,11,6,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step343917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343919⟩, True.intro⟩, step343920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343921 : Forces 13 101 13 [3,1,0,0,6,8,10,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444018 : Forces 13 101 16 [3,1,12,0,6,8,10,11,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444019 : Forces 13 101 16 [3,1,12,15,6,8,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step444020 : Forces 13 101 16 [3,1,12,0,6,8,10,11,9,15,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step431045 : Forces 13 101 15 [3,1,12,0,6,8,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step444018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401435 : Forces 13 101 14 [3,1,12,0,6,8,10,11,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step431045
  decide +kernel

theorem step343922 : Forces 13 101 13 [3,1,12,0,6,8,10,11,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step401435
  decide +kernel

theorem step343923 : Forces 13 101 13 [3,1,0,12,6,8,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step343924 : Forces 13 101 13 [3,1,0,0,6,8,10,11,9,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247464 : Forces 13 101 12 [3,1,0,0,6,8,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step343921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343922⟩, step343923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247465 : Forces 13 101 12 [3,1,0,0,6,8,10,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162105 : Forces 13 101 11 [3,1,0,0,6,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step247461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247462⟩, step247463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247464⟩, True.intro⟩, step247465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247466 : Forces 13 101 12 [3,1,0,0,6,8,0,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step247467 : Forces 13 101 12 [3,1,11,0,6,8,0,10,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step343925 : Forces 13 101 13 [3,1,0,11,6,8,0,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343926 : Forces 13 101 13 [3,1,12,11,6,8,0,10,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step401436 : Forces 13 101 14 [3,1,0,11,6,8,12,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401437 : Forces 13 101 14 [3,1,13,11,6,8,12,10,9,0,5,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step401438 : Forces 13 101 14 [3,1,0,11,6,8,12,10,9,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step343927 : Forces 13 101 13 [3,1,0,11,6,8,12,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step401436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343928 : Forces 13 101 13 [3,1,0,11,6,8,0,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247468 : Forces 13 101 12 [3,1,0,11,6,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step343925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343927⟩, True.intro⟩, True.intro⟩, step343928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247469 : Forces 13 101 12 [3,1,0,0,6,8,11,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step343929 : Forces 13 101 13 [3,1,0,0,6,8,0,10,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step343930 : Forces 13 101 13 [3,1,12,0,6,8,0,10,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step343931 : Forces 13 101 13 [3,1,0,12,6,8,0,10,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step343932 : Forces 13 101 13 [3,1,0,0,6,8,12,10,9,11,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step247470 : Forces 13 101 12 [3,1,0,0,6,8,0,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step343929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343930⟩, step343931⟩, True.intro⟩, True.intro⟩, step343932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162106 : Forces 13 101 11 [3,1,0,0,6,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step247466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247467⟩, step247468⟩, True.intro⟩, True.intro⟩, step247469⟩, True.intro⟩, True.intro⟩, step247470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247471 : Forces 13 101 12 [3,1,0,0,6,8,0,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step247472 : Forces 13 101 12 [3,1,11,0,6,8,0,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step247473 : Forces 13 101 12 [3,1,0,11,6,8,0,0,9,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step247474 : Forces 13 101 12 [3,1,0,0,6,8,11,0,9,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step343933 : Forces 13 101 13 [3,1,0,0,6,8,0,11,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step343934 : Forces 13 101 13 [3,1,12,0,6,8,0,11,9,10,5,2] [] Required := by
  refine priced 11 [(1,p 0x44739858841842082102),(2,p 0x4473982908),(1,p 0x3c73982908)] ?_
  decide +kernel

theorem step343935 : Forces 13 101 13 [3,1,0,12,6,8,0,11,9,10,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step343936 : Forces 13 101 13 [3,1,0,0,6,8,12,11,9,10,5,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step247475 : Forces 13 101 12 [3,1,0,0,6,8,0,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step343933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343934⟩, step343935⟩, True.intro⟩, True.intro⟩, step343936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162107 : Forces 13 101 11 [3,1,0,0,6,8,0,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step247471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247472⟩, step247473⟩, True.intro⟩, True.intro⟩, step247474⟩, step247475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96911 : Forces 13 101 10 [3,1,0,0,6,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step162102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162103⟩, step162104⟩, True.intro⟩, True.intro⟩, step162105⟩, step162106⟩, True.intro⟩, step162107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96912 : Forces 13 101 10 [3,1,0,0,6,8,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step47202 : Forces 13 101 9 [3,1,0,0,6,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step96906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96907⟩, step96908⟩, True.intro⟩, True.intro⟩, step96909⟩, step96910⟩, step96911⟩, step96912⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
