import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step148795 : Forces 13 101 11 [1,7,0,4,9,6,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step148796 : Forces 13 101 11 [1,7,10,4,9,6,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step226792 : Forces 13 101 12 [1,7,0,4,9,6,10,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step226793 : Forces 13 101 12 [1,7,11,4,9,6,10,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step319863 : Forces 13 101 13 [1,7,0,4,9,6,10,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step319864 : Forces 13 101 13 [1,7,12,4,9,6,10,11,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step425026 : Forces 13 101 15 [1,7,0,4,9,6,10,11,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425027 : Forces 13 101 15 [1,7,14,4,9,6,10,11,12,0,3,2] [] Required := by
  refine collision 2 6 6 9 33 ?_
  decide +kernel

theorem step425028 : Forces 13 101 15 [1,7,0,4,9,6,10,11,12,14,3,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step388468 : Forces 13 101 14 [1,7,0,4,9,6,10,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step425026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319865 : Forces 13 101 13 [1,7,0,4,9,6,10,11,12,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388468
  decide +kernel

theorem step319866 : Forces 13 101 13 [1,7,0,4,9,6,10,11,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step226794 : Forces 13 101 12 [1,7,0,4,9,6,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step319863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319865⟩, step319866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319867 : Forces 13 101 13 [1,7,0,4,9,6,10,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319868 : Forces 13 101 13 [1,7,12,4,9,6,10,0,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step425029 : Forces 13 101 15 [1,7,0,4,9,6,10,12,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425030 : Forces 13 101 15 [1,7,14,4,9,6,10,12,11,0,3,2] [] Required := by
  refine collision 2 6 6 9 33 ?_
  decide +kernel

theorem step425031 : Forces 13 101 15 [1,7,0,4,9,6,10,12,11,14,3,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step388469 : Forces 13 101 14 [1,7,0,4,9,6,10,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step425029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319869 : Forces 13 101 13 [1,7,0,4,9,6,10,12,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388469
  decide +kernel

theorem step319870 : Forces 13 101 13 [1,7,0,4,9,6,10,0,11,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step226795 : Forces 13 101 12 [1,7,0,4,9,6,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step319867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319869⟩, True.intro⟩, step319870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226796 : Forces 13 101 12 [1,7,0,4,9,6,10,0,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148797 : Forces 13 101 11 [1,7,0,4,9,6,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step226792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226794⟩, step226795⟩, step226796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226797 : Forces 13 101 12 [1,7,0,4,9,6,0,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step226798 : Forces 13 101 12 [1,7,11,4,9,6,0,10,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step319871 : Forces 13 101 13 [1,7,0,4,9,6,11,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step319872 : Forces 13 101 13 [1,7,12,4,9,6,11,10,0,0,3,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step425032 : Forces 13 101 15 [1,7,0,4,9,6,11,10,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425033 : Forces 13 101 15 [1,7,14,4,9,6,11,10,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step425034 : Forces 13 101 15 [1,7,0,4,9,6,11,10,12,14,3,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step388470 : Forces 13 101 14 [1,7,0,4,9,6,11,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step425032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319873 : Forces 13 101 13 [1,7,0,4,9,6,11,10,12,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388470
  decide +kernel

theorem step319874 : Forces 13 101 13 [1,7,0,4,9,6,11,10,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226799 : Forces 13 101 12 [1,7,0,4,9,6,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step319871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319873⟩, step319874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319875 : Forces 13 101 13 [1,7,0,4,9,6,0,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step319876 : Forces 13 101 13 [1,7,12,4,9,6,0,10,11,0,3,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step425035 : Forces 13 101 15 [1,7,0,4,9,6,12,10,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425036 : Forces 13 101 15 [1,7,14,4,9,6,12,10,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step425037 : Forces 13 101 15 [1,7,0,4,9,6,12,10,11,14,3,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step388471 : Forces 13 101 14 [1,7,0,4,9,6,12,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step425035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319877 : Forces 13 101 13 [1,7,0,4,9,6,12,10,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388471
  decide +kernel

theorem step319878 : Forces 13 101 13 [1,7,0,4,9,6,0,10,11,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step226800 : Forces 13 101 12 [1,7,0,4,9,6,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step319875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319877⟩, True.intro⟩, True.intro⟩, step319878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319879 : Forces 13 101 13 [1,7,0,4,9,6,0,10,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step319880 : Forces 13 101 13 [1,7,12,4,9,6,0,10,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319881 : Forces 13 101 13 [1,7,0,4,9,6,12,10,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step450331 : Forces 13 101 18 [1,7,0,4,9,6,0,10,12,11,3,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step450332 : Forces 13 101 18 [1,7,17,4,9,6,0,10,12,11,3,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step450333 : Forces 13 101 18 [1,7,0,4,9,6,17,10,12,11,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step448447 : Forces 13 101 17 [1,7,0,4,9,6,0,10,12,11,3,2] [] Required := by
  refine splitGap ?_ step450331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441782 : Forces 13 101 16 [1,7,0,4,9,6,0,10,12,11,3,2] [] Required := by
  refine advance 9 12 ?_ step448447
  decide +kernel

theorem step425038 : Forces 13 101 15 [1,7,0,4,9,6,0,10,12,11,3,2] [] Required := by
  refine advance 4 6 ?_ step441782
  decide +kernel

theorem step388472 : Forces 13 101 14 [1,7,0,4,9,6,0,10,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425038
  decide +kernel

theorem step319882 : Forces 13 101 13 [1,7,0,4,9,6,0,10,12,11,3,2] [] Required := by
  refine advance 3 5 ?_ step388472
  decide +kernel

theorem step226801 : Forces 13 101 12 [1,7,0,4,9,6,0,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step319879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319881⟩, True.intro⟩, step319882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148798 : Forces 13 101 11 [1,7,0,4,9,6,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step226797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226799⟩, True.intro⟩, step226800⟩, step226801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226802 : Forces 13 101 12 [1,7,0,4,9,6,0,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step226803 : Forces 13 101 12 [1,7,11,4,9,6,0,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step319883 : Forces 13 101 13 [1,7,0,4,9,6,11,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319884 : Forces 13 101 13 [1,7,12,4,9,6,11,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step425039 : Forces 13 101 15 [1,7,0,4,9,6,11,12,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425040 : Forces 13 101 15 [1,7,14,4,9,6,11,12,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step425041 : Forces 13 101 15 [1,7,0,4,9,6,11,12,10,14,3,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step388473 : Forces 13 101 14 [1,7,0,4,9,6,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step425039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319885 : Forces 13 101 13 [1,7,0,4,9,6,11,12,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388473
  decide +kernel

theorem step319886 : Forces 13 101 13 [1,7,0,4,9,6,11,0,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226804 : Forces 13 101 12 [1,7,0,4,9,6,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step319883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319885⟩, True.intro⟩, step319886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319887 : Forces 13 101 13 [1,7,0,4,9,6,0,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step319888 : Forces 13 101 13 [1,7,12,4,9,6,0,11,10,0,3,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step425042 : Forces 13 101 15 [1,7,0,4,9,6,12,11,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425043 : Forces 13 101 15 [1,7,14,4,9,6,12,11,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step425044 : Forces 13 101 15 [1,7,0,4,9,6,12,11,10,14,3,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step388474 : Forces 13 101 14 [1,7,0,4,9,6,12,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step425042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319889 : Forces 13 101 13 [1,7,0,4,9,6,12,11,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388474
  decide +kernel

theorem step319890 : Forces 13 101 13 [1,7,0,4,9,6,0,11,10,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step226805 : Forces 13 101 12 [1,7,0,4,9,6,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step319887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319889⟩, True.intro⟩, True.intro⟩, step319890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319891 : Forces 13 101 13 [1,7,0,4,9,6,0,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step319892 : Forces 13 101 13 [1,7,12,4,9,6,0,0,10,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319893 : Forces 13 101 13 [1,7,0,4,9,6,12,0,10,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x842018c6)] ?_
  decide +kernel

theorem step450334 : Forces 13 101 18 [1,7,0,4,9,6,0,12,10,11,3,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step450335 : Forces 13 101 18 [1,7,17,4,9,6,0,12,10,11,3,2] [] Required := by
  refine collision 1 3 8 11 24 ?_
  decide +kernel

theorem step450336 : Forces 13 101 18 [1,7,0,4,9,6,17,12,10,11,3,2] [] Required := by
  refine collision 3 7 7 11 36 ?_
  decide +kernel

theorem step448448 : Forces 13 101 17 [1,7,0,4,9,6,0,12,10,11,3,2] [] Required := by
  refine splitGap ?_ step450334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441783 : Forces 13 101 16 [1,7,0,4,9,6,0,12,10,11,3,2] [] Required := by
  refine advance 9 12 ?_ step448448
  decide +kernel

theorem step425045 : Forces 13 101 15 [1,7,0,4,9,6,0,12,10,11,3,2] [] Required := by
  refine advance 4 6 ?_ step441783
  decide +kernel

theorem step388475 : Forces 13 101 14 [1,7,0,4,9,6,0,12,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425045
  decide +kernel

theorem step319894 : Forces 13 101 13 [1,7,0,4,9,6,0,12,10,11,3,2] [] Required := by
  refine advance 3 5 ?_ step388475
  decide +kernel

theorem step226806 : Forces 13 101 12 [1,7,0,4,9,6,0,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step319891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319893⟩, step319894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148799 : Forces 13 101 11 [1,7,0,4,9,6,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step226802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226804⟩, step226805⟩, True.intro⟩, step226806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148800 : Forces 13 101 11 [1,7,0,4,9,6,0,0,0,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step87067 : Forces 13 101 10 [1,7,0,4,9,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step148795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148797⟩, step148798⟩, step148799⟩, step148800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148801 : Forces 13 101 11 [1,7,0,4,0,6,9,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step226807 : Forces 13 101 12 [1,7,10,4,0,6,9,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step226808 : Forces 13 101 12 [1,7,10,4,11,6,9,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step226809 : Forces 13 101 12 [1,7,10,4,0,6,9,11,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step319895 : Forces 13 101 13 [1,7,10,4,0,6,9,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step319896 : Forces 13 101 13 [1,7,10,4,12,6,9,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step319897 : Forces 13 101 13 [1,7,10,4,0,6,9,12,11,0,3,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step319898 : Forces 13 101 13 [1,7,10,4,0,6,9,0,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step226810 : Forces 13 101 12 [1,7,10,4,0,6,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step319895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319896⟩, True.intro⟩, True.intro⟩, step319897⟩, True.intro⟩, step319898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226811 : Forces 13 101 12 [1,7,10,4,0,6,9,0,0,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step148802 : Forces 13 101 11 [1,7,10,4,0,6,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step226807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226808⟩, True.intro⟩, True.intro⟩, step226809⟩, step226810⟩, step226811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226812 : Forces 13 101 12 [1,7,0,4,10,6,9,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step226813 : Forces 13 101 12 [1,7,11,4,10,6,9,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step226814 : Forces 13 101 12 [1,7,0,4,10,6,9,11,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step319899 : Forces 13 101 13 [1,7,0,4,10,6,9,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319900 : Forces 13 101 13 [1,7,12,4,10,6,9,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step388476 : Forces 13 101 14 [1,7,0,4,10,6,9,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388477 : Forces 13 101 14 [1,7,13,4,10,6,9,12,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step388478 : Forces 13 101 14 [1,7,0,4,10,6,9,12,11,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step319901 : Forces 13 101 13 [1,7,0,4,10,6,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step388476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319902 : Forces 13 101 13 [1,7,0,4,10,6,9,0,11,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step226815 : Forces 13 101 12 [1,7,0,4,10,6,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step319899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319901⟩, True.intro⟩, step319902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226816 : Forces 13 101 12 [1,7,0,4,10,6,9,0,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step148803 : Forces 13 101 11 [1,7,0,4,10,6,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step226812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226814⟩, step226815⟩, step226816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226817 : Forces 13 101 12 [1,7,0,4,0,6,9,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step226818 : Forces 13 101 12 [1,7,11,4,0,6,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step226819 : Forces 13 101 12 [1,7,0,4,11,6,9,10,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step319903 : Forces 13 101 13 [1,7,0,4,0,6,9,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319904 : Forces 13 101 13 [1,7,12,4,0,6,9,10,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step388479 : Forces 13 101 14 [1,7,0,4,12,6,9,10,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388480 : Forces 13 101 14 [1,7,13,4,12,6,9,10,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step388481 : Forces 13 101 14 [1,7,0,4,12,6,9,10,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319905 : Forces 13 101 13 [1,7,0,4,12,6,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step388479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319906 : Forces 13 101 13 [1,7,0,4,0,6,9,10,11,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step226820 : Forces 13 101 12 [1,7,0,4,0,6,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step319903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319904⟩, True.intro⟩, step319905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319907 : Forces 13 101 13 [1,7,0,4,0,6,9,10,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step319908 : Forces 13 101 13 [1,7,12,4,0,6,9,10,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319909 : Forces 13 101 13 [1,7,0,4,12,6,9,10,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step388482 : Forces 13 101 14 [1,7,0,4,0,6,9,10,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388483 : Forces 13 101 14 [1,7,13,4,0,6,9,10,12,11,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step388484 : Forces 13 101 14 [1,7,0,4,13,6,9,10,12,11,3,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step319910 : Forces 13 101 13 [1,7,0,4,0,6,9,10,12,11,3,2] [] Required := by
  refine splitGap ?_ step388482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388483⟩, True.intro⟩, step388484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226821 : Forces 13 101 12 [1,7,0,4,0,6,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step319907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319908⟩, True.intro⟩, step319909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148804 : Forces 13 101 11 [1,7,0,4,0,6,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step226817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226818⟩, True.intro⟩, step226819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226820⟩, step226821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226822 : Forces 13 101 12 [1,7,0,4,0,6,9,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step226823 : Forces 13 101 12 [1,7,11,4,0,6,9,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step226824 : Forces 13 101 12 [1,7,0,4,11,6,9,0,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step319911 : Forces 13 101 13 [1,7,0,4,0,6,9,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319912 : Forces 13 101 13 [1,7,12,4,0,6,9,11,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step388485 : Forces 13 101 14 [1,7,0,4,12,6,9,11,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388486 : Forces 13 101 14 [1,7,13,4,12,6,9,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step388487 : Forces 13 101 14 [1,7,0,4,12,6,9,11,10,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319913 : Forces 13 101 13 [1,7,0,4,12,6,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step388485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319914 : Forces 13 101 13 [1,7,0,4,0,6,9,11,10,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step226825 : Forces 13 101 12 [1,7,0,4,0,6,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step319911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319912⟩, True.intro⟩, step319913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319915 : Forces 13 101 13 [1,7,0,4,0,6,9,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step319916 : Forces 13 101 13 [1,7,12,4,0,6,9,0,10,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319917 : Forces 13 101 13 [1,7,0,4,12,6,9,0,10,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step319918 : Forces 13 101 13 [1,7,0,4,0,6,9,12,10,11,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step226826 : Forces 13 101 12 [1,7,0,4,0,6,9,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step319915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319916⟩, True.intro⟩, step319917⟩, True.intro⟩, True.intro⟩, step319918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148805 : Forces 13 101 11 [1,7,0,4,0,6,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step226822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226823⟩, True.intro⟩, step226824⟩, True.intro⟩, True.intro⟩, step226825⟩, True.intro⟩, step226826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148806 : Forces 13 101 11 [1,7,0,4,0,6,9,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step87068 : Forces 13 101 10 [1,7,0,4,0,6,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step148801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148802⟩, True.intro⟩, step148803⟩, True.intro⟩, True.intro⟩, step148804⟩, step148805⟩, step148806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148807 : Forces 13 101 11 [1,7,0,4,0,6,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226827 : Forces 13 101 12 [1,7,10,4,0,6,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step226828 : Forces 13 101 12 [1,7,10,4,11,6,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step226829 : Forces 13 101 12 [1,7,10,4,0,6,11,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step319919 : Forces 13 101 13 [1,7,10,4,0,6,0,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step319920 : Forces 13 101 13 [1,7,10,4,12,6,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step319921 : Forces 13 101 13 [1,7,10,4,0,6,12,9,11,0,3,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step319922 : Forces 13 101 13 [1,7,10,4,0,6,0,9,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step226830 : Forces 13 101 12 [1,7,10,4,0,6,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step319919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319920⟩, True.intro⟩, step319921⟩, True.intro⟩, True.intro⟩, step319922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226831 : Forces 13 101 12 [1,7,10,4,0,6,0,9,0,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step148808 : Forces 13 101 11 [1,7,10,4,0,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step226827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226828⟩, True.intro⟩, step226829⟩, True.intro⟩, step226830⟩, step226831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226832 : Forces 13 101 12 [1,7,0,4,10,6,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step226833 : Forces 13 101 12 [1,7,11,4,10,6,0,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step226834 : Forces 13 101 12 [1,7,0,4,10,6,11,9,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step226835 : Forces 13 101 12 [1,7,0,4,10,6,0,9,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step226836 : Forces 13 101 12 [1,7,0,4,10,6,0,9,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step148809 : Forces 13 101 11 [1,7,0,4,10,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step226832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226834⟩, True.intro⟩, step226835⟩, step226836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226837 : Forces 13 101 12 [1,7,0,4,0,6,10,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step226838 : Forces 13 101 12 [1,7,11,4,0,6,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step319923 : Forces 13 101 13 [1,7,0,4,11,6,10,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step319924 : Forces 13 101 13 [1,7,12,4,11,6,10,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step319925 : Forces 13 101 13 [1,7,0,4,11,6,10,9,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step319926 : Forces 13 101 13 [1,7,0,4,11,6,10,9,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226839 : Forces 13 101 12 [1,7,0,4,11,6,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step319923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319925⟩, step319926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319927 : Forces 13 101 13 [1,7,0,4,0,6,10,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319928 : Forces 13 101 13 [1,7,12,4,0,6,10,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step319929 : Forces 13 101 13 [1,7,0,4,12,6,10,9,11,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step388488 : Forces 13 101 14 [1,7,0,4,0,6,10,9,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388489 : Forces 13 101 14 [1,7,13,4,0,6,10,9,11,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388490 : Forces 13 101 14 [1,7,0,4,13,6,10,9,11,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step319930 : Forces 13 101 13 [1,7,0,4,0,6,10,9,11,12,3,2] [] Required := by
  refine splitGap ?_ step388488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388489⟩, True.intro⟩, step388490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226840 : Forces 13 101 12 [1,7,0,4,0,6,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step319927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319928⟩, True.intro⟩, step319929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226841 : Forces 13 101 12 [1,7,0,4,0,6,10,9,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148810 : Forces 13 101 11 [1,7,0,4,0,6,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step226837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226838⟩, True.intro⟩, step226839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226840⟩, step226841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226842 : Forces 13 101 12 [1,7,0,4,0,6,0,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226843 : Forces 13 101 12 [1,7,11,4,0,6,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step319931 : Forces 13 101 13 [1,7,0,4,11,6,0,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step319932 : Forces 13 101 13 [1,7,12,4,11,6,0,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step319933 : Forces 13 101 13 [1,7,0,4,11,6,12,9,10,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step319934 : Forces 13 101 13 [1,7,0,4,11,6,0,9,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226844 : Forces 13 101 12 [1,7,0,4,11,6,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step319931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319933⟩, True.intro⟩, True.intro⟩, step319934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319935 : Forces 13 101 13 [1,7,0,4,0,6,11,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319936 : Forces 13 101 13 [1,7,12,4,0,6,11,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step388491 : Forces 13 101 14 [1,7,0,4,12,6,11,9,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388492 : Forces 13 101 14 [1,7,13,4,12,6,11,9,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step388493 : Forces 13 101 14 [1,7,0,4,12,6,11,9,10,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319937 : Forces 13 101 13 [1,7,0,4,12,6,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step388491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319938 : Forces 13 101 13 [1,7,0,4,0,6,11,9,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226845 : Forces 13 101 12 [1,7,0,4,0,6,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step319935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319936⟩, True.intro⟩, step319937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319939 : Forces 13 101 13 [1,7,0,4,0,6,0,9,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step319940 : Forces 13 101 13 [1,7,12,4,0,6,0,9,10,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319941 : Forces 13 101 13 [1,7,0,4,12,6,0,9,10,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step319942 : Forces 13 101 13 [1,7,0,4,0,6,12,9,10,11,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step226846 : Forces 13 101 12 [1,7,0,4,0,6,0,9,10,11,3,2] [] Required := by
  refine splitGap ?_ step319939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319940⟩, True.intro⟩, step319941⟩, True.intro⟩, step319942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148811 : Forces 13 101 11 [1,7,0,4,0,6,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step226842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226843⟩, True.intro⟩, step226844⟩, True.intro⟩, step226845⟩, True.intro⟩, True.intro⟩, step226846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226847 : Forces 13 101 12 [1,7,0,4,0,6,0,9,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226848 : Forces 13 101 12 [1,7,11,4,0,6,0,9,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step226849 : Forces 13 101 12 [1,7,0,4,11,6,0,9,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step319943 : Forces 13 101 13 [1,7,0,4,0,6,11,9,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step319944 : Forces 13 101 13 [1,7,12,4,0,6,11,9,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step425046 : Forces 13 101 15 [1,7,0,4,12,6,11,9,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step425047 : Forces 13 101 15 [1,7,14,4,12,6,11,9,0,10,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step425048 : Forces 13 101 15 [1,7,0,4,12,6,11,9,14,10,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step388494 : Forces 13 101 14 [1,7,0,4,12,6,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step425046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319945 : Forces 13 101 13 [1,7,0,4,12,6,11,9,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388494
  decide +kernel

theorem step425049 : Forces 13 101 15 [1,7,0,4,0,6,11,9,12,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step425050 : Forces 13 101 15 [1,7,14,4,0,6,11,9,12,10,3,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step425051 : Forces 13 101 15 [1,7,0,4,14,6,11,9,12,10,3,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step388495 : Forces 13 101 14 [1,7,0,4,0,6,11,9,12,10,3,2] [] Required := by
  refine splitGap ?_ step425049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425050⟩, True.intro⟩, step425051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319946 : Forces 13 101 13 [1,7,0,4,0,6,11,9,12,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388495
  decide +kernel

theorem step226850 : Forces 13 101 12 [1,7,0,4,0,6,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step319943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319944⟩, True.intro⟩, step319945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319947 : Forces 13 101 13 [1,7,0,4,0,6,0,9,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step319948 : Forces 13 101 13 [1,7,12,4,0,6,0,9,11,10,3,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step425052 : Forces 13 101 15 [1,7,0,4,12,6,0,9,11,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step425053 : Forces 13 101 15 [1,7,14,4,12,6,0,9,11,10,3,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step425054 : Forces 13 101 15 [1,7,0,4,12,6,14,9,11,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step388496 : Forces 13 101 14 [1,7,0,4,12,6,0,9,11,10,3,2] [] Required := by
  refine splitGap ?_ step425052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319949 : Forces 13 101 13 [1,7,0,4,12,6,0,9,11,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388496
  decide +kernel

theorem step319950 : Forces 13 101 13 [1,7,0,4,0,6,12,9,11,10,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step226851 : Forces 13 101 12 [1,7,0,4,0,6,0,9,11,10,3,2] [] Required := by
  refine splitGap ?_ step319947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319948⟩, True.intro⟩, step319949⟩, True.intro⟩, step319950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148812 : Forces 13 101 11 [1,7,0,4,0,6,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step226847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226848⟩, True.intro⟩, step226849⟩, True.intro⟩, step226850⟩, True.intro⟩, step226851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87069 : Forces 13 101 10 [1,7,0,4,0,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step148807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148808⟩, True.intro⟩, step148809⟩, True.intro⟩, step148810⟩, True.intro⟩, step148811⟩, step148812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148813 : Forces 13 101 11 [1,7,0,4,0,6,0,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226852 : Forces 13 101 12 [1,7,10,4,0,6,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step226853 : Forces 13 101 12 [1,7,10,4,11,6,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step226854 : Forces 13 101 12 [1,7,10,4,0,6,11,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step319951 : Forces 13 101 13 [1,7,10,4,0,6,0,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step319952 : Forces 13 101 13 [1,7,10,4,12,6,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step319953 : Forces 13 101 13 [1,7,10,4,0,6,12,11,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step319954 : Forces 13 101 13 [1,7,10,4,0,6,0,11,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step226855 : Forces 13 101 12 [1,7,10,4,0,6,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step319951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319952⟩, True.intro⟩, step319953⟩, True.intro⟩, True.intro⟩, step319954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226856 : Forces 13 101 12 [1,7,10,4,0,6,0,0,9,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step148814 : Forces 13 101 11 [1,7,10,4,0,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step226852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226853⟩, True.intro⟩, step226854⟩, step226855⟩, True.intro⟩, step226856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226857 : Forces 13 101 12 [1,7,0,4,10,6,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step226858 : Forces 13 101 12 [1,7,11,4,10,6,0,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step319955 : Forces 13 101 13 [1,7,0,4,10,6,11,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319956 : Forces 13 101 13 [1,7,12,4,10,6,11,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step388497 : Forces 13 101 14 [1,7,0,4,10,6,11,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388498 : Forces 13 101 14 [1,7,13,4,10,6,11,12,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step388499 : Forces 13 101 14 [1,7,0,4,10,6,11,12,9,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step319957 : Forces 13 101 13 [1,7,0,4,10,6,11,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step388497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319958 : Forces 13 101 13 [1,7,0,4,10,6,11,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226859 : Forces 13 101 12 [1,7,0,4,10,6,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step319955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319957⟩, True.intro⟩, step319958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226860 : Forces 13 101 12 [1,7,0,4,10,6,0,11,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step226861 : Forces 13 101 12 [1,7,0,4,10,6,0,0,9,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step148815 : Forces 13 101 11 [1,7,0,4,10,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step226857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226859⟩, step226860⟩, True.intro⟩, step226861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226862 : Forces 13 101 12 [1,7,0,4,0,6,10,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step319959 : Forces 13 101 13 [1,7,11,4,0,6,10,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step319960 : Forces 13 101 13 [1,7,11,4,12,6,10,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step319961 : Forces 13 101 13 [1,7,11,4,0,6,10,12,9,0,3,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step319962 : Forces 13 101 13 [1,7,11,4,0,6,10,0,9,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step226863 : Forces 13 101 12 [1,7,11,4,0,6,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step319959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319960⟩, True.intro⟩, True.intro⟩, step319961⟩, True.intro⟩, step319962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319963 : Forces 13 101 13 [1,7,0,4,11,6,10,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319964 : Forces 13 101 13 [1,7,12,4,11,6,10,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step319965 : Forces 13 101 13 [1,7,0,4,11,6,10,12,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step319966 : Forces 13 101 13 [1,7,0,4,11,6,10,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226864 : Forces 13 101 12 [1,7,0,4,11,6,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step319963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319965⟩, True.intro⟩, step319966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319967 : Forces 13 101 13 [1,7,0,4,0,6,10,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319968 : Forces 13 101 13 [1,7,12,4,0,6,10,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step319969 : Forces 13 101 13 [1,7,0,4,12,6,10,11,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step319970 : Forces 13 101 13 [1,7,0,4,0,6,10,11,9,12,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step226865 : Forces 13 101 12 [1,7,0,4,0,6,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step319967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319968⟩, True.intro⟩, step319969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226866 : Forces 13 101 12 [1,7,0,4,0,6,10,0,9,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148816 : Forces 13 101 11 [1,7,0,4,0,6,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step226862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226863⟩, True.intro⟩, step226864⟩, True.intro⟩, True.intro⟩, step226865⟩, True.intro⟩, step226866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226867 : Forces 13 101 12 [1,7,0,4,0,6,0,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226868 : Forces 13 101 12 [1,7,11,4,0,6,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step319971 : Forces 13 101 13 [1,7,0,4,11,6,0,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step319972 : Forces 13 101 13 [1,7,12,4,11,6,0,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step388500 : Forces 13 101 14 [1,7,0,4,11,6,12,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388501 : Forces 13 101 14 [1,7,13,4,11,6,12,10,9,0,3,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step388502 : Forces 13 101 14 [1,7,0,4,11,6,12,10,9,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step319973 : Forces 13 101 13 [1,7,0,4,11,6,12,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step388500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319974 : Forces 13 101 13 [1,7,0,4,11,6,0,10,9,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226869 : Forces 13 101 12 [1,7,0,4,11,6,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step319971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319973⟩, True.intro⟩, True.intro⟩, step319974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319975 : Forces 13 101 13 [1,7,0,4,0,6,11,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319976 : Forces 13 101 13 [1,7,12,4,0,6,11,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step388503 : Forces 13 101 14 [1,7,0,4,12,6,11,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388504 : Forces 13 101 14 [1,7,13,4,12,6,11,10,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step388505 : Forces 13 101 14 [1,7,0,4,12,6,11,10,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319977 : Forces 13 101 13 [1,7,0,4,12,6,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step388503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319978 : Forces 13 101 13 [1,7,0,4,0,6,11,10,9,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226870 : Forces 13 101 12 [1,7,0,4,0,6,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step319975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319976⟩, True.intro⟩, step319977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319979 : Forces 13 101 13 [1,7,0,4,0,6,0,10,9,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step319980 : Forces 13 101 13 [1,7,12,4,0,6,0,10,9,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319981 : Forces 13 101 13 [1,7,0,4,12,6,0,10,9,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step388506 : Forces 13 101 14 [1,7,0,4,0,6,12,10,9,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388507 : Forces 13 101 14 [1,7,13,4,0,6,12,10,9,11,3,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step388508 : Forces 13 101 14 [1,7,0,4,13,6,12,10,9,11,3,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step319982 : Forces 13 101 13 [1,7,0,4,0,6,12,10,9,11,3,2] [] Required := by
  refine splitGap ?_ step388506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388507⟩, True.intro⟩, step388508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226871 : Forces 13 101 12 [1,7,0,4,0,6,0,10,9,11,3,2] [] Required := by
  refine splitGap ?_ step319979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319980⟩, True.intro⟩, step319981⟩, True.intro⟩, step319982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148817 : Forces 13 101 11 [1,7,0,4,0,6,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step226867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226868⟩, True.intro⟩, step226869⟩, True.intro⟩, step226870⟩, True.intro⟩, True.intro⟩, step226871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226872 : Forces 13 101 12 [1,7,0,4,0,6,0,0,9,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226873 : Forces 13 101 12 [1,7,11,4,0,6,0,0,9,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step226874 : Forces 13 101 12 [1,7,0,4,11,6,0,0,9,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step319983 : Forces 13 101 13 [1,7,0,4,0,6,11,0,9,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step319984 : Forces 13 101 13 [1,7,12,4,0,6,11,0,9,10,3,2] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step319985 : Forces 13 101 13 [1,7,0,4,12,6,11,0,9,10,3,2] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step425055 : Forces 13 101 15 [1,7,0,4,0,6,11,12,9,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step425056 : Forces 13 101 15 [1,7,14,4,0,6,11,12,9,10,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step425057 : Forces 13 101 15 [1,7,0,4,14,6,11,12,9,10,3,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step388509 : Forces 13 101 14 [1,7,0,4,0,6,11,12,9,10,3,2] [] Required := by
  refine splitGap ?_ step425055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425056⟩, True.intro⟩, step425057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319986 : Forces 13 101 13 [1,7,0,4,0,6,11,12,9,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388509
  decide +kernel

theorem step226875 : Forces 13 101 12 [1,7,0,4,0,6,11,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step319983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319984⟩, True.intro⟩, step319985⟩, True.intro⟩, True.intro⟩, step319986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319987 : Forces 13 101 13 [1,7,0,4,0,6,0,11,9,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step319988 : Forces 13 101 13 [1,7,12,4,0,6,0,11,9,10,3,2] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step319989 : Forces 13 101 13 [1,7,0,4,12,6,0,11,9,10,3,2] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step425058 : Forces 13 101 15 [1,7,0,4,0,6,12,11,9,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step425059 : Forces 13 101 15 [1,7,14,4,0,6,12,11,9,10,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step425060 : Forces 13 101 15 [1,7,0,4,14,6,12,11,9,10,3,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step388510 : Forces 13 101 14 [1,7,0,4,0,6,12,11,9,10,3,2] [] Required := by
  refine splitGap ?_ step425058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425059⟩, True.intro⟩, step425060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319990 : Forces 13 101 13 [1,7,0,4,0,6,12,11,9,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388510
  decide +kernel

theorem step226876 : Forces 13 101 12 [1,7,0,4,0,6,0,11,9,10,3,2] [] Required := by
  refine splitGap ?_ step319987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319988⟩, True.intro⟩, step319989⟩, True.intro⟩, step319990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148818 : Forces 13 101 11 [1,7,0,4,0,6,0,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step226872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226873⟩, True.intro⟩, step226874⟩, True.intro⟩, step226875⟩, step226876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87070 : Forces 13 101 10 [1,7,0,4,0,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step148813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148814⟩, True.intro⟩, step148815⟩, True.intro⟩, step148816⟩, step148817⟩, True.intro⟩, step148818⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
