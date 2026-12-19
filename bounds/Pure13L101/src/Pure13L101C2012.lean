import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96976 : Forces 13 101 10 [3,1,0,0,0,6,0,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96977 : Forces 13 101 10 [3,1,9,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step162348 : Forces 13 101 11 [3,1,0,9,0,6,0,0,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162349 : Forces 13 101 11 [3,1,10,9,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x134d11ce61a2948)] ?_
  decide +kernel

theorem step248094 : Forces 13 101 12 [3,1,0,9,10,6,0,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step248095 : Forces 13 101 12 [3,1,11,9,10,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step344825 : Forces 13 101 13 [3,1,0,9,10,6,11,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step344826 : Forces 13 101 13 [3,1,12,9,10,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431220 : Forces 13 101 15 [3,1,0,9,10,6,11,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431221 : Forces 13 101 15 [3,1,14,9,10,6,11,12,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431222 : Forces 13 101 15 [3,1,0,9,10,6,11,12,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step401924 : Forces 13 101 14 [3,1,0,9,10,6,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step431220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344827 : Forces 13 101 13 [3,1,0,9,10,6,11,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401924
  decide +kernel

theorem step344828 : Forces 13 101 13 [3,1,0,9,10,6,11,0,12,8,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step248096 : Forces 13 101 12 [3,1,0,9,10,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step344825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344827⟩, step344828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344829 : Forces 13 101 13 [3,1,0,9,10,6,0,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step344830 : Forces 13 101 13 [3,1,12,9,10,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431223 : Forces 13 101 15 [3,1,0,9,10,6,12,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431224 : Forces 13 101 15 [3,1,14,9,10,6,12,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431225 : Forces 13 101 15 [3,1,0,9,10,6,12,11,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step401925 : Forces 13 101 14 [3,1,0,9,10,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step431223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344831 : Forces 13 101 13 [3,1,0,9,10,6,12,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401925
  decide +kernel

theorem step344832 : Forces 13 101 13 [3,1,0,9,10,6,0,11,12,8,5,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step248097 : Forces 13 101 12 [3,1,0,9,10,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step344829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344831⟩, True.intro⟩, step344832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248098 : Forces 13 101 12 [3,1,0,9,10,6,0,0,11,8,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step162350 : Forces 13 101 11 [3,1,0,9,10,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step248094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248096⟩, step248097⟩, step248098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248099 : Forces 13 101 12 [3,1,0,9,0,6,10,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step248100 : Forces 13 101 12 [3,1,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step344833 : Forces 13 101 13 [3,1,0,9,11,6,10,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step344834 : Forces 13 101 13 [3,1,12,9,11,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431226 : Forces 13 101 15 [3,1,0,9,11,6,10,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431227 : Forces 13 101 15 [3,1,14,9,11,6,10,12,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431228 : Forces 13 101 15 [3,1,0,9,11,6,10,12,14,8,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step401926 : Forces 13 101 14 [3,1,0,9,11,6,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step431226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344835 : Forces 13 101 13 [3,1,0,9,11,6,10,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401926
  decide +kernel

theorem step344836 : Forces 13 101 13 [3,1,0,9,11,6,10,0,12,8,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step248101 : Forces 13 101 12 [3,1,0,9,11,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step344833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344835⟩, step344836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344837 : Forces 13 101 13 [3,1,0,9,0,6,10,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step344838 : Forces 13 101 13 [3,1,12,9,0,6,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step344839 : Forces 13 101 13 [3,1,0,9,12,6,10,11,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step344840 : Forces 13 101 13 [3,1,0,9,0,6,10,11,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step248102 : Forces 13 101 12 [3,1,0,9,0,6,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step344837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344838⟩, True.intro⟩, step344839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344841 : Forces 13 101 13 [3,1,0,9,0,6,10,0,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step344842 : Forces 13 101 13 [3,1,12,9,0,6,10,0,11,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431229 : Forces 13 101 15 [3,1,0,9,12,6,10,0,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step431230 : Forces 13 101 15 [3,1,14,9,12,6,10,0,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431231 : Forces 13 101 15 [3,1,0,9,12,6,10,14,11,8,5,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step401927 : Forces 13 101 14 [3,1,0,9,12,6,10,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step431229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344843 : Forces 13 101 13 [3,1,0,9,12,6,10,0,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401927
  decide +kernel

theorem step431232 : Forces 13 101 15 [3,1,0,9,0,6,10,12,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step431233 : Forces 13 101 15 [3,1,14,9,0,6,10,12,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431234 : Forces 13 101 15 [3,1,0,9,14,6,10,12,11,8,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step401928 : Forces 13 101 14 [3,1,0,9,0,6,10,12,11,8,5,2] [] Required := by
  refine splitGap ?_ step431232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431233⟩, True.intro⟩, step431234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344844 : Forces 13 101 13 [3,1,0,9,0,6,10,12,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401928
  decide +kernel

theorem step248103 : Forces 13 101 12 [3,1,0,9,0,6,10,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step344841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344842⟩, True.intro⟩, step344843⟩, True.intro⟩, True.intro⟩, step344844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162351 : Forces 13 101 11 [3,1,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step248099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248100⟩, True.intro⟩, step248101⟩, True.intro⟩, True.intro⟩, step248102⟩, step248103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248104 : Forces 13 101 12 [3,1,0,9,0,6,0,10,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248105 : Forces 13 101 12 [3,1,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step344845 : Forces 13 101 13 [3,1,0,9,11,6,0,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step344846 : Forces 13 101 13 [3,1,12,9,11,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431235 : Forces 13 101 15 [3,1,0,9,11,6,12,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431236 : Forces 13 101 15 [3,1,14,9,11,6,12,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431237 : Forces 13 101 15 [3,1,0,9,11,6,12,10,14,8,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step401929 : Forces 13 101 14 [3,1,0,9,11,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step431235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344847 : Forces 13 101 13 [3,1,0,9,11,6,12,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401929
  decide +kernel

theorem step344848 : Forces 13 101 13 [3,1,0,9,11,6,0,10,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step248106 : Forces 13 101 12 [3,1,0,9,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step344845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344847⟩, True.intro⟩, step344848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344849 : Forces 13 101 13 [3,1,0,9,0,6,11,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step344850 : Forces 13 101 13 [3,1,12,9,0,6,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step344851 : Forces 13 101 13 [3,1,0,9,12,6,11,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step344852 : Forces 13 101 13 [3,1,0,9,0,6,11,10,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step248107 : Forces 13 101 12 [3,1,0,9,0,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step344849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344850⟩, True.intro⟩, step344851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344853 : Forces 13 101 13 [3,1,0,9,0,6,0,10,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step344854 : Forces 13 101 13 [3,1,12,9,0,6,0,10,11,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step344855 : Forces 13 101 13 [3,1,0,9,12,6,0,10,11,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step344856 : Forces 13 101 13 [3,1,0,9,0,6,12,10,11,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step248108 : Forces 13 101 12 [3,1,0,9,0,6,0,10,11,8,5,2] [] Required := by
  refine splitGap ?_ step344853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344854⟩, True.intro⟩, step344855⟩, True.intro⟩, step344856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162352 : Forces 13 101 11 [3,1,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step248104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248105⟩, True.intro⟩, step248106⟩, True.intro⟩, step248107⟩, True.intro⟩, step248108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248109 : Forces 13 101 12 [3,1,0,9,0,6,0,0,10,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248110 : Forces 13 101 12 [3,1,11,9,0,6,0,0,10,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step344857 : Forces 13 101 13 [3,1,0,9,11,6,0,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step344858 : Forces 13 101 13 [3,1,12,9,11,6,0,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step344859 : Forces 13 101 13 [3,1,0,9,11,6,12,0,10,8,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step431238 : Forces 13 101 15 [3,1,0,9,11,6,0,12,10,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step431239 : Forces 13 101 15 [3,1,14,9,11,6,0,12,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431240 : Forces 13 101 15 [3,1,0,9,11,6,14,12,10,8,5,2] [] Required := by
  refine collision 3 6 6 8 26 ?_
  decide +kernel

theorem step401930 : Forces 13 101 14 [3,1,0,9,11,6,0,12,10,8,5,2] [] Required := by
  refine splitGap ?_ step431238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344860 : Forces 13 101 13 [3,1,0,9,11,6,0,12,10,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401930
  decide +kernel

theorem step248111 : Forces 13 101 12 [3,1,0,9,11,6,0,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step344857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344859⟩, step344860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344861 : Forces 13 101 13 [3,1,0,9,0,6,11,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step344862 : Forces 13 101 13 [3,1,12,9,0,6,11,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step344863 : Forces 13 101 13 [3,1,0,9,12,6,11,0,10,8,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step344864 : Forces 13 101 13 [3,1,0,9,0,6,11,12,10,8,5,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step248112 : Forces 13 101 12 [3,1,0,9,0,6,11,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step344861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344862⟩, True.intro⟩, step344863⟩, True.intro⟩, True.intro⟩, step344864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344865 : Forces 13 101 13 [3,1,0,9,0,6,0,11,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step344866 : Forces 13 101 13 [3,1,12,9,0,6,0,11,10,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step344867 : Forces 13 101 13 [3,1,0,9,12,6,0,11,10,8,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step344868 : Forces 13 101 13 [3,1,0,9,0,6,12,11,10,8,5,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step248113 : Forces 13 101 12 [3,1,0,9,0,6,0,11,10,8,5,2] [] Required := by
  refine splitGap ?_ step344865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344866⟩, True.intro⟩, step344867⟩, True.intro⟩, step344868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162353 : Forces 13 101 11 [3,1,0,9,0,6,0,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step248109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248110⟩, True.intro⟩, step248111⟩, True.intro⟩, step248112⟩, step248113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96978 : Forces 13 101 10 [3,1,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step162348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162349⟩, True.intro⟩, step162350⟩, True.intro⟩, step162351⟩, step162352⟩, step162353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96979 : Forces 13 101 10 [3,1,0,0,9,6,0,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step96980 : Forces 13 101 10 [3,1,0,0,0,6,9,0,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step162354 : Forces 13 101 11 [3,1,0,0,0,6,0,9,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step162355 : Forces 13 101 11 [3,1,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xa92941120e61a58841842082102),(1,p 0x264a5020e71a2108),(1,p 0x264a501ce71a2108),(3,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step248114 : Forces 13 101 12 [3,1,0,10,0,6,0,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248115 : Forces 13 101 12 [3,1,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step344869 : Forces 13 101 13 [3,1,0,10,11,6,0,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step344870 : Forces 13 101 13 [3,1,12,10,11,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step344871 : Forces 13 101 13 [3,1,0,10,11,6,12,9,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step344872 : Forces 13 101 13 [3,1,0,10,11,6,0,9,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step248116 : Forces 13 101 12 [3,1,0,10,11,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step344869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344871⟩, True.intro⟩, step344872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344873 : Forces 13 101 13 [3,1,0,10,0,6,11,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step344874 : Forces 13 101 13 [3,1,12,10,0,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431241 : Forces 13 101 15 [3,1,0,10,12,6,11,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431242 : Forces 13 101 15 [3,1,14,10,12,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431243 : Forces 13 101 15 [3,1,0,10,12,6,11,9,14,8,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step401931 : Forces 13 101 14 [3,1,0,10,12,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step431241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344875 : Forces 13 101 13 [3,1,0,10,12,6,11,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401931
  decide +kernel

theorem step344876 : Forces 13 101 13 [3,1,0,10,0,6,11,9,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step248117 : Forces 13 101 12 [3,1,0,10,0,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step344873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344874⟩, True.intro⟩, step344875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248118 : Forces 13 101 12 [3,1,0,10,0,6,0,9,11,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162356 : Forces 13 101 11 [3,1,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step248114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248115⟩, True.intro⟩, step248116⟩, True.intro⟩, step248117⟩, True.intro⟩, step248118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248119 : Forces 13 101 12 [3,1,0,0,10,6,0,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step248120 : Forces 13 101 12 [3,1,11,0,10,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step344877 : Forces 13 101 13 [3,1,0,11,10,6,0,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step344878 : Forces 13 101 13 [3,1,12,11,10,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step344879 : Forces 13 101 13 [3,1,0,11,10,6,12,9,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step344880 : Forces 13 101 13 [3,1,0,11,10,6,0,9,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step248121 : Forces 13 101 12 [3,1,0,11,10,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step344877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344879⟩, True.intro⟩, step344880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344881 : Forces 13 101 13 [3,1,0,0,10,6,11,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step344882 : Forces 13 101 13 [3,1,12,0,10,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431244 : Forces 13 101 15 [3,1,0,12,10,6,11,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431245 : Forces 13 101 15 [3,1,14,12,10,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431246 : Forces 13 101 15 [3,1,0,12,10,6,11,9,14,8,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step401932 : Forces 13 101 14 [3,1,0,12,10,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step431244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344883 : Forces 13 101 13 [3,1,0,12,10,6,11,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401932
  decide +kernel

theorem step344884 : Forces 13 101 13 [3,1,0,0,10,6,11,9,12,8,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step248122 : Forces 13 101 12 [3,1,0,0,10,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step344881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344882⟩, step344883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344885 : Forces 13 101 13 [3,1,0,0,10,6,0,9,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step344886 : Forces 13 101 13 [3,1,12,0,10,6,0,9,11,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step344887 : Forces 13 101 13 [3,1,0,12,10,6,0,9,11,8,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step344888 : Forces 13 101 13 [3,1,0,0,10,6,12,9,11,8,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step248123 : Forces 13 101 12 [3,1,0,0,10,6,0,9,11,8,5,2] [] Required := by
  refine splitGap ?_ step344885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344886⟩, step344887⟩, True.intro⟩, True.intro⟩, step344888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162357 : Forces 13 101 11 [3,1,0,0,10,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step248119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248120⟩, step248121⟩, True.intro⟩, True.intro⟩, step248122⟩, True.intro⟩, step248123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248124 : Forces 13 101 12 [3,1,0,0,0,6,10,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step248125 : Forces 13 101 12 [3,1,11,0,0,6,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step344889 : Forces 13 101 13 [3,1,0,11,0,6,10,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step344890 : Forces 13 101 13 [3,1,12,11,0,6,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431247 : Forces 13 101 15 [3,1,0,11,12,6,10,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431248 : Forces 13 101 15 [3,1,14,11,12,6,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431249 : Forces 13 101 15 [3,1,0,11,12,6,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step401933 : Forces 13 101 14 [3,1,0,11,12,6,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step431247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344891 : Forces 13 101 13 [3,1,0,11,12,6,10,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401933
  decide +kernel

theorem step344892 : Forces 13 101 13 [3,1,0,11,0,6,10,9,12,8,5,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step248126 : Forces 13 101 12 [3,1,0,11,0,6,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step344889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344890⟩, True.intro⟩, step344891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344893 : Forces 13 101 13 [3,1,0,0,11,6,10,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step344894 : Forces 13 101 13 [3,1,12,0,11,6,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431250 : Forces 13 101 15 [3,1,0,12,11,6,10,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431251 : Forces 13 101 15 [3,1,14,12,11,6,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431252 : Forces 13 101 15 [3,1,0,12,11,6,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step401934 : Forces 13 101 14 [3,1,0,12,11,6,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step431250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344895 : Forces 13 101 13 [3,1,0,12,11,6,10,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401934
  decide +kernel

theorem step344896 : Forces 13 101 13 [3,1,0,0,11,6,10,9,12,8,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step248127 : Forces 13 101 12 [3,1,0,0,11,6,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step344893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344894⟩, step344895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248128 : Forces 13 101 12 [3,1,0,0,0,6,10,9,11,8,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step162358 : Forces 13 101 11 [3,1,0,0,0,6,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step248124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248125⟩, step248126⟩, step248127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162359 : Forces 13 101 11 [3,1,0,0,0,6,0,9,10,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step96981 : Forces 13 101 10 [3,1,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step162354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162355⟩, step162356⟩, step162357⟩, True.intro⟩, step162358⟩, True.intro⟩, step162359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96982 : Forces 13 101 10 [3,1,0,0,0,6,0,0,9,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47214 : Forces 13 101 9 [3,1,0,0,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step96976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96977⟩, step96978⟩, step96979⟩, True.intro⟩, step96980⟩, step96981⟩, step96982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47215 : Forces 13 101 9 [3,1,0,0,0,0,6,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step47216 : Forces 13 101 9 [3,1,8,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x6554c941c79e58841842082102),(1,p 0x6554c941c79a58841842082102),(1,p 0x6534c841c79a58841842082102),(1,p 0x154c84206962108),(4,p 0x55321081a294a),(1,p 0x25291a294a)] ?_
  decide +kernel

end Pure13L101
