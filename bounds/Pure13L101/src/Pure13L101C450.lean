import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step113303 : Forces 13 101 11 [1,5,0,0,8,9,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180959 : Forces 13 101 12 [1,5,10,0,8,9,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step268798 : Forces 13 101 13 [1,5,10,11,8,9,0,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step268799 : Forces 13 101 13 [1,5,10,11,8,9,12,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step268800 : Forces 13 101 13 [1,5,10,11,8,9,0,2,12,0,4,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step268801 : Forces 13 101 13 [1,5,10,11,8,9,0,2,0,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step180960 : Forces 13 101 12 [1,5,10,11,8,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268799⟩, True.intro⟩, step268800⟩, step268801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268802 : Forces 13 101 13 [1,5,10,0,8,9,11,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step268803 : Forces 13 101 13 [1,5,10,12,8,9,11,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step268804 : Forces 13 101 13 [1,5,10,0,8,9,11,2,12,0,4,3] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step268805 : Forces 13 101 13 [1,5,10,0,8,9,11,2,0,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step180961 : Forces 13 101 12 [1,5,10,0,8,9,11,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268804⟩, step268805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268806 : Forces 13 101 13 [1,5,10,0,8,9,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step268807 : Forces 13 101 13 [1,5,10,12,8,9,0,2,11,0,4,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c8),(2,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step268808 : Forces 13 101 13 [1,5,10,0,8,9,12,2,11,0,4,3] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step268809 : Forces 13 101 13 [1,5,10,0,8,9,0,2,11,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step180962 : Forces 13 101 12 [1,5,10,0,8,9,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step268806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268807⟩, True.intro⟩, True.intro⟩, step268808⟩, True.intro⟩, True.intro⟩, step268809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180963 : Forces 13 101 12 [1,5,10,0,8,9,0,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step113304 : Forces 13 101 11 [1,5,10,0,8,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180960⟩, True.intro⟩, True.intro⟩, step180961⟩, True.intro⟩, step180962⟩, step180963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180964 : Forces 13 101 12 [1,5,0,10,8,9,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step180965 : Forces 13 101 12 [1,5,11,10,8,9,0,2,0,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step268810 : Forces 13 101 13 [1,5,0,10,8,9,11,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step268811 : Forces 13 101 13 [1,5,12,10,8,9,11,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step268812 : Forces 13 101 13 [1,5,0,10,8,9,11,2,12,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step408506 : Forces 13 101 15 [1,5,0,10,8,9,11,2,0,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408507 : Forces 13 101 15 [1,5,14,10,8,9,11,2,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step408508 : Forces 13 101 15 [1,5,0,10,8,9,11,2,14,12,4,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step358225 : Forces 13 101 14 [1,5,0,10,8,9,11,2,0,12,4,3] [] Required := by
  refine splitGap ?_ step408506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268813 : Forces 13 101 13 [1,5,0,10,8,9,11,2,0,12,4,3] [] Required := by
  refine advance 6 8 ?_ step358225
  decide +kernel

theorem step180966 : Forces 13 101 12 [1,5,0,10,8,9,11,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268812⟩, step268813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268814 : Forces 13 101 13 [1,5,0,10,8,9,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step268815 : Forces 13 101 13 [1,5,12,10,8,9,0,2,11,0,4,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step268816 : Forces 13 101 13 [1,5,0,10,8,9,12,2,11,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step268817 : Forces 13 101 13 [1,5,0,10,8,9,0,2,11,12,4,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step180967 : Forces 13 101 12 [1,5,0,10,8,9,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step268814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268816⟩, True.intro⟩, True.intro⟩, step268817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180968 : Forces 13 101 12 [1,5,0,10,8,9,0,2,0,11,4,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step113305 : Forces 13 101 11 [1,5,0,10,8,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180966⟩, True.intro⟩, step180967⟩, step180968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180969 : Forces 13 101 12 [1,5,0,0,8,9,10,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step180970 : Forces 13 101 12 [1,5,11,0,8,9,10,2,0,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step180971 : Forces 13 101 12 [1,5,0,11,8,9,10,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step180972 : Forces 13 101 12 [1,5,0,0,8,9,10,2,11,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step358226 : Forces 13 101 14 [1,5,0,0,8,9,10,2,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step358227 : Forces 13 101 14 [1,5,13,0,8,9,10,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step358228 : Forces 13 101 14 [1,5,0,13,8,9,10,2,0,11,4,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step358229 : Forces 13 101 14 [1,5,0,0,8,9,10,2,13,11,4,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268818 : Forces 13 101 13 [1,5,0,0,8,9,10,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step358226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358227⟩, step358228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180973 : Forces 13 101 12 [1,5,0,0,8,9,10,2,0,11,4,3] [] Required := by
  refine advance 6 8 ?_ step268818
  decide +kernel

theorem step113306 : Forces 13 101 11 [1,5,0,0,8,9,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180970⟩, step180971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180972⟩, step180973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180974 : Forces 13 101 12 [1,5,0,0,8,9,0,2,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step180975 : Forces 13 101 12 [1,5,11,0,8,9,0,2,10,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step358230 : Forces 13 101 14 [1,5,0,11,8,9,0,2,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358231 : Forces 13 101 14 [1,5,13,11,8,9,0,2,10,0,4,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step358232 : Forces 13 101 14 [1,5,0,11,8,9,13,2,10,0,4,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step358233 : Forces 13 101 14 [1,5,0,11,8,9,0,2,10,13,4,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step268819 : Forces 13 101 13 [1,5,0,11,8,9,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step358230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358232⟩, True.intro⟩, True.intro⟩, step358233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180976 : Forces 13 101 12 [1,5,0,11,8,9,0,2,10,0,4,3] [] Required := by
  refine advance 7 9 ?_ step268819
  decide +kernel

theorem step180977 : Forces 13 101 12 [1,5,0,0,8,9,11,2,10,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step180978 : Forces 13 101 12 [1,5,0,0,8,9,0,2,10,11,4,3] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step113307 : Forces 13 101 11 [1,5,0,0,8,9,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step180974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180975⟩, step180976⟩, True.intro⟩, True.intro⟩, step180977⟩, True.intro⟩, True.intro⟩, step180978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113308 : Forces 13 101 11 [1,5,0,0,8,9,0,2,0,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step60724 : Forces 13 101 10 [1,5,0,0,8,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113304⟩, step113305⟩, True.intro⟩, True.intro⟩, step113306⟩, True.intro⟩, step113307⟩, step113308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113309 : Forces 13 101 11 [1,5,0,0,8,0,9,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268820 : Forces 13 101 13 [1,5,10,0,8,0,9,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step358234 : Forces 13 101 14 [1,5,10,12,8,0,9,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step358235 : Forces 13 101 14 [1,5,10,12,8,13,9,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step358236 : Forces 13 101 14 [1,5,10,12,8,0,9,2,13,0,4,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step358237 : Forces 13 101 14 [1,5,10,12,8,0,9,2,0,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step268821 : Forces 13 101 13 [1,5,10,12,8,0,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358235⟩, True.intro⟩, True.intro⟩, step358236⟩, step358237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358238 : Forces 13 101 14 [1,5,10,0,8,12,9,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step358239 : Forces 13 101 14 [1,5,10,13,8,12,9,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step358240 : Forces 13 101 14 [1,5,10,0,8,12,9,2,13,0,4,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step358241 : Forces 13 101 14 [1,5,10,0,8,12,9,2,0,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step268822 : Forces 13 101 13 [1,5,10,0,8,12,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358240⟩, step358241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268823 : Forces 13 101 13 [1,5,10,0,8,0,9,2,12,0,4,3] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step268824 : Forces 13 101 13 [1,5,10,0,8,0,9,2,0,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step180979 : Forces 13 101 12 [1,5,10,0,8,0,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268821⟩, True.intro⟩, step268822⟩, True.intro⟩, True.intro⟩, step268823⟩, step268824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113310 : Forces 13 101 11 [1,5,10,0,8,0,9,2,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step180979
  decide +kernel

theorem step268825 : Forces 13 101 13 [1,5,0,10,8,0,9,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step268826 : Forces 13 101 13 [1,5,12,10,8,0,9,2,0,0,4,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step358242 : Forces 13 101 14 [1,5,0,10,8,12,9,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step358243 : Forces 13 101 14 [1,5,13,10,8,12,9,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step358244 : Forces 13 101 14 [1,5,0,10,8,12,9,2,13,0,4,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step358245 : Forces 13 101 14 [1,5,0,10,8,12,9,2,0,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step268827 : Forces 13 101 13 [1,5,0,10,8,12,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358244⟩, step358245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358246 : Forces 13 101 14 [1,5,0,10,8,0,9,2,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step358247 : Forces 13 101 14 [1,5,13,10,8,0,9,2,12,0,4,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step358248 : Forces 13 101 14 [1,5,0,10,8,13,9,2,12,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step358249 : Forces 13 101 14 [1,5,0,10,8,0,9,2,12,13,4,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step268828 : Forces 13 101 13 [1,5,0,10,8,0,9,2,12,0,4,3] [] Required := by
  refine splitGap ?_ step358246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358247⟩, True.intro⟩, True.intro⟩, step358248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358250 : Forces 13 101 14 [1,5,0,10,8,0,9,2,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step358251 : Forces 13 101 14 [1,5,13,10,8,0,9,2,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step408509 : Forces 13 101 15 [1,5,0,10,8,13,9,2,0,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408510 : Forces 13 101 15 [1,5,14,10,8,13,9,2,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step408511 : Forces 13 101 15 [1,5,0,10,8,13,9,2,14,12,4,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step358252 : Forces 13 101 14 [1,5,0,10,8,13,9,2,0,12,4,3] [] Required := by
  refine splitGap ?_ step408509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358253 : Forces 13 101 14 [1,5,0,10,8,0,9,2,13,12,4,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step268829 : Forces 13 101 13 [1,5,0,10,8,0,9,2,0,12,4,3] [] Required := by
  refine splitGap ?_ step358250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358251⟩, True.intro⟩, True.intro⟩, step358252⟩, True.intro⟩, True.intro⟩, step358253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180980 : Forces 13 101 12 [1,5,0,10,8,0,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268826⟩, True.intro⟩, True.intro⟩, step268827⟩, True.intro⟩, True.intro⟩, step268828⟩, step268829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113311 : Forces 13 101 11 [1,5,0,10,8,0,9,2,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step180980
  decide +kernel

theorem step268830 : Forces 13 101 13 [1,5,0,0,8,10,9,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step268831 : Forces 13 101 13 [1,5,12,0,8,10,9,2,0,0,4,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step358254 : Forces 13 101 14 [1,5,0,12,8,10,9,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step358255 : Forces 13 101 14 [1,5,13,12,8,10,9,2,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step358256 : Forces 13 101 14 [1,5,0,12,8,10,9,2,13,0,4,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step358257 : Forces 13 101 14 [1,5,0,12,8,10,9,2,0,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step268832 : Forces 13 101 13 [1,5,0,12,8,10,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358256⟩, step358257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358258 : Forces 13 101 14 [1,5,0,0,8,10,9,2,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step358259 : Forces 13 101 14 [1,5,13,0,8,10,9,2,12,0,4,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step358260 : Forces 13 101 14 [1,5,0,13,8,10,9,2,12,0,4,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step358261 : Forces 13 101 14 [1,5,0,0,8,10,9,2,12,13,4,3] [] Required := by
  refine collision 4 8 8 11 29 ?_
  decide +kernel

theorem step268833 : Forces 13 101 13 [1,5,0,0,8,10,9,2,12,0,4,3] [] Required := by
  refine splitGap ?_ step358258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358259⟩, step358260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268834 : Forces 13 101 13 [1,5,0,0,8,10,9,2,0,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step180981 : Forces 13 101 12 [1,5,0,0,8,10,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268831⟩, step268832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268833⟩, step268834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113312 : Forces 13 101 11 [1,5,0,0,8,10,9,2,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step180981
  decide +kernel

theorem step113313 : Forces 13 101 11 [1,5,0,0,8,0,9,2,10,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step268835 : Forces 13 101 13 [1,5,0,0,8,0,9,2,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268836 : Forces 13 101 13 [1,5,12,0,8,0,9,2,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step358262 : Forces 13 101 14 [1,5,0,12,8,0,9,2,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step434058 : Forces 13 101 16 [1,5,13,12,8,0,9,2,0,10,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step445131 : Forces 13 101 17 [1,5,13,12,8,15,9,2,0,10,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step445132 : Forces 13 101 17 [1,5,13,12,8,15,9,2,16,10,4,3] [] Required := by
  refine collision 2 5 8 12 33 ?_
  decide +kernel

theorem step434059 : Forces 13 101 16 [1,5,13,12,8,15,9,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step445131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434060 : Forces 13 101 16 [1,5,13,12,8,0,9,2,15,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408512 : Forces 13 101 15 [1,5,13,12,8,0,9,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step434058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434059⟩, True.intro⟩, True.intro⟩, step434060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358263 : Forces 13 101 14 [1,5,13,12,8,0,9,2,0,10,4,3] [] Required := by
  refine advance 9 11 ?_ step408512
  decide +kernel

theorem step434061 : Forces 13 101 16 [1,5,0,12,8,13,9,2,0,10,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434062 : Forces 13 101 16 [1,5,15,12,8,13,9,2,0,10,4,3] [] Required := by
  refine collision 1 4 4 8 32 ?_
  decide +kernel

theorem step434063 : Forces 13 101 16 [1,5,0,12,8,13,9,2,15,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408513 : Forces 13 101 15 [1,5,0,12,8,13,9,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step434061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358264 : Forces 13 101 14 [1,5,0,12,8,13,9,2,0,10,4,3] [] Required := by
  refine advance 9 11 ?_ step408513
  decide +kernel

theorem step358265 : Forces 13 101 14 [1,5,0,12,8,0,9,2,13,10,4,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step268837 : Forces 13 101 13 [1,5,0,12,8,0,9,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step358262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358263⟩, True.intro⟩, True.intro⟩, step358264⟩, True.intro⟩, True.intro⟩, step358265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358266 : Forces 13 101 14 [1,5,0,0,8,12,9,2,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step358267 : Forces 13 101 14 [1,5,13,0,8,12,9,2,0,10,4,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step358268 : Forces 13 101 14 [1,5,0,13,8,12,9,2,0,10,4,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step358269 : Forces 13 101 14 [1,5,0,0,8,12,9,2,13,10,4,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step268838 : Forces 13 101 13 [1,5,0,0,8,12,9,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step358266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358267⟩, step358268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268839 : Forces 13 101 13 [1,5,0,0,8,0,9,2,12,10,4,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180982 : Forces 13 101 12 [1,5,0,0,8,0,9,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step268835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268836⟩, step268837⟩, True.intro⟩, step268838⟩, True.intro⟩, True.intro⟩, step268839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113314 : Forces 13 101 11 [1,5,0,0,8,0,9,2,0,10,4,3] [] Required := by
  refine advance 6 8 ?_ step180982
  decide +kernel

theorem step60725 : Forces 13 101 10 [1,5,0,0,8,0,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113310⟩, step113311⟩, True.intro⟩, step113312⟩, True.intro⟩, True.intro⟩, step113313⟩, step113314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113315 : Forces 13 101 11 [1,5,0,0,8,0,0,2,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step113316 : Forces 13 101 11 [1,5,10,0,8,0,0,2,9,0,4,3] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c831468a41852082902),(527,p 0x19314918a4134c831468a41852082902),(526,p 0x4463182108),(1053,p 0x318c)] ?_
  decide +kernel

theorem step113317 : Forces 13 101 11 [1,5,0,10,8,0,0,2,9,0,4,3] [] Required := by
  refine priced 28 [(1,p 0x19314918a4154c9314418834518828c2),(2,p 0x19314918a4134c831431882c518828c2)] ?_
  decide +kernel

theorem step268840 : Forces 13 101 13 [1,5,0,0,8,10,0,2,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step268841 : Forces 13 101 13 [1,5,12,0,8,10,0,2,9,0,4,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step358270 : Forces 13 101 14 [1,5,0,12,8,10,0,2,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358271 : Forces 13 101 14 [1,5,13,12,8,10,0,2,9,0,4,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step358272 : Forces 13 101 14 [1,5,0,12,8,10,13,2,9,0,4,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step358273 : Forces 13 101 14 [1,5,0,12,8,10,0,2,9,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step268842 : Forces 13 101 13 [1,5,0,12,8,10,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step358270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358272⟩, True.intro⟩, True.intro⟩, step358273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358274 : Forces 13 101 14 [1,5,0,0,8,10,12,2,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step358275 : Forces 13 101 14 [1,5,13,0,8,10,12,2,9,0,4,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step358276 : Forces 13 101 14 [1,5,0,13,8,10,12,2,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step358277 : Forces 13 101 14 [1,5,0,0,8,10,12,2,9,13,4,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step268843 : Forces 13 101 13 [1,5,0,0,8,10,12,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step358274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358275⟩, step358276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268844 : Forces 13 101 13 [1,5,0,0,8,10,0,2,9,12,4,3] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step180983 : Forces 13 101 12 [1,5,0,0,8,10,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step268840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268841⟩, step268842⟩, True.intro⟩, True.intro⟩, step268843⟩, True.intro⟩, True.intro⟩, step268844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113318 : Forces 13 101 11 [1,5,0,0,8,10,0,2,9,0,4,3] [] Required := by
  refine advance 7 9 ?_ step180983
  decide +kernel

theorem step113319 : Forces 13 101 11 [1,5,0,0,8,0,10,2,9,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step113320 : Forces 13 101 11 [1,5,0,0,8,0,0,2,9,10,4,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step60726 : Forces 13 101 10 [1,5,0,0,8,0,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step113315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113316⟩, step113317⟩, True.intro⟩, step113318⟩, step113319⟩, True.intro⟩, True.intro⟩, step113320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113321 : Forces 13 101 11 [1,5,0,0,8,0,0,2,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step113322 : Forces 13 101 11 [1,5,10,0,8,0,0,2,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step180984 : Forces 13 101 12 [1,5,0,10,8,0,0,2,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step180985 : Forces 13 101 12 [1,5,11,10,8,0,0,2,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step268845 : Forces 13 101 13 [1,5,0,10,8,11,0,2,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268846 : Forces 13 101 13 [1,5,12,10,8,11,0,2,0,9,4,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step434064 : Forces 13 101 16 [1,5,0,10,8,11,12,2,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434065 : Forces 13 101 16 [1,5,15,10,8,11,12,2,0,9,4,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step434066 : Forces 13 101 16 [1,5,0,10,8,11,12,2,15,9,4,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step408514 : Forces 13 101 15 [1,5,0,10,8,11,12,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step434064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358278 : Forces 13 101 14 [1,5,0,10,8,11,12,2,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step408514
  decide +kernel

theorem step268847 : Forces 13 101 13 [1,5,0,10,8,11,12,2,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step358278
  decide +kernel

theorem step268848 : Forces 13 101 13 [1,5,0,10,8,11,0,2,12,9,4,3] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step180986 : Forces 13 101 12 [1,5,0,10,8,11,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step268845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268847⟩, True.intro⟩, step268848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180987 : Forces 13 101 12 [1,5,0,10,8,0,11,2,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180988 : Forces 13 101 12 [1,5,0,10,8,0,0,2,11,9,4,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step113323 : Forces 13 101 11 [1,5,0,10,8,0,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step180984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180985⟩, True.intro⟩, True.intro⟩, step180986⟩, step180987⟩, True.intro⟩, step180988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180989 : Forces 13 101 12 [1,5,0,0,8,10,0,2,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180990 : Forces 13 101 12 [1,5,11,0,8,10,0,2,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step268849 : Forces 13 101 13 [1,5,0,11,8,10,0,2,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268850 : Forces 13 101 13 [1,5,12,11,8,10,0,2,0,9,4,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step434067 : Forces 13 101 16 [1,5,0,11,8,10,12,2,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434068 : Forces 13 101 16 [1,5,15,11,8,10,12,2,0,9,4,3] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step434069 : Forces 13 101 16 [1,5,0,11,8,10,12,2,15,9,4,3] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step408515 : Forces 13 101 15 [1,5,0,11,8,10,12,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step434067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358279 : Forces 13 101 14 [1,5,0,11,8,10,12,2,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step408515
  decide +kernel

theorem step268851 : Forces 13 101 13 [1,5,0,11,8,10,12,2,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step358279
  decide +kernel

theorem step268852 : Forces 13 101 13 [1,5,0,11,8,10,0,2,12,9,4,3] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step180991 : Forces 13 101 12 [1,5,0,11,8,10,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step268849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268851⟩, True.intro⟩, step268852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180992 : Forces 13 101 12 [1,5,0,0,8,10,11,2,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180993 : Forces 13 101 12 [1,5,0,0,8,10,0,2,11,9,4,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step113324 : Forces 13 101 11 [1,5,0,0,8,10,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step180989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180990⟩, step180991⟩, True.intro⟩, True.intro⟩, step180992⟩, True.intro⟩, step180993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180994 : Forces 13 101 12 [1,5,0,0,8,0,10,2,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180995 : Forces 13 101 12 [1,5,11,0,8,0,10,2,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step408516 : Forces 13 101 15 [1,5,0,11,8,0,10,2,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408517 : Forces 13 101 15 [1,5,14,11,8,0,10,2,0,9,4,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step434070 : Forces 13 101 16 [1,5,0,11,8,14,10,2,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434071 : Forces 13 101 16 [1,5,15,11,8,14,10,2,0,9,4,3] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step434072 : Forces 13 101 16 [1,5,0,11,8,14,10,2,15,9,4,3] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step408518 : Forces 13 101 15 [1,5,0,11,8,14,10,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step434070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408519 : Forces 13 101 15 [1,5,0,11,8,0,10,2,14,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step358280 : Forces 13 101 14 [1,5,0,11,8,0,10,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step408516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408517⟩, True.intro⟩, True.intro⟩, step408518⟩, True.intro⟩, True.intro⟩, step408519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268853 : Forces 13 101 13 [1,5,0,11,8,0,10,2,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step358280
  decide +kernel

theorem step180996 : Forces 13 101 12 [1,5,0,11,8,0,10,2,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step268853
  decide +kernel

theorem step408520 : Forces 13 101 15 [1,5,0,0,8,11,10,2,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step408521 : Forces 13 101 15 [1,5,14,0,8,11,10,2,0,9,4,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step434073 : Forces 13 101 16 [1,5,0,14,8,11,10,2,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434074 : Forces 13 101 16 [1,5,15,14,8,11,10,2,0,9,4,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step434075 : Forces 13 101 16 [1,5,0,14,8,11,10,2,15,9,4,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step408522 : Forces 13 101 15 [1,5,0,14,8,11,10,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step434073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408523 : Forces 13 101 15 [1,5,0,0,8,11,10,2,14,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step358281 : Forces 13 101 14 [1,5,0,0,8,11,10,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step408520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408521⟩, step408522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268854 : Forces 13 101 13 [1,5,0,0,8,11,10,2,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step358281
  decide +kernel

theorem step180997 : Forces 13 101 12 [1,5,0,0,8,11,10,2,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step268854
  decide +kernel

theorem step180998 : Forces 13 101 12 [1,5,0,0,8,0,10,2,11,9,4,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step113325 : Forces 13 101 11 [1,5,0,0,8,0,10,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step180994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180995⟩, step180996⟩, True.intro⟩, step180997⟩, True.intro⟩, True.intro⟩, step180998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113326 : Forces 13 101 11 [1,5,0,0,8,0,0,2,10,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step60727 : Forces 13 101 10 [1,5,0,0,8,0,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step113321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113322⟩, step113323⟩, True.intro⟩, step113324⟩, step113325⟩, True.intro⟩, step113326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60728 : Forces 13 101 10 [1,5,0,0,0,8,0,2,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step113327 : Forces 13 101 11 [1,5,9,0,0,8,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step180999 : Forces 13 101 12 [1,5,9,10,0,8,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step181000 : Forces 13 101 12 [1,5,9,10,11,8,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step181001 : Forces 13 101 12 [1,5,9,10,0,8,11,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step268855 : Forces 13 101 13 [1,5,9,10,0,8,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step445133 : Forces 13 101 17 [1,5,9,10,12,8,0,2,11,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445134 : Forces 13 101 17 [1,5,9,10,12,8,16,2,11,0,4,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step445135 : Forces 13 101 17 [1,5,9,10,12,8,0,2,11,16,4,3] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step434076 : Forces 13 101 16 [1,5,9,10,12,8,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step445133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445134⟩, True.intro⟩, True.intro⟩, step445135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408524 : Forces 13 101 15 [1,5,9,10,12,8,0,2,11,0,4,3] [] Required := by
  refine advance 0 3 ?_ step434076
  decide +kernel

theorem step358282 : Forces 13 101 14 [1,5,9,10,12,8,0,2,11,0,4,3] [] Required := by
  refine advance 1 3 ?_ step408524
  decide +kernel

theorem step268856 : Forces 13 101 13 [1,5,9,10,12,8,0,2,11,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358282
  decide +kernel

theorem step268857 : Forces 13 101 13 [1,5,9,10,0,8,12,2,11,0,4,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step268858 : Forces 13 101 13 [1,5,9,10,0,8,0,2,11,12,4,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step181002 : Forces 13 101 12 [1,5,9,10,0,8,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step268855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268856⟩, True.intro⟩, step268857⟩, True.intro⟩, True.intro⟩, step268858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181003 : Forces 13 101 12 [1,5,9,10,0,8,0,2,0,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step113328 : Forces 13 101 11 [1,5,9,10,0,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181000⟩, True.intro⟩, step181001⟩, True.intro⟩, step181002⟩, step181003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181004 : Forces 13 101 12 [1,5,9,0,10,8,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step268859 : Forces 13 101 13 [1,5,9,11,10,8,0,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step268860 : Forces 13 101 13 [1,5,9,11,10,8,12,2,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step268861 : Forces 13 101 13 [1,5,9,11,10,8,0,2,12,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step268862 : Forces 13 101 13 [1,5,9,11,10,8,0,2,0,12,4,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a041ce)] ?_
  decide +kernel

theorem step181005 : Forces 13 101 12 [1,5,9,11,10,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268860⟩, True.intro⟩, step268861⟩, step268862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181006 : Forces 13 101 12 [1,5,9,0,10,8,11,2,0,0,4,3] [] Required := by
  refine priced 10000 [(1667,p 0x6532528162106),(1666,p 0x174c94a02908),(1667,p 0x154c94a02108)] ?_
  decide +kernel

theorem step268863 : Forces 13 101 13 [1,5,9,0,10,8,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step445136 : Forces 13 101 17 [1,5,9,12,10,8,0,2,11,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445137 : Forces 13 101 17 [1,5,9,12,10,8,16,2,11,0,4,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step445138 : Forces 13 101 17 [1,5,9,12,10,8,0,2,11,16,4,3] [] Required := by
  refine collision 2 5 8 11 31 ?_
  decide +kernel

theorem step434077 : Forces 13 101 16 [1,5,9,12,10,8,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step445136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445137⟩, True.intro⟩, True.intro⟩, step445138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408525 : Forces 13 101 15 [1,5,9,12,10,8,0,2,11,0,4,3] [] Required := by
  refine advance 0 3 ?_ step434077
  decide +kernel

theorem step358283 : Forces 13 101 14 [1,5,9,12,10,8,0,2,11,0,4,3] [] Required := by
  refine advance 1 3 ?_ step408525
  decide +kernel

theorem step268864 : Forces 13 101 13 [1,5,9,12,10,8,0,2,11,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358283
  decide +kernel

theorem step268865 : Forces 13 101 13 [1,5,9,0,10,8,12,2,11,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step268866 : Forces 13 101 13 [1,5,9,0,10,8,0,2,11,12,4,3] [] Required := by
  refine priced 2 [(1,p 0x839c2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step181007 : Forces 13 101 12 [1,5,9,0,10,8,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step268863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268864⟩, True.intro⟩, True.intro⟩, step268865⟩, True.intro⟩, True.intro⟩, step268866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181008 : Forces 13 101 12 [1,5,9,0,10,8,0,2,0,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step113329 : Forces 13 101 11 [1,5,9,0,10,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181005⟩, True.intro⟩, True.intro⟩, step181006⟩, True.intro⟩, step181007⟩, step181008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113330 : Forces 13 101 11 [1,5,9,0,0,8,10,2,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x174c94a06922106)] ?_
  decide +kernel

theorem step181009 : Forces 13 101 12 [1,5,9,0,0,8,0,2,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step358284 : Forces 13 101 14 [1,5,9,11,0,8,0,2,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step445139 : Forces 13 101 17 [1,5,9,11,13,8,0,2,10,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445140 : Forces 13 101 17 [1,5,9,11,13,8,16,2,10,0,4,3] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step445141 : Forces 13 101 17 [1,5,9,11,13,8,0,2,10,16,4,3] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step434078 : Forces 13 101 16 [1,5,9,11,13,8,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step445139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445140⟩, True.intro⟩, True.intro⟩, step445141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408526 : Forces 13 101 15 [1,5,9,11,13,8,0,2,10,0,4,3] [] Required := by
  refine advance 0 3 ?_ step434078
  decide +kernel

theorem step358285 : Forces 13 101 14 [1,5,9,11,13,8,0,2,10,0,4,3] [] Required := by
  refine advance 1 3 ?_ step408526
  decide +kernel

theorem step358286 : Forces 13 101 14 [1,5,9,11,0,8,13,2,10,0,4,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step358287 : Forces 13 101 14 [1,5,9,11,0,8,0,2,10,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step268867 : Forces 13 101 13 [1,5,9,11,0,8,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step358284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358285⟩, True.intro⟩, step358286⟩, True.intro⟩, True.intro⟩, step358287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181010 : Forces 13 101 12 [1,5,9,11,0,8,0,2,10,0,4,3] [] Required := by
  refine advance 7 9 ?_ step268867
  decide +kernel

theorem step358288 : Forces 13 101 14 [1,5,9,0,11,8,0,2,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step445142 : Forces 13 101 17 [1,5,9,13,11,8,0,2,10,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445143 : Forces 13 101 17 [1,5,9,13,11,8,16,2,10,0,4,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step445144 : Forces 13 101 17 [1,5,9,13,11,8,0,2,10,16,4,3] [] Required := by
  refine collision 2 5 8 12 33 ?_
  decide +kernel

theorem step434079 : Forces 13 101 16 [1,5,9,13,11,8,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step445142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445143⟩, True.intro⟩, True.intro⟩, step445144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408527 : Forces 13 101 15 [1,5,9,13,11,8,0,2,10,0,4,3] [] Required := by
  refine advance 0 3 ?_ step434079
  decide +kernel

theorem step358289 : Forces 13 101 14 [1,5,9,13,11,8,0,2,10,0,4,3] [] Required := by
  refine advance 1 3 ?_ step408527
  decide +kernel

theorem step358290 : Forces 13 101 14 [1,5,9,0,11,8,13,2,10,0,4,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step358291 : Forces 13 101 14 [1,5,9,0,11,8,0,2,10,13,4,3] [] Required := by
  refine priced 6 [(1,p 0x990730739468841842082102)] ?_
  decide +kernel

theorem step268868 : Forces 13 101 13 [1,5,9,0,11,8,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step358288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358289⟩, True.intro⟩, True.intro⟩, step358290⟩, True.intro⟩, True.intro⟩, step358291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181011 : Forces 13 101 12 [1,5,9,0,11,8,0,2,10,0,4,3] [] Required := by
  refine advance 7 9 ?_ step268868
  decide +kernel

theorem step181012 : Forces 13 101 12 [1,5,9,0,0,8,11,2,10,0,4,3] [] Required := by
  refine priced 10002 [(741,p 0x64c524629031472278a41842082102),(370,p 0x314a162108),(3704,p 0x162108)] ?_
  decide +kernel

theorem step181013 : Forces 13 101 12 [1,5,9,0,0,8,0,2,10,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step113331 : Forces 13 101 11 [1,5,9,0,0,8,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step181009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181010⟩, step181011⟩, True.intro⟩, step181012⟩, True.intro⟩, True.intro⟩, step181013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113332 : Forces 13 101 11 [1,5,9,0,0,8,0,2,0,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step60729 : Forces 13 101 10 [1,5,9,0,0,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113328⟩, step113329⟩, True.intro⟩, step113330⟩, True.intro⟩, step113331⟩, step113332⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
