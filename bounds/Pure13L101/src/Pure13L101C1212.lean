import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step77859 : Forces 13 101 10 [1,4,0,0,7,3,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step77860 : Forces 13 101 10 [1,4,9,0,7,3,0,0,0,0,6,2] [] Required := by
  refine priced 9999 [(769,p 0x32caa990730839478c41862083102),(3846,p 0x2a9a239ce),(770,p 0xaa64210)] ?_
  decide +kernel

theorem step215043 : Forces 13 101 12 [1,4,0,9,7,3,0,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step215044 : Forces 13 101 12 [1,4,11,9,7,3,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step215045 : Forces 13 101 12 [1,4,0,9,7,3,11,0,0,0,6,2] [] Required := by
  refine priced 10002 [(741,p 0xcb2a928389418420a34618830c2),(370,p 0xca642101c318818c2),(3704,p 0xaa64210)] ?_
  decide +kernel

theorem step307732 : Forces 13 101 13 [1,4,0,9,7,3,0,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step307733 : Forces 13 101 13 [1,4,12,9,7,3,0,11,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step380079 : Forces 13 101 14 [1,4,0,9,7,3,12,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step380080 : Forces 13 101 14 [1,4,13,9,7,3,12,11,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step380081 : Forces 13 101 14 [1,4,0,9,7,3,12,11,13,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x64c524629034618830c2),(2500,p 0x5294)] ?_
  decide +kernel

theorem step380082 : Forces 13 101 14 [1,4,0,9,7,3,12,11,0,13,6,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step307734 : Forces 13 101 13 [1,4,0,9,7,3,12,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step380079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380081⟩, step380082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380083 : Forces 13 101 14 [1,4,0,9,7,3,0,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step380084 : Forces 13 101 14 [1,4,13,9,7,3,0,11,12,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step380085 : Forces 13 101 14 [1,4,0,9,7,3,13,11,12,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step380086 : Forces 13 101 14 [1,4,0,9,7,3,0,11,12,13,6,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step307735 : Forces 13 101 13 [1,4,0,9,7,3,0,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step380083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380085⟩, True.intro⟩, True.intro⟩, step380086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380087 : Forces 13 101 14 [1,4,0,9,7,3,0,11,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step380088 : Forces 13 101 14 [1,4,13,9,7,3,0,11,0,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step380089 : Forces 13 101 14 [1,4,0,9,7,3,13,11,0,12,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step419972 : Forces 13 101 15 [1,4,0,9,7,3,0,11,13,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step419973 : Forces 13 101 15 [1,4,14,9,7,3,0,11,13,12,6,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step419974 : Forces 13 101 15 [1,4,0,9,7,3,14,11,13,12,6,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step380090 : Forces 13 101 14 [1,4,0,9,7,3,0,11,13,12,6,2] [] Required := by
  refine splitGap ?_ step419972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307736 : Forces 13 101 13 [1,4,0,9,7,3,0,11,0,12,6,2] [] Required := by
  refine splitGap ?_ step380087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380089⟩, True.intro⟩, step380090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215046 : Forces 13 101 12 [1,4,0,9,7,3,0,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step307732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307734⟩, True.intro⟩, step307735⟩, step307736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307737 : Forces 13 101 13 [1,4,0,9,7,3,0,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step307738 : Forces 13 101 13 [1,4,12,9,7,3,0,0,11,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step380091 : Forces 13 101 14 [1,4,0,9,7,3,12,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step380092 : Forces 13 101 14 [1,4,13,9,7,3,12,0,11,0,6,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step419975 : Forces 13 101 15 [1,4,0,9,7,3,12,13,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419976 : Forces 13 101 15 [1,4,14,9,7,3,12,13,11,0,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step419977 : Forces 13 101 15 [1,4,0,9,7,3,12,13,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step380093 : Forces 13 101 14 [1,4,0,9,7,3,12,13,11,0,6,2] [] Required := by
  refine splitGap ?_ step419975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380094 : Forces 13 101 14 [1,4,0,9,7,3,12,0,11,13,6,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step307739 : Forces 13 101 13 [1,4,0,9,7,3,12,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step380091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380093⟩, True.intro⟩, step380094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380095 : Forces 13 101 14 [1,4,0,9,7,3,0,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step380096 : Forces 13 101 14 [1,4,13,9,7,3,0,12,11,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step380097 : Forces 13 101 14 [1,4,0,9,7,3,13,12,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step380098 : Forces 13 101 14 [1,4,0,9,7,3,0,12,11,13,6,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step307740 : Forces 13 101 13 [1,4,0,9,7,3,0,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step380095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380097⟩, True.intro⟩, True.intro⟩, step380098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380099 : Forces 13 101 14 [1,4,0,9,7,3,0,0,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step380100 : Forces 13 101 14 [1,4,13,9,7,3,0,0,11,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step380101 : Forces 13 101 14 [1,4,0,9,7,3,13,0,11,12,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step419978 : Forces 13 101 15 [1,4,0,9,7,3,0,13,11,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step419979 : Forces 13 101 15 [1,4,14,9,7,3,0,13,11,12,6,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step419980 : Forces 13 101 15 [1,4,0,9,7,3,14,13,11,12,6,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step380102 : Forces 13 101 14 [1,4,0,9,7,3,0,13,11,12,6,2] [] Required := by
  refine splitGap ?_ step419978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307741 : Forces 13 101 13 [1,4,0,9,7,3,0,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step380099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380101⟩, step380102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215047 : Forces 13 101 12 [1,4,0,9,7,3,0,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step307737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307739⟩, step307740⟩, True.intro⟩, step307741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215048 : Forces 13 101 12 [1,4,0,9,7,3,0,0,0,11,6,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step138121 : Forces 13 101 11 [1,4,0,9,7,3,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step215043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215045⟩, step215046⟩, step215047⟩, step215048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77861 : Forces 13 101 10 [1,4,0,9,7,3,0,0,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step138121
  decide +kernel

theorem step77862 : Forces 13 101 10 [1,4,0,0,7,3,9,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x55321081218c6)] ?_
  decide +kernel

theorem step215049 : Forces 13 101 12 [1,4,0,0,7,3,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step307742 : Forces 13 101 13 [1,4,11,0,7,3,0,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step307743 : Forces 13 101 13 [1,4,11,12,7,3,0,9,0,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step307744 : Forces 13 101 13 [1,4,11,0,7,3,12,9,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step380103 : Forces 13 101 14 [1,4,11,0,7,3,0,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380104 : Forces 13 101 14 [1,4,11,13,7,3,0,9,12,0,6,2] [] Required := by
  refine priced 97 [(1,p 0x32629231482649cc20e510720738c39c4),(8,p 0xc98a48c520992730839439c8),(1,p 0x64c524990730839439c8),(1,p 0x32629244839839ca)] ?_
  decide +kernel

theorem step380105 : Forces 13 101 14 [1,4,11,0,7,3,13,9,12,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step380106 : Forces 13 101 14 [1,4,11,0,7,3,0,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step307745 : Forces 13 101 13 [1,4,11,0,7,3,0,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step380103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380104⟩, True.intro⟩, True.intro⟩, step380105⟩, True.intro⟩, True.intro⟩, step380106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380107 : Forces 13 101 14 [1,4,11,0,7,3,0,9,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step380108 : Forces 13 101 14 [1,4,11,13,7,3,0,9,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step380109 : Forces 13 101 14 [1,4,11,0,7,3,13,9,0,12,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step419981 : Forces 13 101 15 [1,4,11,0,7,3,0,9,13,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419982 : Forces 13 101 15 [1,4,11,14,7,3,0,9,13,12,6,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step419983 : Forces 13 101 15 [1,4,11,0,7,3,14,9,13,12,6,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step380110 : Forces 13 101 14 [1,4,11,0,7,3,0,9,13,12,6,2] [] Required := by
  refine splitGap ?_ step419981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419982⟩, True.intro⟩, True.intro⟩, step419983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307746 : Forces 13 101 13 [1,4,11,0,7,3,0,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step380107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380108⟩, True.intro⟩, True.intro⟩, step380109⟩, True.intro⟩, step380110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215050 : Forces 13 101 12 [1,4,11,0,7,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step307742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step307743⟩, True.intro⟩, True.intro⟩, step307744⟩, True.intro⟩, step307745⟩, step307746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307747 : Forces 13 101 13 [1,4,0,11,7,3,0,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step307748 : Forces 13 101 13 [1,4,12,11,7,3,0,9,0,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step307749 : Forces 13 101 13 [1,4,0,11,7,3,12,9,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step307750 : Forces 13 101 13 [1,4,0,11,7,3,0,9,12,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step307751 : Forces 13 101 13 [1,4,0,11,7,3,0,9,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step215051 : Forces 13 101 12 [1,4,0,11,7,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step307747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307749⟩, True.intro⟩, step307750⟩, step307751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307752 : Forces 13 101 13 [1,4,0,0,7,3,11,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step307753 : Forces 13 101 13 [1,4,12,0,7,3,11,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step380111 : Forces 13 101 14 [1,4,0,12,7,3,11,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step380112 : Forces 13 101 14 [1,4,13,12,7,3,11,9,0,0,6,2] [] Required := by
  refine collision 0 4 4 8 30 ?_
  decide +kernel

theorem step380113 : Forces 13 101 14 [1,4,0,12,7,3,11,9,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step380114 : Forces 13 101 14 [1,4,0,12,7,3,11,9,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step307754 : Forces 13 101 13 [1,4,0,12,7,3,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step380111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380113⟩, step380114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307755 : Forces 13 101 13 [1,4,0,0,7,3,11,9,12,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step307756 : Forces 13 101 13 [1,4,0,0,7,3,11,9,0,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step215052 : Forces 13 101 12 [1,4,0,0,7,3,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step307752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307753⟩, step307754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307755⟩, step307756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307757 : Forces 13 101 13 [1,4,0,0,7,3,0,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step380115 : Forces 13 101 14 [1,4,12,0,7,3,0,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380116 : Forces 13 101 14 [1,4,12,13,7,3,0,9,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step380117 : Forces 13 101 14 [1,4,12,0,7,3,13,9,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step419984 : Forces 13 101 15 [1,4,12,0,7,3,0,9,11,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419985 : Forces 13 101 15 [1,4,12,14,7,3,0,9,11,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step419986 : Forces 13 101 15 [1,4,12,0,7,3,14,9,11,13,6,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step380118 : Forces 13 101 14 [1,4,12,0,7,3,0,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step419984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419985⟩, True.intro⟩, True.intro⟩, step419986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307758 : Forces 13 101 13 [1,4,12,0,7,3,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step380115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380116⟩, True.intro⟩, True.intro⟩, step380117⟩, True.intro⟩, True.intro⟩, step380118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380119 : Forces 13 101 14 [1,4,0,12,7,3,0,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step380120 : Forces 13 101 14 [1,4,13,12,7,3,0,9,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step380121 : Forces 13 101 14 [1,4,0,12,7,3,13,9,11,0,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step380122 : Forces 13 101 14 [1,4,0,12,7,3,0,9,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step307759 : Forces 13 101 13 [1,4,0,12,7,3,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step380119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380121⟩, True.intro⟩, True.intro⟩, step380122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380123 : Forces 13 101 14 [1,4,0,0,7,3,12,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step419987 : Forces 13 101 15 [1,4,13,0,7,3,12,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419988 : Forces 13 101 15 [1,4,13,14,7,3,12,9,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step419989 : Forces 13 101 15 [1,4,13,0,7,3,12,9,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step380124 : Forces 13 101 14 [1,4,13,0,7,3,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step419987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380125 : Forces 13 101 14 [1,4,0,13,7,3,12,9,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step380126 : Forces 13 101 14 [1,4,0,0,7,3,12,9,11,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step307760 : Forces 13 101 13 [1,4,0,0,7,3,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step380123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380124⟩, step380125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307761 : Forces 13 101 13 [1,4,0,0,7,3,0,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step215053 : Forces 13 101 12 [1,4,0,0,7,3,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step307757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307758⟩, step307759⟩, True.intro⟩, True.intro⟩, step307760⟩, True.intro⟩, True.intro⟩, step307761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307762 : Forces 13 101 13 [1,4,0,0,7,3,0,9,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step307763 : Forces 13 101 13 [1,4,12,0,7,3,0,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step307764 : Forces 13 101 13 [1,4,0,12,7,3,0,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step307765 : Forces 13 101 13 [1,4,0,0,7,3,12,9,0,11,6,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step380127 : Forces 13 101 14 [1,4,0,0,7,3,0,9,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step380128 : Forces 13 101 14 [1,4,13,0,7,3,0,9,12,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step380129 : Forces 13 101 14 [1,4,0,13,7,3,0,9,12,11,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step380130 : Forces 13 101 14 [1,4,0,0,7,3,13,9,12,11,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step307766 : Forces 13 101 13 [1,4,0,0,7,3,0,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step380127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380128⟩, step380129⟩, True.intro⟩, True.intro⟩, step380130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215054 : Forces 13 101 12 [1,4,0,0,7,3,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step307762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307763⟩, step307764⟩, True.intro⟩, True.intro⟩, step307765⟩, True.intro⟩, step307766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138122 : Forces 13 101 11 [1,4,0,0,7,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step215049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215050⟩, step215051⟩, True.intro⟩, True.intro⟩, step215052⟩, True.intro⟩, step215053⟩, step215054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77863 : Forces 13 101 10 [1,4,0,0,7,3,0,9,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step138122
  decide +kernel

theorem step215055 : Forces 13 101 12 [1,4,0,0,7,3,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step307767 : Forces 13 101 13 [1,4,11,0,7,3,0,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step307768 : Forces 13 101 13 [1,4,11,12,7,3,0,0,9,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step307769 : Forces 13 101 13 [1,4,11,0,7,3,12,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step380131 : Forces 13 101 14 [1,4,11,0,7,3,0,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380132 : Forces 13 101 14 [1,4,11,13,7,3,0,12,9,0,6,2] [] Required := by
  refine priced 97 [(1,p 0x32629231482649cc20e510720738c39c4),(8,p 0xc98a48c520992730839439c8),(1,p 0x64c524990730839439c8),(1,p 0x32629244839839ca)] ?_
  decide +kernel

theorem step380133 : Forces 13 101 14 [1,4,11,0,7,3,13,12,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step380134 : Forces 13 101 14 [1,4,11,0,7,3,0,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step307770 : Forces 13 101 13 [1,4,11,0,7,3,0,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step380131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380132⟩, True.intro⟩, True.intro⟩, step380133⟩, True.intro⟩, True.intro⟩, step380134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380135 : Forces 13 101 14 [1,4,11,0,7,3,0,0,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step380136 : Forces 13 101 14 [1,4,11,13,7,3,0,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step380137 : Forces 13 101 14 [1,4,11,0,7,3,13,0,9,12,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step419990 : Forces 13 101 15 [1,4,11,0,7,3,0,13,9,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419991 : Forces 13 101 15 [1,4,11,14,7,3,0,13,9,12,6,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step419992 : Forces 13 101 15 [1,4,11,0,7,3,14,13,9,12,6,2] [] Required := by
  refine collision 6 8 8 11 27 ?_
  decide +kernel

theorem step380138 : Forces 13 101 14 [1,4,11,0,7,3,0,13,9,12,6,2] [] Required := by
  refine splitGap ?_ step419990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419991⟩, True.intro⟩, True.intro⟩, step419992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307771 : Forces 13 101 13 [1,4,11,0,7,3,0,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step380135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380136⟩, True.intro⟩, True.intro⟩, step380137⟩, step380138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215056 : Forces 13 101 12 [1,4,11,0,7,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step307767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step307768⟩, True.intro⟩, True.intro⟩, step307769⟩, step307770⟩, True.intro⟩, step307771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307772 : Forces 13 101 13 [1,4,0,11,7,3,0,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step307773 : Forces 13 101 13 [1,4,12,11,7,3,0,0,9,0,6,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step380139 : Forces 13 101 14 [1,4,0,11,7,3,12,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step380140 : Forces 13 101 14 [1,4,13,11,7,3,12,0,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step380141 : Forces 13 101 14 [1,4,0,11,7,3,12,13,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step380142 : Forces 13 101 14 [1,4,0,11,7,3,12,0,9,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step307774 : Forces 13 101 13 [1,4,0,11,7,3,12,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step380139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380141⟩, True.intro⟩, step380142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307775 : Forces 13 101 13 [1,4,0,11,7,3,0,12,9,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step307776 : Forces 13 101 13 [1,4,0,11,7,3,0,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step215057 : Forces 13 101 12 [1,4,0,11,7,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step307772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307774⟩, step307775⟩, True.intro⟩, step307776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307777 : Forces 13 101 13 [1,4,0,0,7,3,11,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step307778 : Forces 13 101 13 [1,4,12,0,7,3,11,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step380143 : Forces 13 101 14 [1,4,0,12,7,3,11,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step380144 : Forces 13 101 14 [1,4,13,12,7,3,11,0,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step380145 : Forces 13 101 14 [1,4,0,12,7,3,11,13,9,0,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step380146 : Forces 13 101 14 [1,4,0,12,7,3,11,0,9,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step307779 : Forces 13 101 13 [1,4,0,12,7,3,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step380143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380145⟩, True.intro⟩, step380146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307780 : Forces 13 101 13 [1,4,0,0,7,3,11,12,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step307781 : Forces 13 101 13 [1,4,0,0,7,3,11,0,9,12,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step215058 : Forces 13 101 12 [1,4,0,0,7,3,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step307777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307778⟩, step307779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307780⟩, True.intro⟩, step307781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307782 : Forces 13 101 13 [1,4,0,0,7,3,0,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step380147 : Forces 13 101 14 [1,4,12,0,7,3,0,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380148 : Forces 13 101 14 [1,4,12,13,7,3,0,11,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step380149 : Forces 13 101 14 [1,4,12,0,7,3,13,11,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step419993 : Forces 13 101 15 [1,4,12,0,7,3,0,11,9,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419994 : Forces 13 101 15 [1,4,12,14,7,3,0,11,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step419995 : Forces 13 101 15 [1,4,12,0,7,3,14,11,9,13,6,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step380150 : Forces 13 101 14 [1,4,12,0,7,3,0,11,9,13,6,2] [] Required := by
  refine splitGap ?_ step419993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419994⟩, True.intro⟩, True.intro⟩, step419995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307783 : Forces 13 101 13 [1,4,12,0,7,3,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step380147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380148⟩, True.intro⟩, True.intro⟩, step380149⟩, True.intro⟩, True.intro⟩, step380150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380151 : Forces 13 101 14 [1,4,0,12,7,3,0,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step380152 : Forces 13 101 14 [1,4,13,12,7,3,0,11,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step419996 : Forces 13 101 15 [1,4,0,12,7,3,13,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419997 : Forces 13 101 15 [1,4,14,12,7,3,13,11,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 33 ?_
  decide +kernel

theorem step419998 : Forces 13 101 15 [1,4,0,12,7,3,13,11,9,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step380153 : Forces 13 101 14 [1,4,0,12,7,3,13,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step419996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380154 : Forces 13 101 14 [1,4,0,12,7,3,0,11,9,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step307784 : Forces 13 101 13 [1,4,0,12,7,3,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step380151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380153⟩, True.intro⟩, True.intro⟩, step380154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380155 : Forces 13 101 14 [1,4,0,0,7,3,12,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step419999 : Forces 13 101 15 [1,4,13,0,7,3,12,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step420000 : Forces 13 101 15 [1,4,13,14,7,3,12,11,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step420001 : Forces 13 101 15 [1,4,13,0,7,3,12,11,9,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step380156 : Forces 13 101 14 [1,4,13,0,7,3,12,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step419999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380157 : Forces 13 101 14 [1,4,0,13,7,3,12,11,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step380158 : Forces 13 101 14 [1,4,0,0,7,3,12,11,9,13,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step307785 : Forces 13 101 13 [1,4,0,0,7,3,12,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step380155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380156⟩, step380157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307786 : Forces 13 101 13 [1,4,0,0,7,3,0,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step215059 : Forces 13 101 12 [1,4,0,0,7,3,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step307782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307783⟩, step307784⟩, True.intro⟩, True.intro⟩, step307785⟩, True.intro⟩, True.intro⟩, step307786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307787 : Forces 13 101 13 [1,4,0,0,7,3,0,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step307788 : Forces 13 101 13 [1,4,12,0,7,3,0,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step307789 : Forces 13 101 13 [1,4,0,12,7,3,0,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step380159 : Forces 13 101 14 [1,4,0,0,7,3,12,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step380160 : Forces 13 101 14 [1,4,13,0,7,3,12,0,9,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step380161 : Forces 13 101 14 [1,4,0,13,7,3,12,0,9,11,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step380162 : Forces 13 101 14 [1,4,0,0,7,3,12,13,9,11,6,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step307790 : Forces 13 101 13 [1,4,0,0,7,3,12,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step380159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380160⟩, step380161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380163 : Forces 13 101 14 [1,4,0,0,7,3,0,12,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step380164 : Forces 13 101 14 [1,4,13,0,7,3,0,12,9,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step380165 : Forces 13 101 14 [1,4,0,13,7,3,0,12,9,11,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step380166 : Forces 13 101 14 [1,4,0,0,7,3,13,12,9,11,6,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step307791 : Forces 13 101 13 [1,4,0,0,7,3,0,12,9,11,6,2] [] Required := by
  refine splitGap ?_ step380163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380164⟩, step380165⟩, True.intro⟩, True.intro⟩, step380166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215060 : Forces 13 101 12 [1,4,0,0,7,3,0,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step307787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307788⟩, step307789⟩, True.intro⟩, True.intro⟩, step307790⟩, step307791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138123 : Forces 13 101 11 [1,4,0,0,7,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step215055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215056⟩, step215057⟩, True.intro⟩, True.intro⟩, step215058⟩, step215059⟩, True.intro⟩, step215060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77864 : Forces 13 101 10 [1,4,0,0,7,3,0,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step138123
  decide +kernel

theorem step215061 : Forces 13 101 12 [1,4,0,0,7,3,0,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step215062 : Forces 13 101 12 [1,4,11,0,7,3,0,0,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step307792 : Forces 13 101 13 [1,4,0,11,7,3,0,0,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step307793 : Forces 13 101 13 [1,4,12,11,7,3,0,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307794 : Forces 13 101 13 [1,4,0,11,7,3,12,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step380167 : Forces 13 101 14 [1,4,0,11,7,3,0,12,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step380168 : Forces 13 101 14 [1,4,13,11,7,3,0,12,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step380169 : Forces 13 101 14 [1,4,0,11,7,3,13,12,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step420002 : Forces 13 101 15 [1,4,0,11,7,3,0,12,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step420003 : Forces 13 101 15 [1,4,14,11,7,3,0,12,13,9,6,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step420004 : Forces 13 101 15 [1,4,0,11,7,3,14,12,13,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step380170 : Forces 13 101 14 [1,4,0,11,7,3,0,12,13,9,6,2] [] Required := by
  refine splitGap ?_ step420002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307795 : Forces 13 101 13 [1,4,0,11,7,3,0,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step380167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380169⟩, True.intro⟩, step380170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307796 : Forces 13 101 13 [1,4,0,11,7,3,0,0,12,9,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step215063 : Forces 13 101 12 [1,4,0,11,7,3,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step307792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307794⟩, step307795⟩, step307796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215064 : Forces 13 101 12 [1,4,0,0,7,3,11,0,0,9,6,2] [] Required := by
  refine priced 9 [(2,p 0x553210710830d1c318818c2),(1,p 0xa90840d1c318818c2)] ?_
  decide +kernel

theorem step307797 : Forces 13 101 13 [1,4,0,0,7,3,0,11,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step307798 : Forces 13 101 13 [1,4,12,0,7,3,0,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step380171 : Forces 13 101 14 [1,4,0,12,7,3,0,11,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step380172 : Forces 13 101 14 [1,4,13,12,7,3,0,11,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step420005 : Forces 13 101 15 [1,4,0,12,7,3,13,11,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step420006 : Forces 13 101 15 [1,4,14,12,7,3,13,11,0,9,6,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step420007 : Forces 13 101 15 [1,4,0,12,7,3,13,11,14,9,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step380173 : Forces 13 101 14 [1,4,0,12,7,3,13,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step420005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380174 : Forces 13 101 14 [1,4,0,12,7,3,0,11,13,9,6,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step307799 : Forces 13 101 13 [1,4,0,12,7,3,0,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step380171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380173⟩, True.intro⟩, step380174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307800 : Forces 13 101 13 [1,4,0,0,7,3,12,11,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step380175 : Forces 13 101 14 [1,4,0,0,7,3,0,11,12,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step380176 : Forces 13 101 14 [1,4,13,0,7,3,0,11,12,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step380177 : Forces 13 101 14 [1,4,0,13,7,3,0,11,12,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step380178 : Forces 13 101 14 [1,4,0,0,7,3,13,11,12,9,6,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step307801 : Forces 13 101 13 [1,4,0,0,7,3,0,11,12,9,6,2] [] Required := by
  refine splitGap ?_ step380175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380176⟩, step380177⟩, True.intro⟩, True.intro⟩, step380178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215065 : Forces 13 101 12 [1,4,0,0,7,3,0,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step307797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307798⟩, step307799⟩, True.intro⟩, True.intro⟩, step307800⟩, True.intro⟩, step307801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307802 : Forces 13 101 13 [1,4,0,0,7,3,0,0,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step307803 : Forces 13 101 13 [1,4,12,0,7,3,0,0,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step380179 : Forces 13 101 14 [1,4,0,12,7,3,0,0,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step380180 : Forces 13 101 14 [1,4,13,12,7,3,0,0,11,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step420008 : Forces 13 101 15 [1,4,0,12,7,3,13,0,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step420009 : Forces 13 101 15 [1,4,14,12,7,3,13,0,11,9,6,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step450697 : Forces 13 101 19 [1,4,0,12,7,3,13,14,11,9,6,2] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450698 : Forces 13 101 19 [1,4,18,12,7,3,13,14,11,9,6,2] [] Required := by
  refine collision 0 5 7 12 42 ?_
  decide +kernel

theorem step449980 : Forces 13 101 18 [1,4,0,12,7,3,13,14,11,9,6,2] [] Required := by
  refine splitGap ?_ step450697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447071 : Forces 13 101 17 [1,4,0,12,7,3,13,14,11,9,6,2] [] Required := by
  refine advance 9 12 ?_ step449980
  decide +kernel

theorem step439247 : Forces 13 101 16 [1,4,0,12,7,3,13,14,11,9,6,2] [] Required := by
  refine advance 5 7 ?_ step447071
  decide +kernel

theorem step420010 : Forces 13 101 15 [1,4,0,12,7,3,13,14,11,9,6,2] [] Required := by
  refine advance 9 11 ?_ step439247
  decide +kernel

theorem step380181 : Forces 13 101 14 [1,4,0,12,7,3,13,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step420008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420011 : Forces 13 101 15 [1,4,0,12,7,3,0,13,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step420012 : Forces 13 101 15 [1,4,14,12,7,3,0,13,11,9,6,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step420013 : Forces 13 101 15 [1,4,0,12,7,3,14,13,11,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step380182 : Forces 13 101 14 [1,4,0,12,7,3,0,13,11,9,6,2] [] Required := by
  refine splitGap ?_ step420011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307804 : Forces 13 101 13 [1,4,0,12,7,3,0,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step380179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380181⟩, step380182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307805 : Forces 13 101 13 [1,4,0,0,7,3,12,0,11,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step380183 : Forces 13 101 14 [1,4,0,0,7,3,0,12,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step380184 : Forces 13 101 14 [1,4,13,0,7,3,0,12,11,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step380185 : Forces 13 101 14 [1,4,0,13,7,3,0,12,11,9,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step380186 : Forces 13 101 14 [1,4,0,0,7,3,13,12,11,9,6,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step307806 : Forces 13 101 13 [1,4,0,0,7,3,0,12,11,9,6,2] [] Required := by
  refine splitGap ?_ step380183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380184⟩, step380185⟩, True.intro⟩, True.intro⟩, step380186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215066 : Forces 13 101 12 [1,4,0,0,7,3,0,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step307802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307803⟩, step307804⟩, True.intro⟩, True.intro⟩, step307805⟩, step307806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138124 : Forces 13 101 11 [1,4,0,0,7,3,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step215061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215062⟩, step215063⟩, True.intro⟩, True.intro⟩, step215064⟩, step215065⟩, step215066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77865 : Forces 13 101 10 [1,4,0,0,7,3,0,0,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step138124
  decide +kernel

theorem step36867 : Forces 13 101 9 [1,4,0,0,7,3,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step77859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77860⟩, step77861⟩, True.intro⟩, True.intro⟩, step77862⟩, step77863⟩, step77864⟩, step77865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16471 : Forces 13 101 8 [1,4,0,0,7,3,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step36867
  decide +kernel

end Pure13L101
