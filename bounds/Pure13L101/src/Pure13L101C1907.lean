import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step94696 : Forces 13 101 10 [3,1,0,0,5,7,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step94697 : Forces 13 101 10 [3,1,9,0,5,7,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x32caa992730839478c41862083102),(416,p 0x32caa890730739468c41862082902),(4167,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step94698 : Forces 13 101 10 [3,1,0,9,5,7,0,0,0,0,6,2] [] Required := by
  refine priced 10005 [(435,p 0x32cb2990730839439c834618830c2),(435,p 0x32caa990730839439c834618828c2),(3043,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step158972 : Forces 13 101 11 [3,1,0,0,5,7,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step158973 : Forces 13 101 11 [3,1,10,0,5,7,9,0,0,0,6,2] [] Required := by
  refine priced 10004 [(455,p 0x19653250710830841478a41852082902),(1818,p 0x5d344841c2108),(1818,p 0x174c84202108),(1818,p 0x4c84202108),(1818,p 0x4a52)] ?_
  decide +kernel

theorem step242799 : Forces 13 101 12 [3,1,0,10,5,7,9,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step242800 : Forces 13 101 12 [3,1,11,10,5,7,9,0,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step398093 : Forces 13 101 14 [3,1,0,10,5,7,9,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step398094 : Forces 13 101 14 [3,1,13,10,5,7,9,11,0,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step398095 : Forces 13 101 14 [3,1,0,10,5,7,9,11,13,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step398096 : Forces 13 101 14 [3,1,0,10,5,7,9,11,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step338514 : Forces 13 101 13 [3,1,0,10,5,7,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step398093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398095⟩, step398096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242801 : Forces 13 101 12 [3,1,0,10,5,7,9,11,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step338514
  decide +kernel

theorem step398097 : Forces 13 101 14 [3,1,0,10,5,7,9,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398098 : Forces 13 101 14 [3,1,13,10,5,7,9,0,11,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step398099 : Forces 13 101 14 [3,1,0,10,5,7,9,13,11,0,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step398100 : Forces 13 101 14 [3,1,0,10,5,7,9,0,11,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step338515 : Forces 13 101 13 [3,1,0,10,5,7,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step398097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398099⟩, True.intro⟩, step398100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242802 : Forces 13 101 12 [3,1,0,10,5,7,9,0,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step338515
  decide +kernel

theorem step242803 : Forces 13 101 12 [3,1,0,10,5,7,9,0,0,11,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step158974 : Forces 13 101 11 [3,1,0,10,5,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step242799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242801⟩, step242802⟩, step242803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242804 : Forces 13 101 12 [3,1,0,0,5,7,9,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step242805 : Forces 13 101 12 [3,1,11,0,5,7,9,10,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step242806 : Forces 13 101 12 [3,1,0,11,5,7,9,10,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step242807 : Forces 13 101 12 [3,1,0,0,5,7,9,10,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step242808 : Forces 13 101 12 [3,1,0,0,5,7,9,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step158975 : Forces 13 101 11 [3,1,0,0,5,7,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step242804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242805⟩, step242806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242807⟩, step242808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242809 : Forces 13 101 12 [3,1,0,0,5,7,9,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step242810 : Forces 13 101 12 [3,1,11,0,5,7,9,0,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step242811 : Forces 13 101 12 [3,1,0,11,5,7,9,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step242812 : Forces 13 101 12 [3,1,0,0,5,7,9,11,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step242813 : Forces 13 101 12 [3,1,0,0,5,7,9,0,10,11,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step158976 : Forces 13 101 11 [3,1,0,0,5,7,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step242809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242810⟩, step242811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242812⟩, True.intro⟩, step242813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158977 : Forces 13 101 11 [3,1,0,0,5,7,9,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step94699 : Forces 13 101 10 [3,1,0,0,5,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step158972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158973⟩, step158974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158975⟩, step158976⟩, step158977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158978 : Forces 13 101 11 [3,1,0,0,5,7,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step158979 : Forces 13 101 11 [3,1,10,0,5,7,0,9,0,0,6,2] [] Required := by
  refine priced 10005 [(556,p 0x1964c4a0992730939478c41862083102),(555,p 0x2e4a523c73982108),(1667,p 0xb92948739c2108),(555,p 0xa92948739c2108),(1111,p 0x94a439ce)] ?_
  decide +kernel

theorem step242814 : Forces 13 101 12 [3,1,0,10,5,7,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step242815 : Forces 13 101 12 [3,1,11,10,5,7,0,9,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step242816 : Forces 13 101 12 [3,1,0,10,5,7,11,9,0,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x65931281493894984a4a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step242817 : Forces 13 101 12 [3,1,0,10,5,7,0,9,11,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step398101 : Forces 13 101 14 [3,1,0,10,5,7,0,9,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step398102 : Forces 13 101 14 [3,1,13,10,5,7,0,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398103 : Forces 13 101 14 [3,1,0,10,5,7,13,9,0,11,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step398104 : Forces 13 101 14 [3,1,0,10,5,7,0,9,13,11,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step338516 : Forces 13 101 13 [3,1,0,10,5,7,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step398101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398103⟩, True.intro⟩, step398104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242818 : Forces 13 101 12 [3,1,0,10,5,7,0,9,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step338516
  decide +kernel

theorem step158980 : Forces 13 101 11 [3,1,0,10,5,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step242814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242816⟩, True.intro⟩, step242817⟩, step242818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242819 : Forces 13 101 12 [3,1,0,0,5,7,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step242820 : Forces 13 101 12 [3,1,11,0,5,7,10,9,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step398105 : Forces 13 101 14 [3,1,0,11,5,7,10,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step398106 : Forces 13 101 14 [3,1,13,11,5,7,10,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step398107 : Forces 13 101 14 [3,1,0,11,5,7,10,9,13,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step398108 : Forces 13 101 14 [3,1,0,11,5,7,10,9,0,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step338517 : Forces 13 101 13 [3,1,0,11,5,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step398105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398107⟩, step398108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242821 : Forces 13 101 12 [3,1,0,11,5,7,10,9,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step338517
  decide +kernel

theorem step398109 : Forces 13 101 14 [3,1,0,0,5,7,10,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398110 : Forces 13 101 14 [3,1,13,0,5,7,10,9,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step429901 : Forces 13 101 15 [3,1,0,13,5,7,10,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429902 : Forces 13 101 15 [3,1,14,13,5,7,10,9,11,0,6,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step429903 : Forces 13 101 15 [3,1,0,13,5,7,10,9,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step398111 : Forces 13 101 14 [3,1,0,13,5,7,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step429901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398112 : Forces 13 101 14 [3,1,0,0,5,7,10,9,11,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step338518 : Forces 13 101 13 [3,1,0,0,5,7,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step398109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398110⟩, step398111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242822 : Forces 13 101 12 [3,1,0,0,5,7,10,9,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step338518
  decide +kernel

theorem step242823 : Forces 13 101 12 [3,1,0,0,5,7,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step158981 : Forces 13 101 11 [3,1,0,0,5,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step242819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242820⟩, step242821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242822⟩, step242823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242824 : Forces 13 101 12 [3,1,0,0,5,7,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step242825 : Forces 13 101 12 [3,1,11,0,5,7,0,9,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step398113 : Forces 13 101 14 [3,1,0,11,5,7,0,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step398114 : Forces 13 101 14 [3,1,13,11,5,7,0,9,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step398115 : Forces 13 101 14 [3,1,0,11,5,7,13,9,10,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step398116 : Forces 13 101 14 [3,1,0,11,5,7,0,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step338519 : Forces 13 101 13 [3,1,0,11,5,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step398113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398115⟩, True.intro⟩, True.intro⟩, step398116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242826 : Forces 13 101 12 [3,1,0,11,5,7,0,9,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step338519
  decide +kernel

theorem step398117 : Forces 13 101 14 [3,1,0,0,5,7,11,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443509 : Forces 13 101 16 [3,1,13,0,5,7,11,9,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443510 : Forces 13 101 16 [3,1,13,15,5,7,11,9,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step443511 : Forces 13 101 16 [3,1,13,0,5,7,11,9,10,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step429904 : Forces 13 101 15 [3,1,13,0,5,7,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step443509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398118 : Forces 13 101 14 [3,1,13,0,5,7,11,9,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step429904
  decide +kernel

theorem step398119 : Forces 13 101 14 [3,1,0,13,5,7,11,9,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step398120 : Forces 13 101 14 [3,1,0,0,5,7,11,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step338520 : Forces 13 101 13 [3,1,0,0,5,7,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step398117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398118⟩, step398119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242827 : Forces 13 101 12 [3,1,0,0,5,7,11,9,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step338520
  decide +kernel

theorem step242828 : Forces 13 101 12 [3,1,0,0,5,7,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step158982 : Forces 13 101 11 [3,1,0,0,5,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step242824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242825⟩, step242826⟩, True.intro⟩, True.intro⟩, step242827⟩, True.intro⟩, True.intro⟩, step242828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242829 : Forces 13 101 12 [3,1,0,0,5,7,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step242830 : Forces 13 101 12 [3,1,11,0,5,7,0,9,0,10,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step242831 : Forces 13 101 12 [3,1,0,11,5,7,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step242832 : Forces 13 101 12 [3,1,0,0,5,7,11,9,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step398121 : Forces 13 101 14 [3,1,0,0,5,7,0,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step398122 : Forces 13 101 14 [3,1,13,0,5,7,0,9,11,10,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x839c2908),(3334,p 0x739c2108)] ?_
  decide +kernel

theorem step398123 : Forces 13 101 14 [3,1,0,13,5,7,0,9,11,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step398124 : Forces 13 101 14 [3,1,0,0,5,7,13,9,11,10,6,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step338521 : Forces 13 101 13 [3,1,0,0,5,7,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step398121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398122⟩, step398123⟩, True.intro⟩, True.intro⟩, step398124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242833 : Forces 13 101 12 [3,1,0,0,5,7,0,9,11,10,6,2] [] Required := by
  refine advance 4 6 ?_ step338521
  decide +kernel

theorem step158983 : Forces 13 101 11 [3,1,0,0,5,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step242829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242830⟩, step242831⟩, True.intro⟩, True.intro⟩, step242832⟩, True.intro⟩, step242833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94700 : Forces 13 101 10 [3,1,0,0,5,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step158978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158979⟩, step158980⟩, True.intro⟩, True.intro⟩, step158981⟩, True.intro⟩, step158982⟩, step158983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158984 : Forces 13 101 11 [3,1,0,0,5,7,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step158985 : Forces 13 101 11 [3,1,10,0,5,7,0,0,9,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0x19314932992730839478c41862083102),(715,p 0x529444739c2108),(2142,p 0x294a2239ce),(715,p 0xa52839ce)] ?_
  decide +kernel

theorem step242834 : Forces 13 101 12 [3,1,0,10,5,7,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step242835 : Forces 13 101 12 [3,1,11,10,5,7,0,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step398125 : Forces 13 101 14 [3,1,0,10,5,7,11,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398126 : Forces 13 101 14 [3,1,13,10,5,7,11,0,9,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step398127 : Forces 13 101 14 [3,1,0,10,5,7,11,13,9,0,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step398128 : Forces 13 101 14 [3,1,0,10,5,7,11,0,9,13,6,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step338522 : Forces 13 101 13 [3,1,0,10,5,7,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step398125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398127⟩, True.intro⟩, step398128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242836 : Forces 13 101 12 [3,1,0,10,5,7,11,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step338522
  decide +kernel

theorem step398129 : Forces 13 101 14 [3,1,0,10,5,7,0,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step398130 : Forces 13 101 14 [3,1,13,10,5,7,0,11,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step398131 : Forces 13 101 14 [3,1,0,10,5,7,13,11,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step398132 : Forces 13 101 14 [3,1,0,10,5,7,0,11,9,13,6,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step338523 : Forces 13 101 13 [3,1,0,10,5,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step398129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398131⟩, True.intro⟩, True.intro⟩, step398132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242837 : Forces 13 101 12 [3,1,0,10,5,7,0,11,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step338523
  decide +kernel

theorem step398133 : Forces 13 101 14 [3,1,0,10,5,7,0,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step398134 : Forces 13 101 14 [3,1,13,10,5,7,0,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398135 : Forces 13 101 14 [3,1,0,10,5,7,13,0,9,11,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step398136 : Forces 13 101 14 [3,1,0,10,5,7,0,13,9,11,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step338524 : Forces 13 101 13 [3,1,0,10,5,7,0,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step398133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398135⟩, step398136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242838 : Forces 13 101 12 [3,1,0,10,5,7,0,0,9,11,6,2] [] Required := by
  refine advance 4 6 ?_ step338524
  decide +kernel

theorem step158986 : Forces 13 101 11 [3,1,0,10,5,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step242834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242836⟩, step242837⟩, True.intro⟩, step242838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242839 : Forces 13 101 12 [3,1,0,0,5,7,10,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step242840 : Forces 13 101 12 [3,1,11,0,5,7,10,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step398137 : Forces 13 101 14 [3,1,0,11,5,7,10,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398138 : Forces 13 101 14 [3,1,13,11,5,7,10,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step398139 : Forces 13 101 14 [3,1,0,11,5,7,10,13,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step398140 : Forces 13 101 14 [3,1,0,11,5,7,10,0,9,13,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step338525 : Forces 13 101 13 [3,1,0,11,5,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step398137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398139⟩, True.intro⟩, step398140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242841 : Forces 13 101 12 [3,1,0,11,5,7,10,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step338525
  decide +kernel

theorem step398141 : Forces 13 101 14 [3,1,0,0,5,7,10,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398142 : Forces 13 101 14 [3,1,13,0,5,7,10,11,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step429905 : Forces 13 101 15 [3,1,0,13,5,7,10,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429906 : Forces 13 101 15 [3,1,14,13,5,7,10,11,9,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step429907 : Forces 13 101 15 [3,1,0,13,5,7,10,11,9,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step398143 : Forces 13 101 14 [3,1,0,13,5,7,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step429905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398144 : Forces 13 101 14 [3,1,0,0,5,7,10,11,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step338526 : Forces 13 101 13 [3,1,0,0,5,7,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step398141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398142⟩, step398143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242842 : Forces 13 101 12 [3,1,0,0,5,7,10,11,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step338526
  decide +kernel

theorem step242843 : Forces 13 101 12 [3,1,0,0,5,7,10,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step158987 : Forces 13 101 11 [3,1,0,0,5,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step242839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242840⟩, step242841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242842⟩, True.intro⟩, step242843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242844 : Forces 13 101 12 [3,1,0,0,5,7,0,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step242845 : Forces 13 101 12 [3,1,11,0,5,7,0,10,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step398145 : Forces 13 101 14 [3,1,0,11,5,7,0,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step398146 : Forces 13 101 14 [3,1,13,11,5,7,0,10,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step398147 : Forces 13 101 14 [3,1,0,11,5,7,13,10,9,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step398148 : Forces 13 101 14 [3,1,0,11,5,7,0,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step338527 : Forces 13 101 13 [3,1,0,11,5,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step398145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398147⟩, True.intro⟩, True.intro⟩, step398148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242846 : Forces 13 101 12 [3,1,0,11,5,7,0,10,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step338527
  decide +kernel

theorem step398149 : Forces 13 101 14 [3,1,0,0,5,7,11,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443512 : Forces 13 101 16 [3,1,13,0,5,7,11,10,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443513 : Forces 13 101 16 [3,1,13,15,5,7,11,10,9,0,6,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step443514 : Forces 13 101 16 [3,1,13,0,5,7,11,10,9,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step429908 : Forces 13 101 15 [3,1,13,0,5,7,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step443512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398150 : Forces 13 101 14 [3,1,13,0,5,7,11,10,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step429908
  decide +kernel

theorem step398151 : Forces 13 101 14 [3,1,0,13,5,7,11,10,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step398152 : Forces 13 101 14 [3,1,0,0,5,7,11,10,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step338528 : Forces 13 101 13 [3,1,0,0,5,7,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step398149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398150⟩, step398151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242847 : Forces 13 101 12 [3,1,0,0,5,7,11,10,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step338528
  decide +kernel

theorem step242848 : Forces 13 101 12 [3,1,0,0,5,7,0,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step158988 : Forces 13 101 11 [3,1,0,0,5,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step242844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242845⟩, step242846⟩, True.intro⟩, True.intro⟩, step242847⟩, True.intro⟩, True.intro⟩, step242848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242849 : Forces 13 101 12 [3,1,0,0,5,7,0,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step242850 : Forces 13 101 12 [3,1,11,0,5,7,0,0,9,10,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step242851 : Forces 13 101 12 [3,1,0,11,5,7,0,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step242852 : Forces 13 101 12 [3,1,0,0,5,7,11,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step398153 : Forces 13 101 14 [3,1,0,0,5,7,0,11,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step398154 : Forces 13 101 14 [3,1,13,0,5,7,0,11,9,10,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x839c2908),(3334,p 0x739c2108)] ?_
  decide +kernel

theorem step398155 : Forces 13 101 14 [3,1,0,13,5,7,0,11,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step398156 : Forces 13 101 14 [3,1,0,0,5,7,13,11,9,10,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step338529 : Forces 13 101 13 [3,1,0,0,5,7,0,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step398153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398154⟩, step398155⟩, True.intro⟩, True.intro⟩, step398156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242853 : Forces 13 101 12 [3,1,0,0,5,7,0,11,9,10,6,2] [] Required := by
  refine advance 4 6 ?_ step338529
  decide +kernel

theorem step158989 : Forces 13 101 11 [3,1,0,0,5,7,0,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step242849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242850⟩, step242851⟩, True.intro⟩, True.intro⟩, step242852⟩, step242853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94701 : Forces 13 101 10 [3,1,0,0,5,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step158984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158985⟩, step158986⟩, True.intro⟩, True.intro⟩, step158987⟩, step158988⟩, True.intro⟩, step158989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158990 : Forces 13 101 11 [3,1,0,0,5,7,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step158991 : Forces 13 101 11 [3,1,10,0,5,7,0,0,0,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x5534473982908),(1,p 0x1344739c2908)] ?_
  decide +kernel

theorem step158992 : Forces 13 101 11 [3,1,0,10,5,7,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step158993 : Forces 13 101 11 [3,1,0,0,5,7,10,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step242854 : Forces 13 101 12 [3,1,0,0,5,7,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step242855 : Forces 13 101 12 [3,1,11,0,5,7,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step398157 : Forces 13 101 14 [3,1,0,11,5,7,0,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step398158 : Forces 13 101 14 [3,1,13,11,5,7,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398159 : Forces 13 101 14 [3,1,0,11,5,7,13,10,0,9,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step398160 : Forces 13 101 14 [3,1,0,11,5,7,0,10,13,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step338530 : Forces 13 101 13 [3,1,0,11,5,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step398157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398159⟩, True.intro⟩, step398160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242856 : Forces 13 101 12 [3,1,0,11,5,7,0,10,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step338530
  decide +kernel

theorem step398161 : Forces 13 101 14 [3,1,0,0,5,7,11,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step398162 : Forces 13 101 14 [3,1,13,0,5,7,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398163 : Forces 13 101 14 [3,1,0,13,5,7,11,10,0,9,6,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step398164 : Forces 13 101 14 [3,1,0,0,5,7,11,10,13,9,6,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step338531 : Forces 13 101 13 [3,1,0,0,5,7,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step398161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398162⟩, step398163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242857 : Forces 13 101 12 [3,1,0,0,5,7,11,10,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step338531
  decide +kernel

theorem step398165 : Forces 13 101 14 [3,1,0,0,5,7,0,10,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step398166 : Forces 13 101 14 [3,1,13,0,5,7,0,10,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429909 : Forces 13 101 15 [3,1,0,13,5,7,0,10,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step429910 : Forces 13 101 15 [3,1,14,13,5,7,0,10,11,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429911 : Forces 13 101 15 [3,1,0,13,5,7,14,10,11,9,6,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step398167 : Forces 13 101 14 [3,1,0,13,5,7,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step429909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398168 : Forces 13 101 14 [3,1,0,0,5,7,13,10,11,9,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step338532 : Forces 13 101 13 [3,1,0,0,5,7,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step398165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398166⟩, step398167⟩, True.intro⟩, True.intro⟩, step398168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242858 : Forces 13 101 12 [3,1,0,0,5,7,0,10,11,9,6,2] [] Required := by
  refine advance 4 6 ?_ step338532
  decide +kernel

theorem step158994 : Forces 13 101 11 [3,1,0,0,5,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step242854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242855⟩, step242856⟩, True.intro⟩, True.intro⟩, step242857⟩, True.intro⟩, step242858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242859 : Forces 13 101 12 [3,1,0,0,5,7,0,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step242860 : Forces 13 101 12 [3,1,11,0,5,7,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step398169 : Forces 13 101 14 [3,1,0,11,5,7,0,0,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step398170 : Forces 13 101 14 [3,1,13,11,5,7,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398171 : Forces 13 101 14 [3,1,0,11,5,7,13,0,10,9,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step398172 : Forces 13 101 14 [3,1,0,11,5,7,0,13,10,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step338533 : Forces 13 101 13 [3,1,0,11,5,7,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step398169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398171⟩, step398172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242861 : Forces 13 101 12 [3,1,0,11,5,7,0,0,10,9,6,2] [] Required := by
  refine advance 4 6 ?_ step338533
  decide +kernel

theorem step242862 : Forces 13 101 12 [3,1,0,0,5,7,11,0,10,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step398173 : Forces 13 101 14 [3,1,0,0,5,7,0,11,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step398174 : Forces 13 101 14 [3,1,13,0,5,7,0,11,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398175 : Forces 13 101 14 [3,1,0,13,5,7,0,11,10,9,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step398176 : Forces 13 101 14 [3,1,0,0,5,7,13,11,10,9,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step338534 : Forces 13 101 13 [3,1,0,0,5,7,0,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step398173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398174⟩, step398175⟩, True.intro⟩, True.intro⟩, step398176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242863 : Forces 13 101 12 [3,1,0,0,5,7,0,11,10,9,6,2] [] Required := by
  refine advance 4 6 ?_ step338534
  decide +kernel

theorem step158995 : Forces 13 101 11 [3,1,0,0,5,7,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step242859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242860⟩, step242861⟩, True.intro⟩, True.intro⟩, step242862⟩, step242863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94702 : Forces 13 101 10 [3,1,0,0,5,7,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step158990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158991⟩, step158992⟩, True.intro⟩, True.intro⟩, step158993⟩, step158994⟩, step158995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46173 : Forces 13 101 9 [3,1,0,0,5,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step94696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94697⟩, step94698⟩, True.intro⟩, True.intro⟩, step94699⟩, step94700⟩, step94701⟩, step94702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20286 : Forces 13 101 8 [3,1,0,0,5,7,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46173
  decide +kernel

end Pure13L101
