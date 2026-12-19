import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88312 : Forces 13 101 10 [1,7,0,0,6,4,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step230048 : Forces 13 101 12 [1,7,9,0,6,4,0,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step230049 : Forces 13 101 12 [1,7,9,11,6,4,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step323951 : Forces 13 101 13 [1,7,9,0,6,4,11,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step323952 : Forces 13 101 13 [1,7,9,12,6,4,11,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step390871 : Forces 13 101 14 [1,7,9,0,6,4,11,12,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step390872 : Forces 13 101 14 [1,7,9,13,6,4,11,12,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step426369 : Forces 13 101 15 [1,7,9,0,6,4,11,12,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426370 : Forces 13 101 15 [1,7,9,14,6,4,11,12,13,0,3,2] [] Required := by
  refine collision 1 5 6 9 36 ?_
  decide +kernel

theorem step426371 : Forces 13 101 15 [1,7,9,0,6,4,11,12,13,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step390873 : Forces 13 101 14 [1,7,9,0,6,4,11,12,13,0,3,2] [] Required := by
  refine splitGap ?_ step426369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390874 : Forces 13 101 14 [1,7,9,0,6,4,11,12,0,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step323953 : Forces 13 101 13 [1,7,9,0,6,4,11,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step390871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390873⟩, step390874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390875 : Forces 13 101 14 [1,7,9,0,6,4,11,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step390876 : Forces 13 101 14 [1,7,9,13,6,4,11,0,12,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426372 : Forces 13 101 15 [1,7,9,0,6,4,11,13,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426373 : Forces 13 101 15 [1,7,9,14,6,4,11,13,12,0,3,2] [] Required := by
  refine collision 1 5 6 9 36 ?_
  decide +kernel

theorem step426374 : Forces 13 101 15 [1,7,9,0,6,4,11,13,12,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step390877 : Forces 13 101 14 [1,7,9,0,6,4,11,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step426372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390878 : Forces 13 101 14 [1,7,9,0,6,4,11,0,12,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step323954 : Forces 13 101 13 [1,7,9,0,6,4,11,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step390875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390877⟩, True.intro⟩, step390878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323955 : Forces 13 101 13 [1,7,9,0,6,4,11,0,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230050 : Forces 13 101 12 [1,7,9,0,6,4,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step323951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323953⟩, step323954⟩, step323955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323956 : Forces 13 101 13 [1,7,9,0,6,4,0,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step323957 : Forces 13 101 13 [1,7,9,12,6,4,0,11,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step323958 : Forces 13 101 13 [1,7,9,0,6,4,12,11,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step390879 : Forces 13 101 14 [1,7,9,0,6,4,0,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390880 : Forces 13 101 14 [1,7,9,13,6,4,0,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step390881 : Forces 13 101 14 [1,7,9,0,6,4,13,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step390882 : Forces 13 101 14 [1,7,9,0,6,4,0,11,12,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step323959 : Forces 13 101 13 [1,7,9,0,6,4,0,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step390879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390880⟩, True.intro⟩, True.intro⟩, step390881⟩, True.intro⟩, True.intro⟩, step390882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323960 : Forces 13 101 13 [1,7,9,0,6,4,0,11,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230051 : Forces 13 101 12 [1,7,9,0,6,4,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step323956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323957⟩, True.intro⟩, True.intro⟩, step323958⟩, True.intro⟩, step323959⟩, step323960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323961 : Forces 13 101 13 [1,7,9,0,6,4,0,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step323962 : Forces 13 101 13 [1,7,9,12,6,4,0,0,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step323963 : Forces 13 101 13 [1,7,9,0,6,4,12,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step390883 : Forces 13 101 14 [1,7,9,0,6,4,0,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390884 : Forces 13 101 14 [1,7,9,13,6,4,0,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step390885 : Forces 13 101 14 [1,7,9,0,6,4,13,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step390886 : Forces 13 101 14 [1,7,9,0,6,4,0,12,11,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step323964 : Forces 13 101 13 [1,7,9,0,6,4,0,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step390883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390884⟩, True.intro⟩, True.intro⟩, step390885⟩, True.intro⟩, True.intro⟩, step390886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323965 : Forces 13 101 13 [1,7,9,0,6,4,0,0,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230052 : Forces 13 101 12 [1,7,9,0,6,4,0,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step323961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323962⟩, True.intro⟩, True.intro⟩, step323963⟩, step323964⟩, True.intro⟩, step323965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230053 : Forces 13 101 12 [1,7,9,0,6,4,0,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150712 : Forces 13 101 11 [1,7,9,0,6,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230049⟩, True.intro⟩, True.intro⟩, step230050⟩, step230051⟩, step230052⟩, step230053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88313 : Forces 13 101 10 [1,7,9,0,6,4,0,0,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150712
  decide +kernel

theorem step230054 : Forces 13 101 12 [1,7,0,9,6,4,0,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step230055 : Forces 13 101 12 [1,7,11,9,6,4,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step230056 : Forces 13 101 12 [1,7,0,9,6,4,11,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step323966 : Forces 13 101 13 [1,7,0,9,6,4,0,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step323967 : Forces 13 101 13 [1,7,12,9,6,4,0,11,0,0,3,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step390887 : Forces 13 101 14 [1,7,0,9,6,4,12,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step390888 : Forces 13 101 14 [1,7,13,9,6,4,12,11,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step426375 : Forces 13 101 15 [1,7,0,9,6,4,12,11,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426376 : Forces 13 101 15 [1,7,14,9,6,4,12,11,13,0,3,2] [] Required := by
  refine collision 1 5 6 9 36 ?_
  decide +kernel

theorem step426377 : Forces 13 101 15 [1,7,0,9,6,4,12,11,13,14,3,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step390889 : Forces 13 101 14 [1,7,0,9,6,4,12,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step426375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390890 : Forces 13 101 14 [1,7,0,9,6,4,12,11,0,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step323968 : Forces 13 101 13 [1,7,0,9,6,4,12,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step390887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390889⟩, step390890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390891 : Forces 13 101 14 [1,7,0,9,6,4,0,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step390892 : Forces 13 101 14 [1,7,13,9,6,4,0,11,12,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step390893 : Forces 13 101 14 [1,7,0,9,6,4,13,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step426378 : Forces 13 101 15 [1,7,0,9,6,4,0,11,12,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step426379 : Forces 13 101 15 [1,7,14,9,6,4,0,11,12,13,3,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step426380 : Forces 13 101 15 [1,7,0,9,6,4,14,11,12,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step390894 : Forces 13 101 14 [1,7,0,9,6,4,0,11,12,13,3,2] [] Required := by
  refine splitGap ?_ step426378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323969 : Forces 13 101 13 [1,7,0,9,6,4,0,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step390891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390893⟩, True.intro⟩, True.intro⟩, step390894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323970 : Forces 13 101 13 [1,7,0,9,6,4,0,11,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step230057 : Forces 13 101 12 [1,7,0,9,6,4,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step323966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323968⟩, True.intro⟩, step323969⟩, step323970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323971 : Forces 13 101 13 [1,7,0,9,6,4,0,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step323972 : Forces 13 101 13 [1,7,12,9,6,4,0,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step390895 : Forces 13 101 14 [1,7,0,9,6,4,12,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390896 : Forces 13 101 14 [1,7,13,9,6,4,12,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step426381 : Forces 13 101 15 [1,7,0,9,6,4,12,13,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426382 : Forces 13 101 15 [1,7,14,9,6,4,12,13,11,0,3,2] [] Required := by
  refine collision 1 5 6 9 36 ?_
  decide +kernel

theorem step426383 : Forces 13 101 15 [1,7,0,9,6,4,12,13,11,14,3,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step390897 : Forces 13 101 14 [1,7,0,9,6,4,12,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step426381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390898 : Forces 13 101 14 [1,7,0,9,6,4,12,0,11,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step323973 : Forces 13 101 13 [1,7,0,9,6,4,12,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step390895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390897⟩, True.intro⟩, step390898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390899 : Forces 13 101 14 [1,7,0,9,6,4,0,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step390900 : Forces 13 101 14 [1,7,13,9,6,4,0,12,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step390901 : Forces 13 101 14 [1,7,0,9,6,4,13,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step426384 : Forces 13 101 15 [1,7,0,9,6,4,0,12,11,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step426385 : Forces 13 101 15 [1,7,14,9,6,4,0,12,11,13,3,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step426386 : Forces 13 101 15 [1,7,0,9,6,4,14,12,11,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step390902 : Forces 13 101 14 [1,7,0,9,6,4,0,12,11,13,3,2] [] Required := by
  refine splitGap ?_ step426384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323974 : Forces 13 101 13 [1,7,0,9,6,4,0,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step390899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390901⟩, True.intro⟩, True.intro⟩, step390902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323975 : Forces 13 101 13 [1,7,0,9,6,4,0,0,11,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step230058 : Forces 13 101 12 [1,7,0,9,6,4,0,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step323971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323973⟩, step323974⟩, True.intro⟩, step323975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230059 : Forces 13 101 12 [1,7,0,9,6,4,0,0,0,11,3,2] [] Required := by
  refine priced 16 [(1,p 0xcae990730839439c834618830c2),(4,p 0x4d13c739818c6)] ?_
  decide +kernel

theorem step150713 : Forces 13 101 11 [1,7,0,9,6,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230056⟩, step230057⟩, step230058⟩, step230059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88314 : Forces 13 101 10 [1,7,0,9,6,4,0,0,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150713
  decide +kernel

theorem step230060 : Forces 13 101 12 [1,7,0,0,6,4,9,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step230061 : Forces 13 101 12 [1,7,11,0,6,4,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step323976 : Forces 13 101 13 [1,7,0,11,6,4,9,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step323977 : Forces 13 101 13 [1,7,12,11,6,4,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step323978 : Forces 13 101 13 [1,7,0,11,6,4,9,12,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step426387 : Forces 13 101 15 [1,7,0,11,6,4,9,0,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step426388 : Forces 13 101 15 [1,7,14,11,6,4,9,0,12,0,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step442299 : Forces 13 101 16 [1,7,0,11,6,4,9,14,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442300 : Forces 13 101 16 [1,7,15,11,6,4,9,14,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step442301 : Forces 13 101 16 [1,7,0,11,6,4,9,14,12,15,3,2] [] Required := by
  refine collision 3 7 8 11 30 ?_
  decide +kernel

theorem step426389 : Forces 13 101 15 [1,7,0,11,6,4,9,14,12,0,3,2] [] Required := by
  refine splitGap ?_ step442299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426390 : Forces 13 101 15 [1,7,0,11,6,4,9,0,12,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step390903 : Forces 13 101 14 [1,7,0,11,6,4,9,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step426387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426389⟩, True.intro⟩, step426390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323979 : Forces 13 101 13 [1,7,0,11,6,4,9,0,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390903
  decide +kernel

theorem step323980 : Forces 13 101 13 [1,7,0,11,6,4,9,0,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230062 : Forces 13 101 12 [1,7,0,11,6,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step323976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323978⟩, step323979⟩, step323980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323981 : Forces 13 101 13 [1,7,0,0,6,4,9,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step323982 : Forces 13 101 13 [1,7,12,0,6,4,9,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step323983 : Forces 13 101 13 [1,7,0,12,6,4,9,11,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step426391 : Forces 13 101 15 [1,7,0,0,6,4,9,11,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step442302 : Forces 13 101 16 [1,7,14,0,6,4,9,11,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442303 : Forces 13 101 16 [1,7,14,15,6,4,9,11,12,0,3,2] [] Required := by
  refine collision 1 4 5 9 36 ?_
  decide +kernel

theorem step442304 : Forces 13 101 16 [1,7,14,0,6,4,9,11,12,15,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step426392 : Forces 13 101 15 [1,7,14,0,6,4,9,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step442302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426393 : Forces 13 101 15 [1,7,0,14,6,4,9,11,12,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step426394 : Forces 13 101 15 [1,7,0,0,6,4,9,11,12,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step390904 : Forces 13 101 14 [1,7,0,0,6,4,9,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step426391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426392⟩, step426393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323984 : Forces 13 101 13 [1,7,0,0,6,4,9,11,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390904
  decide +kernel

theorem step323985 : Forces 13 101 13 [1,7,0,0,6,4,9,11,0,12,3,2] [] Required := by
  refine priced 8 [(1,p 0xa92940b1c318818c2),(1,p 0x14948b1c318818c2),(1,p 0x29291618c6),(1,p 0x25291618c6)] ?_
  decide +kernel

theorem step230063 : Forces 13 101 12 [1,7,0,0,6,4,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step323981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323982⟩, step323983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323984⟩, step323985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323986 : Forces 13 101 13 [1,7,0,0,6,4,9,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step323987 : Forces 13 101 13 [1,7,12,0,6,4,9,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step426395 : Forces 13 101 15 [1,7,0,12,6,4,9,0,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step426396 : Forces 13 101 15 [1,7,14,12,6,4,9,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step442305 : Forces 13 101 16 [1,7,0,12,6,4,9,14,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442306 : Forces 13 101 16 [1,7,15,12,6,4,9,14,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 34 ?_
  decide +kernel

theorem step442307 : Forces 13 101 16 [1,7,0,12,6,4,9,14,11,15,3,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step426397 : Forces 13 101 15 [1,7,0,12,6,4,9,14,11,0,3,2] [] Required := by
  refine splitGap ?_ step442305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426398 : Forces 13 101 15 [1,7,0,12,6,4,9,0,11,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step390905 : Forces 13 101 14 [1,7,0,12,6,4,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step426395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426397⟩, True.intro⟩, step426398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323988 : Forces 13 101 13 [1,7,0,12,6,4,9,0,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390905
  decide +kernel

theorem step426399 : Forces 13 101 15 [1,7,0,0,6,4,9,12,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step426400 : Forces 13 101 15 [1,7,14,0,6,4,9,12,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step442308 : Forces 13 101 16 [1,7,0,14,6,4,9,12,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442309 : Forces 13 101 16 [1,7,15,14,6,4,9,12,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 23 ?_
  decide +kernel

theorem step442310 : Forces 13 101 16 [1,7,0,14,6,4,9,12,11,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step426401 : Forces 13 101 15 [1,7,0,14,6,4,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step442308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426402 : Forces 13 101 15 [1,7,0,0,6,4,9,12,11,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step390906 : Forces 13 101 14 [1,7,0,0,6,4,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step426399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426400⟩, step426401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323989 : Forces 13 101 13 [1,7,0,0,6,4,9,12,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390906
  decide +kernel

theorem step323990 : Forces 13 101 13 [1,7,0,0,6,4,9,0,11,12,3,2] [] Required := by
  refine priced 5 [(1,p 0x13210710830d1c318818c2),(1,p 0x21081618c6)] ?_
  decide +kernel

theorem step230064 : Forces 13 101 12 [1,7,0,0,6,4,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step323986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323987⟩, step323988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323989⟩, True.intro⟩, step323990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230065 : Forces 13 101 12 [1,7,0,0,6,4,9,0,0,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x32890838b1c318818c2),(1,p 0x2a890838b1c318818c2),(2,p 0x4d121071618c6)] ?_
  decide +kernel

theorem step150714 : Forces 13 101 11 [1,7,0,0,6,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230061⟩, step230062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230063⟩, step230064⟩, step230065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88315 : Forces 13 101 10 [1,7,0,0,6,4,9,0,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150714
  decide +kernel

theorem step230066 : Forces 13 101 12 [1,7,0,0,6,4,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step323991 : Forces 13 101 13 [1,7,11,0,6,4,0,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step323992 : Forces 13 101 13 [1,7,11,12,6,4,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step390907 : Forces 13 101 14 [1,7,11,0,6,4,12,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step390908 : Forces 13 101 14 [1,7,11,13,6,4,12,9,0,0,3,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step390909 : Forces 13 101 14 [1,7,11,0,6,4,12,9,13,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step390910 : Forces 13 101 14 [1,7,11,0,6,4,12,9,0,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step323993 : Forces 13 101 13 [1,7,11,0,6,4,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step390907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390909⟩, step390910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390911 : Forces 13 101 14 [1,7,11,0,6,4,0,9,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390912 : Forces 13 101 14 [1,7,11,13,6,4,0,9,12,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step426403 : Forces 13 101 15 [1,7,11,0,6,4,13,9,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426404 : Forces 13 101 15 [1,7,11,14,6,4,13,9,12,0,3,2] [] Required := by
  refine collision 1 5 5 9 38 ?_
  decide +kernel

theorem step426405 : Forces 13 101 15 [1,7,11,0,6,4,13,9,12,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step390913 : Forces 13 101 14 [1,7,11,0,6,4,13,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step426403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390914 : Forces 13 101 14 [1,7,11,0,6,4,0,9,12,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step323994 : Forces 13 101 13 [1,7,11,0,6,4,0,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step390911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390912⟩, True.intro⟩, True.intro⟩, step390913⟩, True.intro⟩, True.intro⟩, step390914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390915 : Forces 13 101 14 [1,7,11,0,6,4,0,9,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step390916 : Forces 13 101 14 [1,7,11,13,6,4,0,9,0,12,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step390917 : Forces 13 101 14 [1,7,11,0,6,4,13,9,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step426406 : Forces 13 101 15 [1,7,11,0,6,4,0,9,13,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step426407 : Forces 13 101 15 [1,7,11,14,6,4,0,9,13,12,3,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step426408 : Forces 13 101 15 [1,7,11,0,6,4,14,9,13,12,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step390918 : Forces 13 101 14 [1,7,11,0,6,4,0,9,13,12,3,2] [] Required := by
  refine splitGap ?_ step426406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426407⟩, True.intro⟩, True.intro⟩, step426408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323995 : Forces 13 101 13 [1,7,11,0,6,4,0,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step390915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390916⟩, True.intro⟩, True.intro⟩, step390917⟩, True.intro⟩, step390918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230067 : Forces 13 101 12 [1,7,11,0,6,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step323991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323992⟩, True.intro⟩, True.intro⟩, step323993⟩, True.intro⟩, step323994⟩, step323995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323996 : Forces 13 101 13 [1,7,0,11,6,4,0,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step323997 : Forces 13 101 13 [1,7,12,11,6,4,0,9,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0992730839441c8)] ?_
  decide +kernel

theorem step323998 : Forces 13 101 13 [1,7,0,11,6,4,12,9,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step323999 : Forces 13 101 13 [1,7,0,11,6,4,0,9,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step324000 : Forces 13 101 13 [1,7,0,11,6,4,0,9,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230068 : Forces 13 101 12 [1,7,0,11,6,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step323996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323998⟩, True.intro⟩, step323999⟩, step324000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324001 : Forces 13 101 13 [1,7,0,0,6,4,11,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step324002 : Forces 13 101 13 [1,7,12,0,6,4,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step390919 : Forces 13 101 14 [1,7,0,12,6,4,11,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step390920 : Forces 13 101 14 [1,7,13,12,6,4,11,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step390921 : Forces 13 101 14 [1,7,0,12,6,4,11,9,13,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step390922 : Forces 13 101 14 [1,7,0,12,6,4,11,9,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step324003 : Forces 13 101 13 [1,7,0,12,6,4,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step390919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390921⟩, step390922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324004 : Forces 13 101 13 [1,7,0,0,6,4,11,9,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step324005 : Forces 13 101 13 [1,7,0,0,6,4,11,9,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230069 : Forces 13 101 12 [1,7,0,0,6,4,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step324001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324002⟩, step324003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324004⟩, step324005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324006 : Forces 13 101 13 [1,7,0,0,6,4,0,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step324007 : Forces 13 101 13 [1,7,12,0,6,4,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step390923 : Forces 13 101 14 [1,7,0,12,6,4,0,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step390924 : Forces 13 101 14 [1,7,13,12,6,4,0,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step390925 : Forces 13 101 14 [1,7,0,12,6,4,13,9,11,0,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step390926 : Forces 13 101 14 [1,7,0,12,6,4,0,9,11,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step324008 : Forces 13 101 13 [1,7,0,12,6,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step390923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390925⟩, True.intro⟩, True.intro⟩, step390926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390927 : Forces 13 101 14 [1,7,0,0,6,4,12,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step390928 : Forces 13 101 14 [1,7,13,0,6,4,12,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step426409 : Forces 13 101 15 [1,7,0,13,6,4,12,9,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426410 : Forces 13 101 15 [1,7,14,13,6,4,12,9,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step426411 : Forces 13 101 15 [1,7,0,13,6,4,12,9,11,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step390929 : Forces 13 101 14 [1,7,0,13,6,4,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step426409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390930 : Forces 13 101 14 [1,7,0,0,6,4,12,9,11,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step324009 : Forces 13 101 13 [1,7,0,0,6,4,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step390927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390928⟩, step390929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390931 : Forces 13 101 14 [1,7,0,0,6,4,0,9,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step390932 : Forces 13 101 14 [1,7,13,0,6,4,0,9,11,12,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step390933 : Forces 13 101 14 [1,7,0,13,6,4,0,9,11,12,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step390934 : Forces 13 101 14 [1,7,0,0,6,4,13,9,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step324010 : Forces 13 101 13 [1,7,0,0,6,4,0,9,11,12,3,2] [] Required := by
  refine splitGap ?_ step390931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390932⟩, step390933⟩, True.intro⟩, True.intro⟩, step390934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230070 : Forces 13 101 12 [1,7,0,0,6,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step324006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324007⟩, step324008⟩, True.intro⟩, True.intro⟩, step324009⟩, True.intro⟩, True.intro⟩, step324010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324011 : Forces 13 101 13 [1,7,0,0,6,4,0,9,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step390935 : Forces 13 101 14 [1,7,12,0,6,4,0,9,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step390936 : Forces 13 101 14 [1,7,12,13,6,4,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step390937 : Forces 13 101 14 [1,7,12,0,6,4,13,9,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step442311 : Forces 13 101 16 [1,7,12,0,6,4,0,9,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step442312 : Forces 13 101 16 [1,7,12,15,6,4,0,9,13,11,3,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step442313 : Forces 13 101 16 [1,7,12,0,6,4,15,9,13,11,3,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step426412 : Forces 13 101 15 [1,7,12,0,6,4,0,9,13,11,3,2] [] Required := by
  refine splitGap ?_ step442311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442312⟩, True.intro⟩, True.intro⟩, step442313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390938 : Forces 13 101 14 [1,7,12,0,6,4,0,9,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426412
  decide +kernel

theorem step324012 : Forces 13 101 13 [1,7,12,0,6,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step390935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390936⟩, True.intro⟩, True.intro⟩, step390937⟩, True.intro⟩, step390938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390939 : Forces 13 101 14 [1,7,0,12,6,4,0,9,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step442314 : Forces 13 101 16 [1,7,13,12,6,4,0,9,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442315 : Forces 13 101 16 [1,7,13,12,6,4,15,9,0,11,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step442316 : Forces 13 101 16 [1,7,13,12,6,4,0,9,15,11,3,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step426413 : Forces 13 101 15 [1,7,13,12,6,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step442314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442315⟩, True.intro⟩, step442316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390940 : Forces 13 101 14 [1,7,13,12,6,4,0,9,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426413
  decide +kernel

theorem step390941 : Forces 13 101 14 [1,7,0,12,6,4,13,9,0,11,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step390942 : Forces 13 101 14 [1,7,0,12,6,4,0,9,13,11,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step324013 : Forces 13 101 13 [1,7,0,12,6,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step390939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390941⟩, True.intro⟩, step390942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324014 : Forces 13 101 13 [1,7,0,0,6,4,12,9,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step390943 : Forces 13 101 14 [1,7,0,0,6,4,0,9,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step390944 : Forces 13 101 14 [1,7,13,0,6,4,0,9,12,11,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step390945 : Forces 13 101 14 [1,7,0,13,6,4,0,9,12,11,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step390946 : Forces 13 101 14 [1,7,0,0,6,4,13,9,12,11,3,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step324015 : Forces 13 101 13 [1,7,0,0,6,4,0,9,12,11,3,2] [] Required := by
  refine splitGap ?_ step390943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390944⟩, step390945⟩, True.intro⟩, True.intro⟩, step390946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230071 : Forces 13 101 12 [1,7,0,0,6,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step324011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324012⟩, step324013⟩, True.intro⟩, True.intro⟩, step324014⟩, True.intro⟩, step324015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150715 : Forces 13 101 11 [1,7,0,0,6,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step230066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230067⟩, step230068⟩, True.intro⟩, True.intro⟩, step230069⟩, True.intro⟩, step230070⟩, step230071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88316 : Forces 13 101 10 [1,7,0,0,6,4,0,9,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150715
  decide +kernel

theorem step230072 : Forces 13 101 12 [1,7,0,0,6,4,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step324016 : Forces 13 101 13 [1,7,11,0,6,4,0,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step324017 : Forces 13 101 13 [1,7,11,12,6,4,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step390947 : Forces 13 101 14 [1,7,11,0,6,4,12,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step390948 : Forces 13 101 14 [1,7,11,13,6,4,12,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step390949 : Forces 13 101 14 [1,7,11,0,6,4,12,13,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step390950 : Forces 13 101 14 [1,7,11,0,6,4,12,0,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324018 : Forces 13 101 13 [1,7,11,0,6,4,12,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step390947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390949⟩, True.intro⟩, step390950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390951 : Forces 13 101 14 [1,7,11,0,6,4,0,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390952 : Forces 13 101 14 [1,7,11,13,6,4,0,12,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step426414 : Forces 13 101 15 [1,7,11,0,6,4,13,12,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426415 : Forces 13 101 15 [1,7,11,14,6,4,13,12,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step426416 : Forces 13 101 15 [1,7,11,0,6,4,13,12,9,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step390953 : Forces 13 101 14 [1,7,11,0,6,4,13,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step426414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390954 : Forces 13 101 14 [1,7,11,0,6,4,0,12,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324019 : Forces 13 101 13 [1,7,11,0,6,4,0,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step390951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390952⟩, True.intro⟩, True.intro⟩, step390953⟩, True.intro⟩, True.intro⟩, step390954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390955 : Forces 13 101 14 [1,7,11,0,6,4,0,0,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step390956 : Forces 13 101 14 [1,7,11,13,6,4,0,0,9,12,3,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step390957 : Forces 13 101 14 [1,7,11,0,6,4,13,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step426417 : Forces 13 101 15 [1,7,11,0,6,4,0,13,9,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step426418 : Forces 13 101 15 [1,7,11,14,6,4,0,13,9,12,3,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step426419 : Forces 13 101 15 [1,7,11,0,6,4,14,13,9,12,3,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step390958 : Forces 13 101 14 [1,7,11,0,6,4,0,13,9,12,3,2] [] Required := by
  refine splitGap ?_ step426417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426418⟩, True.intro⟩, True.intro⟩, step426419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324020 : Forces 13 101 13 [1,7,11,0,6,4,0,0,9,12,3,2] [] Required := by
  refine splitGap ?_ step390955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390956⟩, True.intro⟩, True.intro⟩, step390957⟩, step390958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230073 : Forces 13 101 12 [1,7,11,0,6,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step324016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324017⟩, True.intro⟩, True.intro⟩, step324018⟩, step324019⟩, True.intro⟩, step324020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324021 : Forces 13 101 13 [1,7,0,11,6,4,0,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step324022 : Forces 13 101 13 [1,7,12,11,6,4,0,0,9,0,3,2] [] Required := by
  refine priced 10002 [(638,p 0x19314932992730839439c8),(426,p 0x1931492a990730839439c8),(213,p 0xc98a49344739839ca)] ?_
  decide +kernel

theorem step390959 : Forces 13 101 14 [1,7,0,11,6,4,12,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390960 : Forces 13 101 14 [1,7,13,11,6,4,12,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step390961 : Forces 13 101 14 [1,7,0,11,6,4,12,13,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step390962 : Forces 13 101 14 [1,7,0,11,6,4,12,0,9,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step324023 : Forces 13 101 13 [1,7,0,11,6,4,12,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step390959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390961⟩, True.intro⟩, step390962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324024 : Forces 13 101 13 [1,7,0,11,6,4,0,12,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step324025 : Forces 13 101 13 [1,7,0,11,6,4,0,0,9,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230074 : Forces 13 101 12 [1,7,0,11,6,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step324021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324023⟩, step324024⟩, True.intro⟩, step324025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324026 : Forces 13 101 13 [1,7,0,0,6,4,11,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step390963 : Forces 13 101 14 [1,7,12,0,6,4,11,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step390964 : Forces 13 101 14 [1,7,12,13,6,4,11,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step426420 : Forces 13 101 15 [1,7,12,0,6,4,11,13,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426421 : Forces 13 101 15 [1,7,12,14,6,4,11,13,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 33 ?_
  decide +kernel

theorem step426422 : Forces 13 101 15 [1,7,12,0,6,4,11,13,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step390965 : Forces 13 101 14 [1,7,12,0,6,4,11,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step426420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426423 : Forces 13 101 15 [1,7,12,0,6,4,11,0,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step426424 : Forces 13 101 15 [1,7,12,14,6,4,11,0,9,13,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step426425 : Forces 13 101 15 [1,7,12,0,6,4,11,14,9,13,3,2] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step390966 : Forces 13 101 14 [1,7,12,0,6,4,11,0,9,13,3,2] [] Required := by
  refine splitGap ?_ step426423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324027 : Forces 13 101 13 [1,7,12,0,6,4,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step390963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390965⟩, True.intro⟩, step390966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390967 : Forces 13 101 14 [1,7,0,12,6,4,11,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390968 : Forces 13 101 14 [1,7,13,12,6,4,11,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step390969 : Forces 13 101 14 [1,7,0,12,6,4,11,13,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step390970 : Forces 13 101 14 [1,7,0,12,6,4,11,0,9,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step324028 : Forces 13 101 13 [1,7,0,12,6,4,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step390967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390969⟩, True.intro⟩, step390970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324029 : Forces 13 101 13 [1,7,0,0,6,4,11,12,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step324030 : Forces 13 101 13 [1,7,0,0,6,4,11,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230075 : Forces 13 101 12 [1,7,0,0,6,4,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step324026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324027⟩, step324028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324029⟩, True.intro⟩, step324030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324031 : Forces 13 101 13 [1,7,0,0,6,4,0,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step324032 : Forces 13 101 13 [1,7,12,0,6,4,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step390971 : Forces 13 101 14 [1,7,0,12,6,4,0,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step390972 : Forces 13 101 14 [1,7,13,12,6,4,0,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step426426 : Forces 13 101 15 [1,7,0,12,6,4,13,11,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426427 : Forces 13 101 15 [1,7,14,12,6,4,13,11,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 33 ?_
  decide +kernel

theorem step426428 : Forces 13 101 15 [1,7,0,12,6,4,13,11,9,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step390973 : Forces 13 101 14 [1,7,0,12,6,4,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step426426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390974 : Forces 13 101 14 [1,7,0,12,6,4,0,11,9,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step324033 : Forces 13 101 13 [1,7,0,12,6,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step390971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390973⟩, True.intro⟩, True.intro⟩, step390974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390975 : Forces 13 101 14 [1,7,0,0,6,4,12,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step390976 : Forces 13 101 14 [1,7,13,0,6,4,12,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step390977 : Forces 13 101 14 [1,7,0,13,6,4,12,11,9,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step390978 : Forces 13 101 14 [1,7,0,0,6,4,12,11,9,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step324034 : Forces 13 101 13 [1,7,0,0,6,4,12,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step390975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390976⟩, step390977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390979 : Forces 13 101 14 [1,7,0,0,6,4,0,11,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step390980 : Forces 13 101 14 [1,7,13,0,6,4,0,11,9,12,3,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step426429 : Forces 13 101 15 [1,7,0,13,6,4,0,11,9,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step426430 : Forces 13 101 15 [1,7,14,13,6,4,0,11,9,12,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step426431 : Forces 13 101 15 [1,7,0,13,6,4,14,11,9,12,3,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step390981 : Forces 13 101 14 [1,7,0,13,6,4,0,11,9,12,3,2] [] Required := by
  refine splitGap ?_ step426429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390982 : Forces 13 101 14 [1,7,0,0,6,4,13,11,9,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step324035 : Forces 13 101 13 [1,7,0,0,6,4,0,11,9,12,3,2] [] Required := by
  refine splitGap ?_ step390979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390980⟩, step390981⟩, True.intro⟩, True.intro⟩, step390982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230076 : Forces 13 101 12 [1,7,0,0,6,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step324031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324032⟩, step324033⟩, True.intro⟩, True.intro⟩, step324034⟩, True.intro⟩, True.intro⟩, step324035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230077 : Forces 13 101 12 [1,7,0,0,6,4,0,0,9,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x4d11ce60e728d24318818c2)] ?_
  decide +kernel

theorem step150716 : Forces 13 101 11 [1,7,0,0,6,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step230072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230073⟩, step230074⟩, True.intro⟩, True.intro⟩, step230075⟩, step230076⟩, True.intro⟩, step230077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88317 : Forces 13 101 10 [1,7,0,0,6,4,0,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150716
  decide +kernel

theorem step88318 : Forces 13 101 10 [1,7,0,0,6,4,0,0,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x1344f1ce61618c6),(1,p 0x4d11ce71618c6),(1,p 0x1344739c18c6),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step42620 : Forces 13 101 9 [1,7,0,0,6,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88313⟩, step88314⟩, True.intro⟩, True.intro⟩, step88315⟩, step88316⟩, step88317⟩, step88318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19205 : Forces 13 101 8 [1,7,0,0,6,4,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42620
  decide +kernel

end Pure13L101
