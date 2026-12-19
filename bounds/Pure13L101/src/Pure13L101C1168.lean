import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7447 : Forces 13 101 7 [1,0,0,0,3,0,0,4,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629055324c51a6962882)] ?_
  decide +kernel

theorem step36185 : Forces 13 101 9 [1,0,0,0,3,0,0,4,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step136755 : Forces 13 101 11 [1,8,0,0,3,0,0,4,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step136756 : Forces 13 101 11 [1,8,10,0,3,0,0,4,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step136757 : Forces 13 101 11 [1,8,0,10,3,0,0,4,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step136758 : Forces 13 101 11 [1,8,0,0,3,10,0,4,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step306144 : Forces 13 101 13 [1,8,0,0,3,0,10,4,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step439008 : Forces 13 101 16 [1,8,12,0,3,0,10,4,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step446939 : Forces 13 101 17 [1,8,12,15,3,0,10,4,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step446940 : Forces 13 101 17 [1,8,12,15,3,16,10,4,0,6,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step446941 : Forces 13 101 17 [1,8,12,15,3,0,10,4,16,6,5,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step439009 : Forces 13 101 16 [1,8,12,15,3,0,10,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step446939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446940⟩, True.intro⟩, True.intro⟩, step446941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446942 : Forces 13 101 17 [1,8,12,0,3,15,10,4,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446943 : Forces 13 101 17 [1,8,12,16,3,15,10,4,0,6,5,2] [] Required := by
  refine collision 2 4 4 7 28 ?_
  decide +kernel

theorem step446944 : Forces 13 101 17 [1,8,12,0,3,15,10,4,16,6,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step439010 : Forces 13 101 16 [1,8,12,0,3,15,10,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step446942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439011 : Forces 13 101 16 [1,8,12,0,3,0,10,4,15,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step419391 : Forces 13 101 15 [1,8,12,0,3,0,10,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step439008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439009⟩, True.intro⟩, step439010⟩, True.intro⟩, True.intro⟩, step439011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378940 : Forces 13 101 14 [1,8,12,0,3,0,10,4,0,6,5,2] [] Required := by
  refine advance 6 8 ?_ step419391
  decide +kernel

theorem step306145 : Forces 13 101 13 [1,8,12,0,3,0,10,4,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step378940
  decide +kernel

theorem step306146 : Forces 13 101 13 [1,8,0,12,3,0,10,4,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step306147 : Forces 13 101 13 [1,8,0,0,3,12,10,4,0,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x19312812938d2c318818c2),(3077,p 0x25291618c6),(3077,p 0x18c6)] ?_
  decide +kernel

theorem step306148 : Forces 13 101 13 [1,8,0,0,3,0,10,4,12,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step213476 : Forces 13 101 12 [1,8,0,0,3,0,10,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step306144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306145⟩, step306146⟩, True.intro⟩, step306147⟩, True.intro⟩, True.intro⟩, step306148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136759 : Forces 13 101 11 [1,8,0,0,3,0,10,4,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step213476
  decide +kernel

theorem step136760 : Forces 13 101 11 [1,8,0,0,3,0,0,4,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step76625 : Forces 13 101 10 [1,8,0,0,3,0,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step136755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136756⟩, step136757⟩, True.intro⟩, step136758⟩, step136759⟩, True.intro⟩, step136760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36186 : Forces 13 101 9 [1,8,0,0,3,0,0,4,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step76625
  decide +kernel

theorem step76626 : Forces 13 101 10 [1,0,8,0,3,0,0,4,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step76627 : Forces 13 101 10 [1,9,8,0,3,0,0,4,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step76628 : Forces 13 101 10 [1,0,8,9,3,0,0,4,0,6,5,2] [] Required := by
  refine priced 10001 [(333,p 0xc98941344831441881cc3162882),(834,p 0xc989411447314318818c3162882),(166,p 0x264a5044f18c50e1882)] ?_
  decide +kernel

theorem step136761 : Forces 13 101 11 [1,0,8,0,3,9,0,4,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step136762 : Forces 13 101 11 [1,10,8,0,3,9,0,4,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step136763 : Forces 13 101 11 [1,0,8,10,3,9,0,4,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step136764 : Forces 13 101 11 [1,0,8,0,3,9,10,4,0,6,5,2] [] Required := by
  refine priced 10000 [(714,p 0x19292812938d14830e1882),(1607,p 0xa92940b14830e1882),(179,p 0x25290e1882)] ?_
  decide +kernel

theorem step136765 : Forces 13 101 11 [1,0,8,0,3,9,0,4,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step76629 : Forces 13 101 10 [1,0,8,0,3,9,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step136761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136762⟩, True.intro⟩, step136763⟩, True.intro⟩, True.intro⟩, step136764⟩, True.intro⟩, step136765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76630 : Forces 13 101 10 [1,0,8,0,3,0,9,4,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step76631 : Forces 13 101 10 [1,0,8,0,3,0,0,4,9,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step36187 : Forces 13 101 9 [1,0,8,0,3,0,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step76626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76627⟩, True.intro⟩, step76628⟩, True.intro⟩, step76629⟩, step76630⟩, True.intro⟩, step76631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36188 : Forces 13 101 9 [1,0,0,8,3,0,0,4,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step36189 : Forces 13 101 9 [1,0,0,0,3,8,0,4,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step36190 : Forces 13 101 9 [1,0,0,0,3,0,8,4,0,6,5,2] [] Required := by
  refine priced 9998 [(526,p 0x19312818939320c5226962882),(263,p 0x19312818939120c51e6962882),(790,p 0x18c61238a1082),(1053,p 0x631838a1082)] ?_
  decide +kernel

theorem step36191 : Forces 13 101 9 [1,0,0,0,3,0,0,4,8,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x4d320c51e5962882),(1,p 0x4d11cc51a4922082),(1,p 0x44f18c51638e1882)] ?_
  decide +kernel

theorem step16209 : Forces 13 101 8 [1,0,0,0,3,0,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step36185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36186⟩, step36187⟩, step36188⟩, True.intro⟩, step36189⟩, step36190⟩, True.intro⟩, step36191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7448 : Forces 13 101 7 [1,0,0,0,3,0,0,4,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step16209
  decide +kernel

theorem step2952 : Forces 13 101 6 [1,0,0,0,3,0,0,0,4,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994d320c51e5962882),(1,p 0x32c98a4934d11cc51a4922082),(1,p 0xc98a51344f18c51638e1882)] ?_
  decide +kernel

theorem step16210 : Forces 13 101 8 [1,5,0,0,3,0,0,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step36192 : Forces 13 101 9 [1,5,7,0,3,0,0,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step36193 : Forces 13 101 9 [1,5,7,8,3,0,0,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step36194 : Forces 13 101 9 [1,5,7,0,3,8,0,0,4,0,0,2] [] Required := by
  refine priced 10001 [(661,p 0x659314932a92730939478c41862083102),(86,p 0x65931492a990730739478c41862083102),(29,p 0x65931492a88e730739468c41852082902),(575,p 0x65529492239ce),(862,p 0x19294a2239ce),(574,p 0x64a52839ce)] ?_
  decide +kernel

theorem step76632 : Forces 13 101 10 [1,5,7,0,3,0,8,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step76633 : Forces 13 101 10 [1,5,7,9,3,0,8,0,4,0,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step76634 : Forces 13 101 10 [1,5,7,0,3,9,8,0,4,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step76635 : Forces 13 101 10 [1,5,7,0,3,0,8,9,4,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step76636 : Forces 13 101 10 [1,5,7,0,3,0,8,0,4,9,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step136766 : Forces 13 101 11 [1,5,7,0,3,0,8,0,4,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step136767 : Forces 13 101 11 [1,5,7,10,3,0,8,0,4,0,9,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step136768 : Forces 13 101 11 [1,5,7,0,3,10,8,0,4,0,9,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step136769 : Forces 13 101 11 [1,5,7,0,3,0,8,10,4,0,9,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step136770 : Forces 13 101 11 [1,5,7,0,3,0,8,0,4,10,9,2] [] Required := by
  refine priced 10000 [(222,p 0x2a4a0e3c731468a41852082902),(1778,p 0xa92838f1cc5162906),(889,p 0x3463142108)] ?_
  decide +kernel

theorem step76637 : Forces 13 101 10 [1,5,7,0,3,0,8,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step136766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136767⟩, True.intro⟩, step136768⟩, True.intro⟩, step136769⟩, True.intro⟩, step136770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36195 : Forces 13 101 9 [1,5,7,0,3,0,8,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step76632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76633⟩, True.intro⟩, step76634⟩, True.intro⟩, step76635⟩, True.intro⟩, step76636⟩, step76637⟩, True.intro⟩
  decide +kernel

theorem step36196 : Forces 13 101 9 [1,5,7,0,3,0,0,8,4,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step36197 : Forces 13 101 9 [1,5,7,0,3,0,0,0,4,8,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step76638 : Forces 13 101 10 [1,5,7,0,3,0,0,0,4,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step76639 : Forces 13 101 10 [1,5,7,9,3,0,0,0,4,0,8,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step76640 : Forces 13 101 10 [1,5,7,0,3,9,0,0,4,0,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step213477 : Forces 13 101 12 [1,5,7,0,3,0,9,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213478 : Forces 13 101 12 [1,5,7,11,3,0,9,0,4,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step439012 : Forces 13 101 16 [1,5,7,0,3,11,9,0,4,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step439013 : Forces 13 101 16 [1,5,7,15,3,11,9,0,4,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x64c524c9283894184a0a)] ?_
  decide +kernel

theorem step446945 : Forces 13 101 17 [1,5,7,0,3,11,9,15,4,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446946 : Forces 13 101 17 [1,5,7,16,3,11,9,15,4,0,8,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step446947 : Forces 13 101 17 [1,5,7,0,3,11,9,15,4,16,8,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step439014 : Forces 13 101 16 [1,5,7,0,3,11,9,15,4,0,8,2] [] Required := by
  refine splitGap ?_ step446945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439015 : Forces 13 101 16 [1,5,7,0,3,11,9,0,4,15,8,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step419392 : Forces 13 101 15 [1,5,7,0,3,11,9,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step439012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439014⟩, True.intro⟩, step439015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378941 : Forces 13 101 14 [1,5,7,0,3,11,9,0,4,0,8,2] [] Required := by
  refine advance 4 6 ?_ step419392
  decide +kernel

theorem step306149 : Forces 13 101 13 [1,5,7,0,3,11,9,0,4,0,8,2] [] Required := by
  refine advance 0 3 ?_ step378941
  decide +kernel

theorem step213479 : Forces 13 101 12 [1,5,7,0,3,11,9,0,4,0,8,2] [] Required := by
  refine advance 1 3 ?_ step306149
  decide +kernel

theorem step419393 : Forces 13 101 15 [1,5,7,0,3,0,9,11,4,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step419394 : Forces 13 101 15 [1,5,7,14,3,0,9,11,4,0,8,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step446948 : Forces 13 101 17 [1,5,7,0,3,14,9,11,4,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446949 : Forces 13 101 17 [1,5,7,16,3,14,9,11,4,0,8,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step446950 : Forces 13 101 17 [1,5,7,0,3,14,9,11,4,16,8,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step439016 : Forces 13 101 16 [1,5,7,0,3,14,9,11,4,0,8,2] [] Required := by
  refine splitGap ?_ step446948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419395 : Forces 13 101 15 [1,5,7,0,3,14,9,11,4,0,8,2] [] Required := by
  refine advance 7 9 ?_ step439016
  decide +kernel

theorem step419396 : Forces 13 101 15 [1,5,7,0,3,0,9,11,4,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step378942 : Forces 13 101 14 [1,5,7,0,3,0,9,11,4,0,8,2] [] Required := by
  refine splitGap ?_ step419393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419394⟩, True.intro⟩, step419395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306150 : Forces 13 101 13 [1,5,7,0,3,0,9,11,4,0,8,2] [] Required := by
  refine advance 0 3 ?_ step378942
  decide +kernel

theorem step213480 : Forces 13 101 12 [1,5,7,0,3,0,9,11,4,0,8,2] [] Required := by
  refine advance 1 3 ?_ step306150
  decide +kernel

theorem step213481 : Forces 13 101 12 [1,5,7,0,3,0,9,0,4,11,8,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e3c731458a41842082102),(1,p 0x990838f1cc5162106),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step136771 : Forces 13 101 11 [1,5,7,0,3,0,9,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step213477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213478⟩, True.intro⟩, step213479⟩, True.intro⟩, step213480⟩, True.intro⟩, step213481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76641 : Forces 13 101 10 [1,5,7,0,3,0,9,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136771
  decide +kernel

theorem step76642 : Forces 13 101 10 [1,5,7,0,3,0,0,9,4,0,8,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step76643 : Forces 13 101 10 [1,5,7,0,3,0,0,0,4,9,8,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step36198 : Forces 13 101 9 [1,5,7,0,3,0,0,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step76638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76639⟩, True.intro⟩, step76640⟩, step76641⟩, step76642⟩, True.intro⟩, step76643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16211 : Forces 13 101 8 [1,5,7,0,3,0,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step36192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36193⟩, True.intro⟩, step36194⟩, step36195⟩, step36196⟩, True.intro⟩, step36197⟩, step36198⟩, True.intro⟩
  decide +kernel

theorem step16212 : Forces 13 101 8 [1,5,0,7,3,0,0,0,4,0,0,2] [] Required := by
  refine priced 10002 [(588,p 0xcb262926554c9314398834518828c2),(196,p 0xcb2629265344731439882c518828c2),(66,p 0xcb2629255344731439882c518828c2),(196,p 0xcb262925533c731439882c518828c2),(523,p 0x19294a1e318c)] ?_
  decide +kernel

theorem step36199 : Forces 13 101 9 [1,5,0,0,3,7,0,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step36200 : Forces 13 101 9 [1,5,8,0,3,7,0,0,4,0,0,2] [] Required := by
  refine priced 10001 [(661,p 0x659314932a92730939478c41862083102),(86,p 0x65931492a990730739478c41862083102),(29,p 0x65931492a88e730739468c41852082902),(575,p 0x65529492239ce),(862,p 0x19294a2239ce),(574,p 0x64a52839ce)] ?_
  decide +kernel

theorem step36201 : Forces 13 101 9 [1,5,0,8,3,7,0,0,4,0,0,2] [] Required := by
  refine priced 10001 [(526,p 0x659314932a92730939441c834618830c2),(527,p 0x65931492a990730739439c82c418820c2),(1052,p 0x325294)] ?_
  decide +kernel

theorem step76644 : Forces 13 101 10 [1,5,0,0,3,7,8,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step76645 : Forces 13 101 10 [1,5,9,0,3,7,8,0,4,0,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step76646 : Forces 13 101 10 [1,5,0,9,3,7,8,0,4,0,0,2] [] Required := by
  refine priced 9999 [(226,p 0x32c98a499310718830c4144a083c718838c2),(317,p 0x32c98a499290714830a41442083c718838c2),(271,p 0x1964a52442101c318818c2),(1041,p 0x64a52818c6)] ?_
  decide +kernel

theorem step76647 : Forces 13 101 10 [1,5,0,0,3,7,8,9,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step76648 : Forces 13 101 10 [1,5,0,0,3,7,8,0,4,9,0,2] [] Required := by
  refine priced 10002 [(500,p 0x3262d4316932520e290612828f3c618830c2),(667,p 0xc98b50c5a4990838d1c318818c2),(500,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step306151 : Forces 13 101 13 [1,5,0,0,3,7,8,0,4,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step306152 : Forces 13 101 13 [1,5,12,0,3,7,8,0,4,0,9,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step306153 : Forces 13 101 13 [1,5,0,12,3,7,8,0,4,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step306154 : Forces 13 101 13 [1,5,0,0,3,7,8,12,4,0,9,2] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520628e294614a2913c618830c2),(555,p 0xc94a48d1c318818c2)] ?_
  decide +kernel

theorem step378943 : Forces 13 101 14 [1,5,0,0,3,7,8,0,4,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step378944 : Forces 13 101 14 [1,5,13,0,3,7,8,0,4,12,9,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step378945 : Forces 13 101 14 [1,5,0,13,3,7,8,0,4,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step378946 : Forces 13 101 14 [1,5,0,0,3,7,8,13,4,12,9,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step306155 : Forces 13 101 13 [1,5,0,0,3,7,8,0,4,12,9,2] [] Required := by
  refine splitGap ?_ step378943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378944⟩, step378945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213482 : Forces 13 101 12 [1,5,0,0,3,7,8,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step306151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306152⟩, step306153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306154⟩, True.intro⟩, step306155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136772 : Forces 13 101 11 [1,5,0,0,3,7,8,0,4,0,9,2] [] Required := by
  refine advance 10 12 ?_ step213482
  decide +kernel

theorem step76649 : Forces 13 101 10 [1,5,0,0,3,7,8,0,4,0,9,2] [] Required := by
  refine advance 4 6 ?_ step136772
  decide +kernel

theorem step36202 : Forces 13 101 9 [1,5,0,0,3,7,8,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step76644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76645⟩, step76646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76647⟩, True.intro⟩, step76648⟩, step76649⟩, True.intro⟩
  decide +kernel

theorem step36203 : Forces 13 101 9 [1,5,0,0,3,7,0,8,4,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314918a41524e612728f34518828c2),(1,p 0x64a52818c6),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step36204 : Forces 13 101 9 [1,5,0,0,3,7,0,0,4,8,0,2] [] Required := by
  refine priced 10002 [(588,p 0x64c5a862d265528e612728f34618830c2),(294,p 0x64c5a862d25511ce60e728d24318818c2),(589,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step36205 : Forces 13 101 9 [1,5,0,0,3,7,0,0,4,0,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16213 : Forces 13 101 8 [1,5,0,0,3,7,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step36199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36200⟩, step36201⟩, True.intro⟩, True.intro⟩, step36202⟩, step36203⟩, True.intro⟩, step36204⟩, step36205⟩, True.intro⟩
  decide +kernel

theorem step36206 : Forces 13 101 9 [1,5,0,0,3,0,7,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76650 : Forces 13 101 10 [1,5,8,0,3,0,7,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step76651 : Forces 13 101 10 [1,5,8,9,3,0,7,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step136773 : Forces 13 101 11 [1,5,8,0,3,9,7,0,4,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step136774 : Forces 13 101 11 [1,5,8,10,3,9,7,0,4,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136775 : Forces 13 101 11 [1,5,8,0,3,9,7,10,4,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step136776 : Forces 13 101 11 [1,5,8,0,3,9,7,0,4,10,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step136777 : Forces 13 101 11 [1,5,8,0,3,9,7,0,4,0,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step76652 : Forces 13 101 10 [1,5,8,0,3,9,7,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step136773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136775⟩, True.intro⟩, step136776⟩, step136777⟩, True.intro⟩
  decide +kernel

theorem step76653 : Forces 13 101 10 [1,5,8,0,3,0,7,9,4,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step76654 : Forces 13 101 10 [1,5,8,0,3,0,7,0,4,9,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step136778 : Forces 13 101 11 [1,5,8,0,3,0,7,0,4,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step136779 : Forces 13 101 11 [1,5,8,10,3,0,7,0,4,0,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136780 : Forces 13 101 11 [1,5,8,0,3,10,7,0,4,0,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step136781 : Forces 13 101 11 [1,5,8,0,3,0,7,10,4,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step136782 : Forces 13 101 11 [1,5,8,0,3,0,7,0,4,10,9,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step76655 : Forces 13 101 10 [1,5,8,0,3,0,7,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step136778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136779⟩, True.intro⟩, step136780⟩, True.intro⟩, step136781⟩, True.intro⟩, step136782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36207 : Forces 13 101 9 [1,5,8,0,3,0,7,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step76650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76651⟩, True.intro⟩, step76652⟩, True.intro⟩, step76653⟩, True.intro⟩, step76654⟩, step76655⟩, True.intro⟩
  decide +kernel

theorem step36208 : Forces 13 101 9 [1,5,0,8,3,0,7,0,4,0,0,2] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x64a528318c)] ?_
  decide +kernel

theorem step76656 : Forces 13 101 10 [1,5,0,0,3,8,7,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step76657 : Forces 13 101 10 [1,5,9,0,3,8,7,0,4,0,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step76658 : Forces 13 101 10 [1,5,0,9,3,8,7,0,4,0,0,2] [] Required := by
  refine priced 9998 [(119,p 0x32c98a499310714830a4144a083c718838c2),(357,p 0x32c98a499290712830941442083c618830c2),(357,p 0x1964c524a948389418420a34518828c2),(1905,p 0x325294)] ?_
  decide +kernel

theorem step76659 : Forces 13 101 10 [1,5,0,0,3,8,7,9,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step76660 : Forces 13 101 10 [1,5,0,0,3,8,7,0,4,9,0,2] [] Required := by
  refine priced 10004 [(556,p 0x3262d4316932520e290612828f3c618830c2),(370,p 0xc98b50c5a4990838d1c318818c2),(555,p 0xc98b50c5a4990838b1c318818c2)] ?_
  decide +kernel

theorem step76661 : Forces 13 101 10 [1,5,0,0,3,8,7,0,4,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step36209 : Forces 13 101 9 [1,5,0,0,3,8,7,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step76656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76657⟩, step76658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76659⟩, True.intro⟩, step76660⟩, step76661⟩, True.intro⟩
  decide +kernel

theorem step36210 : Forces 13 101 9 [1,5,0,0,3,0,7,8,4,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0x659314918a40b51c992628f34518828c2),(476,p 0x659314918a40a51c992628f2c518828c2),(953,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step76662 : Forces 13 101 10 [1,5,0,0,3,0,7,0,4,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step136783 : Forces 13 101 11 [1,5,9,0,3,0,7,0,4,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136784 : Forces 13 101 11 [1,5,9,10,3,0,7,0,4,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step213483 : Forces 13 101 12 [1,5,9,0,3,10,7,0,4,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step213484 : Forces 13 101 12 [1,5,9,11,3,10,7,0,4,8,0,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step213485 : Forces 13 101 12 [1,5,9,0,3,10,7,11,4,8,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step213486 : Forces 13 101 12 [1,5,9,0,3,10,7,0,4,8,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step136785 : Forces 13 101 11 [1,5,9,0,3,10,7,0,4,8,0,2] [] Required := by
  refine splitGap ?_ step213483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213485⟩, True.intro⟩, True.intro⟩, step213486⟩, True.intro⟩
  decide +kernel

theorem step136786 : Forces 13 101 11 [1,5,9,0,3,0,7,10,4,8,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step136787 : Forces 13 101 11 [1,5,9,0,3,0,7,0,4,8,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step76663 : Forces 13 101 10 [1,5,9,0,3,0,7,0,4,8,0,2] [] Required := by
  refine splitGap ?_ step136783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136784⟩, True.intro⟩, step136785⟩, True.intro⟩, step136786⟩, True.intro⟩, True.intro⟩, step136787⟩, True.intro⟩
  decide +kernel

theorem step76664 : Forces 13 101 10 [1,5,0,9,3,0,7,0,4,8,0,2] [] Required := by
  refine collision 3 5 8 10 12 ?_
  decide +kernel

theorem step76665 : Forces 13 101 10 [1,5,0,0,3,9,7,0,4,8,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step76666 : Forces 13 101 10 [1,5,0,0,3,0,7,9,4,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step76667 : Forces 13 101 10 [1,5,0,0,3,0,7,0,4,8,9,2] [] Required := by
  refine priced 10001 [(667,p 0x54941c78e628d2c418820c2),(1333,p 0x54941c78e628d24318818c2)] ?_
  decide +kernel

theorem step36211 : Forces 13 101 9 [1,5,0,0,3,0,7,0,4,8,0,2] [] Required := by
  refine splitGap ?_ step76662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76663⟩, step76664⟩, True.intro⟩, step76665⟩, True.intro⟩, step76666⟩, True.intro⟩, True.intro⟩, step76667⟩, True.intro⟩
  decide +kernel

theorem step76668 : Forces 13 101 10 [1,5,0,0,3,0,7,0,4,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213487 : Forces 13 101 12 [1,5,9,0,3,0,7,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213488 : Forces 13 101 12 [1,5,9,11,3,0,7,0,4,0,8,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213489 : Forces 13 101 12 [1,5,9,0,3,11,7,0,4,0,8,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step213490 : Forces 13 101 12 [1,5,9,0,3,0,7,11,4,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step213491 : Forces 13 101 12 [1,5,9,0,3,0,7,0,4,11,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step136788 : Forces 13 101 11 [1,5,9,0,3,0,7,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step213487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213488⟩, True.intro⟩, step213489⟩, True.intro⟩, step213490⟩, True.intro⟩, step213491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76669 : Forces 13 101 10 [1,5,9,0,3,0,7,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136788
  decide +kernel

theorem step213492 : Forces 13 101 12 [1,5,0,9,3,0,7,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step213493 : Forces 13 101 12 [1,5,11,9,3,0,7,0,4,0,8,2] [] Required := by
  refine priced 33 [(1,p 0x32629264c41c99262873103186),(1,p 0x1931492a4a0e4483143988),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step378947 : Forces 13 101 14 [1,5,0,9,3,11,7,0,4,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step378948 : Forces 13 101 14 [1,5,13,9,3,11,7,0,4,0,8,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step378949 : Forces 13 101 14 [1,5,0,9,3,11,7,13,4,0,8,2] [] Required := by
  refine priced 10005 [(667,p 0x326292314818a38a518528a3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step378950 : Forces 13 101 14 [1,5,0,9,3,11,7,0,4,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step306156 : Forces 13 101 13 [1,5,0,9,3,11,7,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step378947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378949⟩, True.intro⟩, step378950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213494 : Forces 13 101 12 [1,5,0,9,3,11,7,0,4,0,8,2] [] Required := by
  refine advance 3 5 ?_ step306156
  decide +kernel

theorem step213495 : Forces 13 101 12 [1,5,0,9,3,0,7,11,4,0,8,2] [] Required := by
  refine priced 10002 [(182,p 0xc98a48c520628e4c9314418834518828c2),(182,p 0xc98a48c5205a8e4c931441882c518828c2),(727,p 0xc98a48a520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step378951 : Forces 13 101 14 [1,5,0,9,3,0,7,0,4,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step378952 : Forces 13 101 14 [1,5,13,9,3,0,7,0,4,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step378953 : Forces 13 101 14 [1,5,0,9,3,13,7,0,4,11,8,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step378954 : Forces 13 101 14 [1,5,0,9,3,0,7,13,4,11,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step306157 : Forces 13 101 13 [1,5,0,9,3,0,7,0,4,11,8,2] [] Required := by
  refine splitGap ?_ step378951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378952⟩, True.intro⟩, True.intro⟩, step378953⟩, True.intro⟩, step378954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213496 : Forces 13 101 12 [1,5,0,9,3,0,7,0,4,11,8,2] [] Required := by
  refine advance 3 5 ?_ step306157
  decide +kernel

theorem step136789 : Forces 13 101 11 [1,5,0,9,3,0,7,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step213492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213493⟩, True.intro⟩, True.intro⟩, step213494⟩, True.intro⟩, step213495⟩, True.intro⟩, step213496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76670 : Forces 13 101 10 [1,5,0,9,3,0,7,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136789
  decide +kernel

theorem step213497 : Forces 13 101 12 [1,5,0,0,3,9,7,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step213498 : Forces 13 101 12 [1,5,11,0,3,9,7,0,4,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step378955 : Forces 13 101 14 [1,5,0,11,3,9,7,0,4,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step378956 : Forces 13 101 14 [1,5,13,11,3,9,7,0,4,0,8,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step378957 : Forces 13 101 14 [1,5,0,11,3,9,7,13,4,0,8,2] [] Required := by
  refine priced 10005 [(667,p 0x326292314818a38a518528a3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step378958 : Forces 13 101 14 [1,5,0,11,3,9,7,0,4,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step306158 : Forces 13 101 13 [1,5,0,11,3,9,7,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step378955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378957⟩, True.intro⟩, step378958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213499 : Forces 13 101 12 [1,5,0,11,3,9,7,0,4,0,8,2] [] Required := by
  refine advance 4 6 ?_ step306158
  decide +kernel

theorem step213500 : Forces 13 101 12 [1,5,0,0,3,9,7,11,4,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x326292314814a38f34518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step213501 : Forces 13 101 12 [1,5,0,0,3,9,7,0,4,11,8,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step136790 : Forces 13 101 11 [1,5,0,0,3,9,7,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step213497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213498⟩, step213499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213500⟩, True.intro⟩, step213501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76671 : Forces 13 101 10 [1,5,0,0,3,9,7,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136790
  decide +kernel

theorem step76672 : Forces 13 101 10 [1,5,0,0,3,0,7,9,4,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step213502 : Forces 13 101 12 [1,5,0,0,3,0,7,0,4,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213503 : Forces 13 101 12 [1,5,11,0,3,0,7,0,4,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step306159 : Forces 13 101 13 [1,5,0,11,3,0,7,0,4,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step306160 : Forces 13 101 13 [1,5,12,11,3,0,7,0,4,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step306161 : Forces 13 101 13 [1,5,0,11,3,12,7,0,4,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step306162 : Forces 13 101 13 [1,5,0,11,3,0,7,12,4,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step213504 : Forces 13 101 12 [1,5,0,11,3,0,7,0,4,9,8,2] [] Required := by
  refine splitGap ?_ step306159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306160⟩, True.intro⟩, True.intro⟩, step306161⟩, True.intro⟩, step306162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213505 : Forces 13 101 12 [1,5,0,0,3,11,7,0,4,9,8,2] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step213506 : Forces 13 101 12 [1,5,0,0,3,0,7,11,4,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step136791 : Forces 13 101 11 [1,5,0,0,3,0,7,0,4,9,8,2] [] Required := by
  refine splitGap ?_ step213502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213503⟩, step213504⟩, True.intro⟩, step213505⟩, True.intro⟩, step213506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76673 : Forces 13 101 10 [1,5,0,0,3,0,7,0,4,9,8,2] [] Required := by
  refine advance 10 12 ?_ step136791
  decide +kernel

theorem step36212 : Forces 13 101 9 [1,5,0,0,3,0,7,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step76668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76669⟩, step76670⟩, True.intro⟩, step76671⟩, True.intro⟩, step76672⟩, True.intro⟩, step76673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16214 : Forces 13 101 8 [1,5,0,0,3,0,7,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step36206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36207⟩, step36208⟩, True.intro⟩, step36209⟩, True.intro⟩, step36210⟩, True.intro⟩, step36211⟩, step36212⟩, True.intro⟩
  decide +kernel

theorem step16215 : Forces 13 101 8 [1,5,0,0,3,0,0,7,4,0,0,2] [] Required := by
  refine priced 100 [(1,p 0xcb2629231482a99262913c618830c2),(1,p 0xcb2629231482a992628d34618830c2),(7,p 0xcb2629231482a992628d2c518828c2),(1,p 0xcb26292314826890628d2c518828c2),(1,p 0x64a52868c62891c318818c2)] ?_
  decide +kernel

end Pure13L101
