import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21116 : Forces 13 101 8 [2,4,0,0,1,0,0,0,0,5,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step21117 : Forces 13 101 8 [2,4,7,0,1,0,0,0,0,5,0,3] [] Required := by
  refine priced 10003 [(1053,p 0xc98b51955544831468a41852082902),(526,p 0xc98b51544f3463142108),(526,p 0xc5ac9a279a318a),(527,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step21118 : Forces 13 101 8 [2,4,0,7,1,0,0,0,0,5,0,3] [] Required := by
  refine priced 10002 [(556,p 0xc98b51965544831439882c518828c2),(555,p 0xc98b51955344831439882c518828c2),(556,p 0x64c5a89a279a318a)] ?_
  decide +kernel

theorem step21119 : Forces 13 101 8 [2,4,0,0,1,7,0,0,0,5,0,3] [] Required := by
  refine priced 10000 [(263,p 0xc98b51965524e610728f34618830c2),(263,p 0xc98b51965524e610728f34618828c2),(88,p 0xc98b5195511ce60e728d1c318818c2),(702,p 0xc98b5154d11ce60e728d1c318818c2),(526,p 0x64c5a8aa688e730b1c318818c2),(176,p 0xc5ac4210)] ?_
  decide +kernel

theorem step21120 : Forces 13 101 8 [2,4,0,0,1,0,7,0,0,5,0,3] [] Required := by
  refine priced 10000 [(833,p 0xc98b51964a41c890628f2c518828c2),(834,p 0xc98b51544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21121 : Forces 13 101 8 [2,4,0,0,1,0,0,7,0,5,0,3] [] Required := by
  refine priced 13 [(1,p 0xc98b51931282a890628f34518828c2),(1,p 0xc98b51525282278e628b1c318818c2)] ?_
  decide +kernel

theorem step21122 : Forces 13 101 8 [2,4,0,0,1,0,0,0,7,5,0,3] [] Required := by
  refine priced 9999 [(370,p 0xc98b50c5a4caa992628f34518828c2),(371,p 0xc98b50c5a4baa890628d2c518828c2),(370,p 0xc98b50c5a49a278e628d2c318818c2),(370,p 0xc98b50c5a49a278e628b1c318818c2)] ?_
  decide +kernel

theorem step48305 : Forces 13 101 9 [2,4,0,0,1,0,0,0,0,5,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step48306 : Forces 13 101 9 [2,4,8,0,1,0,0,0,0,5,7,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step48307 : Forces 13 101 9 [2,4,0,8,1,0,0,0,0,5,7,3] [] Required := by
  refine priced 9999 [(694,p 0x1965544831439882c518828c2),(417,p 0x195513c731439882c518828c2),(278,p 0xaa279a318a),(694,p 0x2279a318a),(417,p 0x2239ce),(278,p 0x39ce)] ?_
  decide +kernel

theorem step48308 : Forces 13 101 9 [2,4,0,0,1,8,0,0,0,5,7,3] [] Required := by
  refine priced 9998 [(169,p 0x1965520e610728f34618830c2),(509,p 0x154d11ce60e728b1c318818c2),(1017,p 0x154511ce60e728b1c318818c2),(508,p 0x2a88e738b1c318818c2),(1865,p 0x5511ce71618c6),(2373,p 0x4210)] ?_
  decide +kernel

theorem step48309 : Forces 13 101 9 [2,4,0,0,1,0,8,0,0,5,7,3] [] Required := by
  refine priced 10001 [(556,p 0x1964a41c890628f2c518828c2),(277,p 0x1954941c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98690 : Forces 13 101 10 [2,4,0,0,1,0,0,8,0,5,7,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step98691 : Forces 13 101 10 [2,4,9,0,1,0,0,8,0,5,7,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step98692 : Forces 13 101 10 [2,4,0,9,1,0,0,8,0,5,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98693 : Forces 13 101 10 [2,4,0,0,1,9,0,8,0,5,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step98694 : Forces 13 101 10 [2,4,0,0,1,0,9,8,0,5,7,3] [] Required := by
  refine priced 10000 [(833,p 0xc98940a49c890628f2c518828c2),(417,p 0x5494a078e628b1c318818c2),(417,p 0x94a478e628b1c318818c2)] ?_
  decide +kernel

theorem step98695 : Forces 13 101 10 [2,4,0,0,1,0,0,8,9,5,7,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step48310 : Forces 13 101 9 [2,4,0,0,1,0,0,8,0,5,7,3] [] Required := by
  refine splitGap ?_ step98690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98691⟩, step98692⟩, True.intro⟩, step98693⟩, step98694⟩, True.intro⟩, step98695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48311 : Forces 13 101 9 [2,4,0,0,1,0,0,0,8,5,7,3] [] Required := by
  refine priced 10003 [(556,p 0xcaa890628d2c518828c2),(555,p 0x9a278e628d1c318818c2),(1667,p 0x44f34631458e18c4)] ?_
  decide +kernel

theorem step21123 : Forces 13 101 8 [2,4,0,0,1,0,0,0,0,5,7,3] [] Required := by
  refine splitGap ?_ step48305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48306⟩, step48307⟩, True.intro⟩, step48308⟩, step48309⟩, step48310⟩, step48311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9649 : Forces 13 101 7 [2,4,0,0,1,0,0,0,0,5,0,3] [] Required := by
  refine splitGap ?_ step21116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21117⟩, step21118⟩, True.intro⟩, step21119⟩, step21120⟩, step21121⟩, step21122⟩, True.intro⟩, step21123⟩, True.intro⟩
  decide +kernel

theorem step3763 : Forces 13 101 6 [2,4,0,0,1,0,0,0,0,5,0,3] [] Required := by
  refine advance 0 2 ?_ step9649
  decide +kernel

theorem step21124 : Forces 13 101 8 [2,4,0,0,1,0,0,0,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step21125 : Forces 13 101 8 [2,4,7,0,1,0,0,0,0,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x65955344831468a41852082902),(1,p 0x2a9a279a318a),(1,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step21126 : Forces 13 101 8 [2,4,0,7,1,0,0,0,0,0,5,3] [] Required := by
  refine collision 3 5 10 12 8 ?_
  decide +kernel

theorem step21127 : Forces 13 101 8 [2,4,0,0,1,7,0,0,0,0,5,3] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step98696 : Forces 13 101 10 [2,4,0,0,1,0,7,0,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step164672 : Forces 13 101 11 [2,4,9,0,1,0,7,0,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step164673 : Forces 13 101 11 [2,4,9,10,1,0,7,0,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step164674 : Forces 13 101 11 [2,4,9,0,1,10,7,0,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x329a6420e2c420c2104),(1,p 0x6534c841c2908),(1,p 0x65344841c2908),(1,p 0x55344841c2908),(4,p 0x4a52)] ?_
  decide +kernel

theorem step251852 : Forces 13 101 12 [2,4,9,0,1,0,7,10,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step251853 : Forces 13 101 12 [2,4,9,11,1,0,7,10,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step251854 : Forces 13 101 12 [2,4,9,0,1,11,7,10,0,0,5,3] [] Required := by
  refine priced 10006 [(556,p 0xcb26250292712930949488c41862083102),(1111,p 0x194c94a02908),(1111,p 0x2a4a52)] ?_
  decide +kernel

theorem step348155 : Forces 13 101 13 [2,4,9,0,1,0,7,10,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348156 : Forces 13 101 13 [2,4,9,12,1,0,7,10,11,0,5,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step348157 : Forces 13 101 13 [2,4,9,0,1,12,7,10,11,0,5,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step348158 : Forces 13 101 13 [2,4,9,0,1,0,7,10,11,12,5,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step251855 : Forces 13 101 12 [2,4,9,0,1,0,7,10,11,0,5,3] [] Required := by
  refine splitGap ?_ step348155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348156⟩, True.intro⟩, step348157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348159 : Forces 13 101 13 [2,4,9,0,1,0,7,10,0,11,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step348160 : Forces 13 101 13 [2,4,9,12,1,0,7,10,0,11,5,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step348161 : Forces 13 101 13 [2,4,9,0,1,12,7,10,0,11,5,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step431799 : Forces 13 101 15 [2,4,9,0,1,0,7,10,12,11,5,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step431800 : Forces 13 101 15 [2,4,9,14,1,0,7,10,12,11,5,3] [] Required := by
  refine collision 1 5 8 11 28 ?_
  decide +kernel

theorem step431801 : Forces 13 101 15 [2,4,9,0,1,14,7,10,12,11,5,3] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step403312 : Forces 13 101 14 [2,4,9,0,1,0,7,10,12,11,5,3] [] Required := by
  refine splitGap ?_ step431799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431800⟩, True.intro⟩, step431801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348162 : Forces 13 101 13 [2,4,9,0,1,0,7,10,12,11,5,3] [] Required := by
  refine advance 1 3 ?_ step403312
  decide +kernel

theorem step251856 : Forces 13 101 12 [2,4,9,0,1,0,7,10,0,11,5,3] [] Required := by
  refine splitGap ?_ step348159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348160⟩, True.intro⟩, step348161⟩, True.intro⟩, True.intro⟩, step348162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164675 : Forces 13 101 11 [2,4,9,0,1,0,7,10,0,0,5,3] [] Required := by
  refine splitGap ?_ step251852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251853⟩, True.intro⟩, step251854⟩, True.intro⟩, True.intro⟩, step251855⟩, step251856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251857 : Forces 13 101 12 [2,4,9,0,1,0,7,0,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step251858 : Forces 13 101 12 [2,4,9,11,1,0,7,0,10,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step251859 : Forces 13 101 12 [2,4,9,0,1,11,7,0,10,0,5,3] [] Required := by
  refine priced 9999 [(476,p 0xc98a493250710830841478c41852082902),(2381,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step348163 : Forces 13 101 13 [2,4,9,0,1,0,7,11,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348164 : Forces 13 101 13 [2,4,9,12,1,0,7,11,10,0,5,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step348165 : Forces 13 101 13 [2,4,9,0,1,12,7,11,10,0,5,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step431802 : Forces 13 101 15 [2,4,9,0,1,0,7,11,10,12,5,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step431803 : Forces 13 101 15 [2,4,9,14,1,0,7,11,10,12,5,3] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step431804 : Forces 13 101 15 [2,4,9,0,1,14,7,11,10,12,5,3] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step403313 : Forces 13 101 14 [2,4,9,0,1,0,7,11,10,12,5,3] [] Required := by
  refine splitGap ?_ step431802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431803⟩, True.intro⟩, step431804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348166 : Forces 13 101 13 [2,4,9,0,1,0,7,11,10,12,5,3] [] Required := by
  refine advance 1 3 ?_ step403313
  decide +kernel

theorem step251860 : Forces 13 101 12 [2,4,9,0,1,0,7,11,10,0,5,3] [] Required := by
  refine splitGap ?_ step348163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348164⟩, True.intro⟩, step348165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348167 : Forces 13 101 13 [2,4,9,0,1,0,7,0,10,11,5,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step348168 : Forces 13 101 13 [2,4,9,12,1,0,7,0,10,11,5,3] [] Required := by
  refine collision 1 5 8 11 26 ?_
  decide +kernel

theorem step348169 : Forces 13 101 13 [2,4,9,0,1,12,7,0,10,11,5,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step348170 : Forces 13 101 13 [2,4,9,0,1,0,7,12,10,11,5,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step251861 : Forces 13 101 12 [2,4,9,0,1,0,7,0,10,11,5,3] [] Required := by
  refine splitGap ?_ step348167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348168⟩, True.intro⟩, step348169⟩, True.intro⟩, step348170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164676 : Forces 13 101 11 [2,4,9,0,1,0,7,0,10,0,5,3] [] Required := by
  refine splitGap ?_ step251857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251858⟩, True.intro⟩, step251859⟩, True.intro⟩, step251860⟩, True.intro⟩, step251861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164677 : Forces 13 101 11 [2,4,9,0,1,0,7,0,0,10,5,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step98697 : Forces 13 101 10 [2,4,9,0,1,0,7,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step164672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164673⟩, True.intro⟩, step164674⟩, True.intro⟩, step164675⟩, step164676⟩, step164677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98698 : Forces 13 101 10 [2,4,0,9,1,0,7,0,0,0,5,3] [] Required := by
  refine priced 10002 [(149,p 0x32cb2620e4c931441883c618830c2),(150,p 0x32cb2520e44831439882c518828c2),(746,p 0x32cae4a0e44831439882c518828c2),(298,p 0x5d321081a318a),(150,p 0x2a4a52)] ?_
  decide +kernel

theorem step98699 : Forces 13 101 10 [2,4,0,0,1,9,7,0,0,0,5,3] [] Required := by
  refine priced 10000 [(357,p 0x32cb2520e25061282913c618830c2),(1072,p 0xcaa990838d1c318818c2),(714,p 0xca6990838b1c318818c2),(1071,p 0x4a52)] ?_
  decide +kernel

theorem step164678 : Forces 13 101 11 [2,4,0,0,1,0,7,9,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step164679 : Forces 13 101 11 [2,4,10,0,1,0,7,9,0,0,5,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step164680 : Forces 13 101 11 [2,4,0,10,1,0,7,9,0,0,5,3] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step164681 : Forces 13 101 11 [2,4,0,0,1,10,7,9,0,0,5,3] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step251862 : Forces 13 101 12 [2,4,0,0,1,0,7,9,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step348171 : Forces 13 101 13 [2,4,11,0,1,0,7,9,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348172 : Forces 13 101 13 [2,4,11,12,1,0,7,9,10,0,5,3] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520628e4c93143988),(2,p 0x64c52452904483143988),(1,p 0x19314922418a),(2,p 0x1929491e398a)] ?_
  decide +kernel

theorem step348173 : Forces 13 101 13 [2,4,11,0,1,12,7,9,10,0,5,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step348174 : Forces 13 101 13 [2,4,11,0,1,0,7,9,10,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step251863 : Forces 13 101 12 [2,4,11,0,1,0,7,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step348171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348172⟩, True.intro⟩, step348173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251864 : Forces 13 101 12 [2,4,0,11,1,0,7,9,10,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step251865 : Forces 13 101 12 [2,4,0,0,1,11,7,9,10,0,5,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step251866 : Forces 13 101 12 [2,4,0,0,1,0,7,9,10,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step164682 : Forces 13 101 11 [2,4,0,0,1,0,7,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step251862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251863⟩, step251864⟩, True.intro⟩, step251865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251867 : Forces 13 101 12 [2,4,0,0,1,0,7,9,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step251868 : Forces 13 101 12 [2,4,11,0,1,0,7,9,0,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step251869 : Forces 13 101 12 [2,4,0,11,1,0,7,9,0,10,5,3] [] Required := by
  refine priced 10003 [(526,p 0x64c4a0524e44831441882c518828c2),(527,p 0x64b4a04a4e44831439882c518828c2),(526,p 0x4a5234631418c6)] ?_
  decide +kernel

theorem step251870 : Forces 13 101 12 [2,4,0,0,1,11,7,9,0,10,5,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step251871 : Forces 13 101 12 [2,4,0,0,1,0,7,9,11,10,5,3] [] Required := by
  refine priced 10 [(1,p 0x992628f2c518828c2)] ?_
  decide +kernel

theorem step164683 : Forces 13 101 11 [2,4,0,0,1,0,7,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step251867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251868⟩, step251869⟩, True.intro⟩, step251870⟩, True.intro⟩, True.intro⟩, step251871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98700 : Forces 13 101 10 [2,4,0,0,1,0,7,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step164678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164679⟩, step164680⟩, True.intro⟩, step164681⟩, True.intro⟩, True.intro⟩, step164682⟩, step164683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164684 : Forces 13 101 11 [2,4,0,0,1,0,7,0,9,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step251872 : Forces 13 101 12 [2,4,10,0,1,0,7,0,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step251873 : Forces 13 101 12 [2,4,10,11,1,0,7,0,9,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step403314 : Forces 13 101 14 [2,4,10,0,1,11,7,0,9,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403315 : Forces 13 101 14 [2,4,10,13,1,11,7,0,9,0,5,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step444395 : Forces 13 101 16 [2,4,10,0,1,11,7,13,9,0,5,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444396 : Forces 13 101 16 [2,4,10,15,1,11,7,13,9,0,5,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step444397 : Forces 13 101 16 [2,4,10,0,1,11,7,13,9,15,5,3] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step431805 : Forces 13 101 15 [2,4,10,0,1,11,7,13,9,0,5,3] [] Required := by
  refine splitGap ?_ step444395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403316 : Forces 13 101 14 [2,4,10,0,1,11,7,13,9,0,5,3] [] Required := by
  refine advance 1 3 ?_ step431805
  decide +kernel

theorem step403317 : Forces 13 101 14 [2,4,10,0,1,11,7,0,9,13,5,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step348175 : Forces 13 101 13 [2,4,10,0,1,11,7,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step403314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403316⟩, True.intro⟩, step403317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251874 : Forces 13 101 12 [2,4,10,0,1,11,7,0,9,0,5,3] [] Required := by
  refine advance 4 6 ?_ step348175
  decide +kernel

theorem step348176 : Forces 13 101 13 [2,4,10,0,1,0,7,11,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348177 : Forces 13 101 13 [2,4,10,12,1,0,7,11,9,0,5,3] [] Required := by
  refine collision 1 5 6 9 27 ?_
  decide +kernel

theorem step348178 : Forces 13 101 13 [2,4,10,0,1,12,7,11,9,0,5,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step348179 : Forces 13 101 13 [2,4,10,0,1,0,7,11,9,12,5,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step251875 : Forces 13 101 12 [2,4,10,0,1,0,7,11,9,0,5,3] [] Required := by
  refine splitGap ?_ step348176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348177⟩, True.intro⟩, step348178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251876 : Forces 13 101 12 [2,4,10,0,1,0,7,0,9,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step164685 : Forces 13 101 11 [2,4,10,0,1,0,7,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step251872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251873⟩, True.intro⟩, step251874⟩, True.intro⟩, step251875⟩, True.intro⟩, step251876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164686 : Forces 13 101 11 [2,4,0,10,1,0,7,0,9,0,5,3] [] Required := by
  refine priced 9997 [(357,p 0x193149325a0e4c9314418834518828c2),(714,p 0x1931492a4a0e44831439882c518828c2),(1072,p 0x5294)] ?_
  decide +kernel

theorem step348180 : Forces 13 101 13 [2,4,0,0,1,10,7,0,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step348181 : Forces 13 101 13 [2,4,12,0,1,10,7,0,9,0,5,3] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step348182 : Forces 13 101 13 [2,4,0,12,1,10,7,0,9,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x64c524a928388418420a2c518828c2),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step403318 : Forces 13 101 14 [2,4,0,0,1,10,7,12,9,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step403319 : Forces 13 101 14 [2,4,13,0,1,10,7,12,9,0,5,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step403320 : Forces 13 101 14 [2,4,0,13,1,10,7,12,9,0,5,3] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step403321 : Forces 13 101 14 [2,4,0,0,1,10,7,12,9,13,5,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step348183 : Forces 13 101 13 [2,4,0,0,1,10,7,12,9,0,5,3] [] Required := by
  refine splitGap ?_ step403318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403319⟩, step403320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348184 : Forces 13 101 13 [2,4,0,0,1,10,7,0,9,12,5,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step251877 : Forces 13 101 12 [2,4,0,0,1,10,7,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step348180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348181⟩, step348182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348183⟩, True.intro⟩, step348184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164687 : Forces 13 101 11 [2,4,0,0,1,10,7,0,9,0,5,3] [] Required := by
  refine advance 4 6 ?_ step251877
  decide +kernel

theorem step251878 : Forces 13 101 12 [2,4,0,0,1,0,7,10,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step251879 : Forces 13 101 12 [2,4,11,0,1,0,7,10,9,0,5,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step251880 : Forces 13 101 12 [2,4,0,11,1,0,7,10,9,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step251881 : Forces 13 101 12 [2,4,0,0,1,11,7,10,9,0,5,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step251882 : Forces 13 101 12 [2,4,0,0,1,0,7,10,9,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step164688 : Forces 13 101 11 [2,4,0,0,1,0,7,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step251878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251879⟩, step251880⟩, True.intro⟩, step251881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251883 : Forces 13 101 12 [2,4,0,0,1,0,7,0,9,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step251884 : Forces 13 101 12 [2,4,11,0,1,0,7,0,9,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step403322 : Forces 13 101 14 [2,4,0,11,1,0,7,0,9,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step403323 : Forces 13 101 14 [2,4,13,11,1,0,7,0,9,10,5,3] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step403324 : Forces 13 101 14 [2,4,0,11,1,13,7,0,9,10,5,3] [] Required := by
  refine priced 3 [(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step403325 : Forces 13 101 14 [2,4,0,11,1,0,7,13,9,10,5,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step348185 : Forces 13 101 13 [2,4,0,11,1,0,7,0,9,10,5,3] [] Required := by
  refine splitGap ?_ step403322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403323⟩, True.intro⟩, True.intro⟩, step403324⟩, True.intro⟩, step403325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251885 : Forces 13 101 12 [2,4,0,11,1,0,7,0,9,10,5,3] [] Required := by
  refine advance 3 5 ?_ step348185
  decide +kernel

theorem step251886 : Forces 13 101 12 [2,4,0,0,1,11,7,0,9,10,5,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step251887 : Forces 13 101 12 [2,4,0,0,1,0,7,11,9,10,5,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step164689 : Forces 13 101 11 [2,4,0,0,1,0,7,0,9,10,5,3] [] Required := by
  refine splitGap ?_ step251883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251884⟩, step251885⟩, True.intro⟩, step251886⟩, True.intro⟩, step251887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98701 : Forces 13 101 10 [2,4,0,0,1,0,7,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step164684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164685⟩, step164686⟩, True.intro⟩, step164687⟩, True.intro⟩, step164688⟩, True.intro⟩, step164689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164690 : Forces 13 101 11 [2,4,0,0,1,0,7,0,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step164691 : Forces 13 101 11 [2,4,10,0,1,0,7,0,0,9,5,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step164692 : Forces 13 101 11 [2,4,0,10,1,0,7,0,0,9,5,3] [] Required := by
  refine priced 10000 [(1111,p 0xcae4a0e44831439882c518828c2),(556,p 0x1321081a318a)] ?_
  decide +kernel

theorem step164693 : Forces 13 101 11 [2,4,0,0,1,10,7,0,0,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step164694 : Forces 13 101 11 [2,4,0,0,1,0,7,10,0,9,5,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step251888 : Forces 13 101 12 [2,4,0,0,1,0,7,0,10,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step251889 : Forces 13 101 12 [2,4,11,0,1,0,7,0,10,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step403326 : Forces 13 101 14 [2,4,0,11,1,0,7,0,10,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step403327 : Forces 13 101 14 [2,4,13,11,1,0,7,0,10,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step403328 : Forces 13 101 14 [2,4,0,11,1,13,7,0,10,9,5,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step403329 : Forces 13 101 14 [2,4,0,11,1,0,7,13,10,9,5,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step348186 : Forces 13 101 13 [2,4,0,11,1,0,7,0,10,9,5,3] [] Required := by
  refine splitGap ?_ step403326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403327⟩, True.intro⟩, True.intro⟩, step403328⟩, True.intro⟩, step403329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251890 : Forces 13 101 12 [2,4,0,11,1,0,7,0,10,9,5,3] [] Required := by
  refine advance 3 5 ?_ step348186
  decide +kernel

theorem step251891 : Forces 13 101 12 [2,4,0,0,1,11,7,0,10,9,5,3] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step251892 : Forces 13 101 12 [2,4,0,0,1,0,7,11,10,9,5,3] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step164695 : Forces 13 101 11 [2,4,0,0,1,0,7,0,10,9,5,3] [] Required := by
  refine splitGap ?_ step251888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251889⟩, step251890⟩, True.intro⟩, step251891⟩, True.intro⟩, step251892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98702 : Forces 13 101 10 [2,4,0,0,1,0,7,0,0,9,5,3] [] Required := by
  refine splitGap ?_ step164690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164691⟩, step164692⟩, True.intro⟩, step164693⟩, True.intro⟩, step164694⟩, step164695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48312 : Forces 13 101 9 [2,4,0,0,1,0,7,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step98696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98697⟩, step98698⟩, True.intro⟩, step98699⟩, True.intro⟩, step98700⟩, step98701⟩, step98702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21128 : Forces 13 101 8 [2,4,0,0,1,0,7,0,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step48312
  decide +kernel

end Pure13L101
