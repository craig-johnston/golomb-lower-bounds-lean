import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25868 : Forces 13 101 9 [1,4,0,0,2,0,0,0,0,6,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step25869 : Forces 13 101 9 [1,4,8,0,2,0,0,0,0,6,7,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step25870 : Forces 13 101 9 [1,4,0,8,2,0,0,0,0,6,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step25871 : Forces 13 101 9 [1,4,0,0,2,8,0,0,0,6,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step56929 : Forces 13 101 10 [1,4,0,0,2,0,8,0,0,6,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step56930 : Forces 13 101 10 [1,4,9,0,2,0,8,0,0,6,7,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step56931 : Forces 13 101 10 [1,4,0,9,2,0,8,0,0,6,7,3] [] Required := by
  refine priced 10000 [(833,p 0xcae520e44831439882c518828c2),(278,p 0xcaa4a0e44831439882c518828c2),(556,p 0x1321081a318a)] ?_
  decide +kernel

theorem step56932 : Forces 13 101 10 [1,4,0,0,2,9,8,0,0,6,7,3] [] Required := by
  refine priced 10001 [(667,p 0x2e990838d1c318818c2),(666,p 0x2a990838b1c318818c2),(1334,p 0x2a890838b1c318818c2),(666,p 0x55121071618c6),(667,p 0x4d121071618c6),(667,p 0x1321081618c6)] ?_
  decide +kernel

theorem step175594 : Forces 13 101 12 [1,4,0,0,2,0,8,9,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175595 : Forces 13 101 12 [1,4,11,0,2,0,8,9,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step175596 : Forces 13 101 12 [1,4,0,11,2,0,8,9,0,6,7,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step175597 : Forces 13 101 12 [1,4,0,0,2,11,8,9,0,6,7,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step175598 : Forces 13 101 12 [1,4,0,0,2,0,8,9,11,6,7,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step108996 : Forces 13 101 11 [1,4,0,0,2,0,8,9,0,6,7,3] [] Required := by
  refine splitGap ?_ step175594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175595⟩, step175596⟩, True.intro⟩, step175597⟩, True.intro⟩, True.intro⟩, step175598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56933 : Forces 13 101 10 [1,4,0,0,2,0,8,9,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step108996
  decide +kernel

theorem step56934 : Forces 13 101 10 [1,4,0,0,2,0,8,0,9,6,7,3] [] Required := by
  refine priced 10002 [(635,p 0x64a41c890628f2c518828c2),(159,p 0x54941c78e628d2c518828c2),(317,p 0x4c841c78e628d1c318818c2),(635,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step25872 : Forces 13 101 9 [1,4,0,0,2,0,8,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step56929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56930⟩, step56931⟩, True.intro⟩, step56932⟩, True.intro⟩, step56933⟩, step56934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56935 : Forces 13 101 10 [1,4,0,0,2,0,0,8,0,6,7,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step56936 : Forces 13 101 10 [1,4,9,0,2,0,0,8,0,6,7,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step56937 : Forces 13 101 10 [1,4,0,9,2,0,0,8,0,6,7,3] [] Required := by
  refine priced 10000 [(333,p 0xc989415448314418834618830c2),(667,p 0xc98941544831439882c518828c2),(333,p 0x79a318a),(334,p 0x39ce)] ?_
  decide +kernel

theorem step263659 : Forces 13 101 13 [1,4,0,0,2,9,0,8,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step263660 : Forces 13 101 13 [1,4,12,0,2,9,0,8,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step263661 : Forces 13 101 13 [1,4,0,12,2,9,0,8,0,6,7,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step406260 : Forces 13 101 15 [1,4,0,0,2,9,12,8,0,6,7,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step406261 : Forces 13 101 15 [1,4,14,0,2,9,12,8,0,6,7,3] [] Required := by
  refine priced 4 [(1,p 0x5494a02908),(1,p 0x94a42908)] ?_
  decide +kernel

theorem step406262 : Forces 13 101 15 [1,4,0,14,2,9,12,8,0,6,7,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step406263 : Forces 13 101 15 [1,4,0,0,2,9,12,8,14,6,7,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step353813 : Forces 13 101 14 [1,4,0,0,2,9,12,8,0,6,7,3] [] Required := by
  refine splitGap ?_ step406260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406261⟩, step406262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263662 : Forces 13 101 13 [1,4,0,0,2,9,12,8,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step353813
  decide +kernel

theorem step263663 : Forces 13 101 13 [1,4,0,0,2,9,0,8,12,6,7,3] [] Required := by
  refine priced 10 [(2,p 0x111ce60e728d1c318818c2),(1,p 0xe738b1c318818c2),(1,p 0x1ce71618c6)] ?_
  decide +kernel

theorem step175599 : Forces 13 101 12 [1,4,0,0,2,9,0,8,0,6,7,3] [] Required := by
  refine splitGap ?_ step263659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263660⟩, step263661⟩, True.intro⟩, True.intro⟩, step263662⟩, True.intro⟩, step263663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108997 : Forces 13 101 11 [1,4,0,0,2,9,0,8,0,6,7,3] [] Required := by
  refine advance 4 6 ?_ step175599
  decide +kernel

theorem step56938 : Forces 13 101 10 [1,4,0,0,2,9,0,8,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step108997
  decide +kernel

theorem step175600 : Forces 13 101 12 [1,4,0,0,2,0,9,8,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175601 : Forces 13 101 12 [1,4,11,0,2,0,9,8,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step175602 : Forces 13 101 12 [1,4,0,11,2,0,9,8,0,6,7,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step175603 : Forces 13 101 12 [1,4,0,0,2,11,9,8,0,6,7,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step175604 : Forces 13 101 12 [1,4,0,0,2,0,9,8,11,6,7,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step108998 : Forces 13 101 11 [1,4,0,0,2,0,9,8,0,6,7,3] [] Required := by
  refine splitGap ?_ step175600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175601⟩, step175602⟩, True.intro⟩, step175603⟩, True.intro⟩, True.intro⟩, step175604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56939 : Forces 13 101 10 [1,4,0,0,2,0,9,8,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step108998
  decide +kernel

theorem step56940 : Forces 13 101 10 [1,4,0,0,2,0,0,8,9,6,7,3] [] Required := by
  refine priced 33 [(1,p 0x2678e628d2c518828c2),(8,p 0x2278c628b1c318818c2),(2,p 0xf3463142908),(2,p 0x739c2908)] ?_
  decide +kernel

theorem step25873 : Forces 13 101 9 [1,4,0,0,2,0,0,8,0,6,7,3] [] Required := by
  refine splitGap ?_ step56935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56936⟩, step56937⟩, True.intro⟩, step56938⟩, step56939⟩, True.intro⟩, step56940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25874 : Forces 13 101 9 [1,4,0,0,2,0,0,0,8,6,7,3] [] Required := by
  refine priced 10003 [(541,p 0xcaa890628f2c518828c2),(540,p 0xaa278e628d2c318818c2),(270,p 0x9a278e628d1c318818c2),(541,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step11704 : Forces 13 101 8 [1,4,0,0,2,0,0,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step25868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25869⟩, step25870⟩, True.intro⟩, step25871⟩, step25872⟩, step25873⟩, step25874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11705 : Forces 13 101 8 [1,4,0,0,2,0,0,0,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step11706 : Forces 13 101 8 [1,4,7,0,2,0,0,0,0,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x65955344831468a41852082902),(1,p 0x2a9a279a318a),(1,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step11707 : Forces 13 101 8 [1,4,0,7,2,0,0,0,0,0,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11708 : Forces 13 101 8 [1,4,0,0,2,7,0,0,0,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step25875 : Forces 13 101 9 [1,4,0,0,2,0,7,0,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step108999 : Forces 13 101 11 [1,4,8,0,2,0,7,0,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step109000 : Forces 13 101 11 [1,4,8,10,2,0,7,0,0,0,6,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step109001 : Forces 13 101 11 [1,4,8,0,2,10,7,0,0,0,6,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step175605 : Forces 13 101 12 [1,4,8,0,2,0,7,10,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175606 : Forces 13 101 12 [1,4,8,11,2,0,7,10,0,0,6,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step175607 : Forces 13 101 12 [1,4,8,0,2,11,7,10,0,0,6,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step406264 : Forces 13 101 15 [1,4,8,0,2,0,7,10,11,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step406265 : Forces 13 101 15 [1,4,8,14,2,0,7,10,11,0,6,3] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step406266 : Forces 13 101 15 [1,4,8,0,2,14,7,10,11,0,6,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step433102 : Forces 13 101 16 [1,4,8,0,2,0,7,10,11,14,6,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step433103 : Forces 13 101 16 [1,4,8,15,2,0,7,10,11,14,6,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step433104 : Forces 13 101 16 [1,4,8,0,2,15,7,10,11,14,6,3] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step406267 : Forces 13 101 15 [1,4,8,0,2,0,7,10,11,14,6,3] [] Required := by
  refine splitGap ?_ step433102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433103⟩, True.intro⟩, step433104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353814 : Forces 13 101 14 [1,4,8,0,2,0,7,10,11,0,6,3] [] Required := by
  refine splitGap ?_ step406264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406265⟩, True.intro⟩, step406266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263664 : Forces 13 101 13 [1,4,8,0,2,0,7,10,11,0,6,3] [] Required := by
  refine advance 0 3 ?_ step353814
  decide +kernel

theorem step175608 : Forces 13 101 12 [1,4,8,0,2,0,7,10,11,0,6,3] [] Required := by
  refine advance 1 3 ?_ step263664
  decide +kernel

theorem step175609 : Forces 13 101 12 [1,4,8,0,2,0,7,10,0,11,6,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step109002 : Forces 13 101 11 [1,4,8,0,2,0,7,10,0,0,6,3] [] Required := by
  refine splitGap ?_ step175605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175606⟩, True.intro⟩, step175607⟩, True.intro⟩, True.intro⟩, step175608⟩, step175609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175610 : Forces 13 101 12 [1,4,8,0,2,0,7,0,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175611 : Forces 13 101 12 [1,4,8,11,2,0,7,0,10,0,6,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step175612 : Forces 13 101 12 [1,4,8,0,2,11,7,0,10,0,6,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step406268 : Forces 13 101 15 [1,4,8,0,2,0,7,11,10,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step406269 : Forces 13 101 15 [1,4,8,14,2,0,7,11,10,0,6,3] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step406270 : Forces 13 101 15 [1,4,8,0,2,14,7,11,10,0,6,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step433105 : Forces 13 101 16 [1,4,8,0,2,0,7,11,10,14,6,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step433106 : Forces 13 101 16 [1,4,8,15,2,0,7,11,10,14,6,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step433107 : Forces 13 101 16 [1,4,8,0,2,15,7,11,10,14,6,3] [] Required := by
  refine collision 5 8 8 12 33 ?_
  decide +kernel

theorem step406271 : Forces 13 101 15 [1,4,8,0,2,0,7,11,10,14,6,3] [] Required := by
  refine splitGap ?_ step433105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433106⟩, True.intro⟩, step433107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353815 : Forces 13 101 14 [1,4,8,0,2,0,7,11,10,0,6,3] [] Required := by
  refine splitGap ?_ step406268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406269⟩, True.intro⟩, step406270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263665 : Forces 13 101 13 [1,4,8,0,2,0,7,11,10,0,6,3] [] Required := by
  refine advance 0 3 ?_ step353815
  decide +kernel

theorem step175613 : Forces 13 101 12 [1,4,8,0,2,0,7,11,10,0,6,3] [] Required := by
  refine advance 1 3 ?_ step263665
  decide +kernel

theorem step406272 : Forces 13 101 15 [1,4,8,0,2,0,7,0,10,11,6,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step406273 : Forces 13 101 15 [1,4,8,14,2,0,7,0,10,11,6,3] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step406274 : Forces 13 101 15 [1,4,8,0,2,14,7,0,10,11,6,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step406275 : Forces 13 101 15 [1,4,8,0,2,0,7,14,10,11,6,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step353816 : Forces 13 101 14 [1,4,8,0,2,0,7,0,10,11,6,3] [] Required := by
  refine splitGap ?_ step406272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406273⟩, True.intro⟩, step406274⟩, True.intro⟩, step406275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263666 : Forces 13 101 13 [1,4,8,0,2,0,7,0,10,11,6,3] [] Required := by
  refine advance 0 3 ?_ step353816
  decide +kernel

theorem step175614 : Forces 13 101 12 [1,4,8,0,2,0,7,0,10,11,6,3] [] Required := by
  refine advance 1 3 ?_ step263666
  decide +kernel

theorem step109003 : Forces 13 101 11 [1,4,8,0,2,0,7,0,10,0,6,3] [] Required := by
  refine splitGap ?_ step175610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175611⟩, True.intro⟩, step175612⟩, True.intro⟩, step175613⟩, True.intro⟩, step175614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175615 : Forces 13 101 12 [1,4,8,0,2,0,7,0,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step175616 : Forces 13 101 12 [1,4,8,11,2,0,7,0,0,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step175617 : Forces 13 101 12 [1,4,8,0,2,11,7,0,0,10,6,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step175618 : Forces 13 101 12 [1,4,8,0,2,0,7,11,0,10,6,3] [] Required := by
  refine priced 2 [(1,p 0x4a523463142908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step406276 : Forces 13 101 15 [1,4,8,0,2,0,7,0,11,10,6,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step406277 : Forces 13 101 15 [1,4,8,14,2,0,7,0,11,10,6,3] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step406278 : Forces 13 101 15 [1,4,8,0,2,14,7,0,11,10,6,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step406279 : Forces 13 101 15 [1,4,8,0,2,0,7,14,11,10,6,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step353817 : Forces 13 101 14 [1,4,8,0,2,0,7,0,11,10,6,3] [] Required := by
  refine splitGap ?_ step406276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406277⟩, True.intro⟩, step406278⟩, True.intro⟩, step406279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263667 : Forces 13 101 13 [1,4,8,0,2,0,7,0,11,10,6,3] [] Required := by
  refine advance 0 3 ?_ step353817
  decide +kernel

theorem step175619 : Forces 13 101 12 [1,4,8,0,2,0,7,0,11,10,6,3] [] Required := by
  refine advance 1 3 ?_ step263667
  decide +kernel

theorem step109004 : Forces 13 101 11 [1,4,8,0,2,0,7,0,0,10,6,3] [] Required := by
  refine splitGap ?_ step175615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175616⟩, True.intro⟩, step175617⟩, True.intro⟩, step175618⟩, step175619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56941 : Forces 13 101 10 [1,4,8,0,2,0,7,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step108999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109000⟩, True.intro⟩, step109001⟩, True.intro⟩, step109002⟩, step109003⟩, step109004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25876 : Forces 13 101 9 [1,4,8,0,2,0,7,0,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56941
  decide +kernel

theorem step25877 : Forces 13 101 9 [1,4,0,8,2,0,7,0,0,0,6,3] [] Required := by
  refine priced 9997 [(294,p 0x32cb2520e4c9314418834518828c2),(784,p 0x32caa4a0e44831439882c518828c2),(98,p 0x55321081a318a),(589,p 0xaa64210),(294,p 0x2a4a52),(588,p 0x5294)] ?_
  decide +kernel

theorem step175620 : Forces 13 101 12 [1,4,0,0,2,8,7,0,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step175621 : Forces 13 101 12 [1,4,11,0,2,8,7,0,0,0,6,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step175622 : Forces 13 101 12 [1,4,0,11,2,8,7,0,0,0,6,3] [] Required := by
  refine priced 1 [(1,p 0x154c842018c6)] ?_
  decide +kernel

theorem step175623 : Forces 13 101 12 [1,4,0,0,2,8,7,11,0,0,6,3] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e252612929134618830c2),(833,p 0x32a92940d1c318818c2),(833,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step263668 : Forces 13 101 13 [1,4,0,0,2,8,7,0,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step263669 : Forces 13 101 13 [1,4,12,0,2,8,7,0,11,0,6,3] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step263670 : Forces 13 101 13 [1,4,0,12,2,8,7,0,11,0,6,3] [] Required := by
  refine priced 10004 [(455,p 0xc98a499290712830941442083c618830c2),(1363,p 0x19294926420e1c318818c2)] ?_
  decide +kernel

theorem step353818 : Forces 13 101 14 [1,4,0,0,2,8,7,12,11,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step353819 : Forces 13 101 14 [1,4,13,0,2,8,7,12,11,0,6,3] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step353820 : Forces 13 101 14 [1,4,0,13,2,8,7,12,11,0,6,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step353821 : Forces 13 101 14 [1,4,0,0,2,8,7,12,11,13,6,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step263671 : Forces 13 101 13 [1,4,0,0,2,8,7,12,11,0,6,3] [] Required := by
  refine splitGap ?_ step353818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353819⟩, step353820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263672 : Forces 13 101 13 [1,4,0,0,2,8,7,0,11,12,6,3] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step175624 : Forces 13 101 12 [1,4,0,0,2,8,7,0,11,0,6,3] [] Required := by
  refine splitGap ?_ step263668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263669⟩, step263670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263671⟩, True.intro⟩, step263672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175625 : Forces 13 101 12 [1,4,0,0,2,8,7,0,0,11,6,3] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step109005 : Forces 13 101 11 [1,4,0,0,2,8,7,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step175620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175621⟩, step175622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175623⟩, step175624⟩, step175625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56942 : Forces 13 101 10 [1,4,0,0,2,8,7,0,0,0,6,3] [] Required := by
  refine advance 4 6 ?_ step109005
  decide +kernel

theorem step25878 : Forces 13 101 9 [1,4,0,0,2,8,7,0,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56942
  decide +kernel

theorem step109006 : Forces 13 101 11 [1,4,0,0,2,0,7,8,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step109007 : Forces 13 101 11 [1,4,10,0,2,0,7,8,0,0,6,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step175626 : Forces 13 101 12 [1,4,0,10,2,0,7,8,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step175627 : Forces 13 101 12 [1,4,11,10,2,0,7,8,0,0,6,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step175628 : Forces 13 101 12 [1,4,0,10,2,11,7,8,0,0,6,3] [] Required := by
  refine priced 10003 [(189,p 0x65931281693894984a4a3c618830c2),(377,p 0x65931281493894984a4a3c618830c2),(189,p 0x65931281493894984a4a34518828c2),(754,p 0x6494a418c6)] ?_
  decide +kernel

theorem step175629 : Forces 13 101 12 [1,4,0,10,2,0,7,8,11,0,6,3] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c5205a8e4c9314418834518828c2),(179,p 0xc98a48c520528e44831439882c518828c2),(535,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step353822 : Forces 13 101 14 [1,4,0,10,2,0,7,8,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353823 : Forces 13 101 14 [1,4,13,10,2,0,7,8,0,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step353824 : Forces 13 101 14 [1,4,0,10,2,13,7,8,0,11,6,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step353825 : Forces 13 101 14 [1,4,0,10,2,0,7,8,13,11,6,3] [] Required := by
  refine priced 84 [(3,p 0x4c9314418834518828c2),(6,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step263673 : Forces 13 101 13 [1,4,0,10,2,0,7,8,0,11,6,3] [] Required := by
  refine splitGap ?_ step353822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353823⟩, True.intro⟩, True.intro⟩, step353824⟩, True.intro⟩, True.intro⟩, step353825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175630 : Forces 13 101 12 [1,4,0,10,2,0,7,8,0,11,6,3] [] Required := by
  refine advance 3 5 ?_ step263673
  decide +kernel

theorem step109008 : Forces 13 101 11 [1,4,0,10,2,0,7,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step175626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175627⟩, True.intro⟩, True.intro⟩, step175628⟩, True.intro⟩, True.intro⟩, step175629⟩, step175630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175631 : Forces 13 101 12 [1,4,0,0,2,10,7,8,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step175632 : Forces 13 101 12 [1,4,11,0,2,10,7,8,0,0,6,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step175633 : Forces 13 101 12 [1,4,0,11,2,10,7,8,0,0,6,3] [] Required := by
  refine priced 10003 [(189,p 0x65931281693894984a4a3c618830c2),(377,p 0x65931281493894984a4a3c618830c2),(189,p 0x65931281493894984a4a34518828c2),(754,p 0x6494a418c6)] ?_
  decide +kernel

theorem step175634 : Forces 13 101 12 [1,4,0,0,2,10,7,8,11,0,6,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step175635 : Forces 13 101 12 [1,4,0,0,2,10,7,8,0,11,6,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step109009 : Forces 13 101 11 [1,4,0,0,2,10,7,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step175631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175632⟩, step175633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175634⟩, step175635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175636 : Forces 13 101 12 [1,4,0,0,2,0,7,8,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step175637 : Forces 13 101 12 [1,4,11,0,2,0,7,8,10,0,6,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step175638 : Forces 13 101 12 [1,4,0,11,2,0,7,8,10,0,6,3] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c5205a8e4c9314418834518828c2),(179,p 0xc98a48c520528e44831439882c518828c2),(535,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step175639 : Forces 13 101 12 [1,4,0,0,2,11,7,8,10,0,6,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step175640 : Forces 13 101 12 [1,4,0,0,2,0,7,8,10,11,6,3] [] Required := by
  refine priced 10 [(1,p 0x992628f2c518828c2)] ?_
  decide +kernel

theorem step109010 : Forces 13 101 11 [1,4,0,0,2,0,7,8,10,0,6,3] [] Required := by
  refine splitGap ?_ step175636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175637⟩, step175638⟩, True.intro⟩, step175639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175641 : Forces 13 101 12 [1,4,0,0,2,0,7,8,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175642 : Forces 13 101 12 [1,4,11,0,2,0,7,8,0,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step263674 : Forces 13 101 13 [1,4,0,11,2,0,7,8,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step263675 : Forces 13 101 13 [1,4,12,11,2,0,7,8,0,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263676 : Forces 13 101 13 [1,4,0,11,2,12,7,8,0,10,6,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step263677 : Forces 13 101 13 [1,4,0,11,2,0,7,8,12,10,6,3] [] Required := by
  refine priced 9997 [(241,p 0x4c8314418834518828c2),(602,p 0x44831441882c518828c2),(241,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step175643 : Forces 13 101 12 [1,4,0,11,2,0,7,8,0,10,6,3] [] Required := by
  refine splitGap ?_ step263674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263675⟩, True.intro⟩, True.intro⟩, step263676⟩, True.intro⟩, True.intro⟩, step263677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263678 : Forces 13 101 13 [1,4,0,0,2,11,7,8,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step263679 : Forces 13 101 13 [1,4,12,0,2,11,7,8,0,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263680 : Forces 13 101 13 [1,4,0,12,2,11,7,8,0,10,6,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step263681 : Forces 13 101 13 [1,4,0,0,2,11,7,8,12,10,6,3] [] Required := by
  refine collision 4 8 8 11 28 ?_
  decide +kernel

theorem step175644 : Forces 13 101 12 [1,4,0,0,2,11,7,8,0,10,6,3] [] Required := by
  refine splitGap ?_ step263678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263679⟩, step263680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175645 : Forces 13 101 12 [1,4,0,0,2,0,7,8,11,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step109011 : Forces 13 101 11 [1,4,0,0,2,0,7,8,0,10,6,3] [] Required := by
  refine splitGap ?_ step175641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175642⟩, step175643⟩, True.intro⟩, step175644⟩, True.intro⟩, True.intro⟩, step175645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56943 : Forces 13 101 10 [1,4,0,0,2,0,7,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step109006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109007⟩, step109008⟩, True.intro⟩, step109009⟩, True.intro⟩, True.intro⟩, step109010⟩, step109011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25879 : Forces 13 101 9 [1,4,0,0,2,0,7,8,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56943
  decide +kernel

theorem step109012 : Forces 13 101 11 [1,4,0,0,2,0,7,0,8,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175646 : Forces 13 101 12 [1,4,10,0,2,0,7,0,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175647 : Forces 13 101 12 [1,4,10,11,2,0,7,0,8,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step263682 : Forces 13 101 13 [1,4,10,0,2,11,7,0,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step263683 : Forces 13 101 13 [1,4,10,12,2,11,7,0,8,0,6,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step263684 : Forces 13 101 13 [1,4,10,0,2,11,7,12,8,0,6,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step263685 : Forces 13 101 13 [1,4,10,0,2,11,7,0,8,12,6,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step175648 : Forces 13 101 12 [1,4,10,0,2,11,7,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step263682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263684⟩, True.intro⟩, step263685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263686 : Forces 13 101 13 [1,4,10,0,2,0,7,11,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263687 : Forces 13 101 13 [1,4,10,12,2,0,7,11,8,0,6,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step263688 : Forces 13 101 13 [1,4,10,0,2,12,7,11,8,0,6,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step263689 : Forces 13 101 13 [1,4,10,0,2,0,7,11,8,12,6,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step175649 : Forces 13 101 12 [1,4,10,0,2,0,7,11,8,0,6,3] [] Required := by
  refine splitGap ?_ step263686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263687⟩, True.intro⟩, step263688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263690 : Forces 13 101 13 [1,4,10,0,2,0,7,0,8,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step263691 : Forces 13 101 13 [1,4,10,12,2,0,7,0,8,11,6,3] [] Required := by
  refine collision 1 5 8 12 28 ?_
  decide +kernel

theorem step263692 : Forces 13 101 13 [1,4,10,0,2,12,7,0,8,11,6,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step263693 : Forces 13 101 13 [1,4,10,0,2,0,7,12,8,11,6,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step175650 : Forces 13 101 12 [1,4,10,0,2,0,7,0,8,11,6,3] [] Required := by
  refine splitGap ?_ step263690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263691⟩, True.intro⟩, step263692⟩, True.intro⟩, step263693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109013 : Forces 13 101 11 [1,4,10,0,2,0,7,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step175646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175647⟩, True.intro⟩, step175648⟩, True.intro⟩, step175649⟩, True.intro⟩, step175650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175651 : Forces 13 101 12 [1,4,0,10,2,0,7,0,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step175652 : Forces 13 101 12 [1,4,11,10,2,0,7,0,8,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step175653 : Forces 13 101 12 [1,4,0,10,2,11,7,0,8,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x64c524a928388418420a2c518828c2),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step353826 : Forces 13 101 14 [1,4,0,10,2,0,7,11,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step353827 : Forces 13 101 14 [1,4,13,10,2,0,7,11,8,0,6,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step353828 : Forces 13 101 14 [1,4,0,10,2,13,7,11,8,0,6,3] [] Required := by
  refine priced 84 [(3,p 0xc98a48c520628e34518828c2),(2,p 0xc98a48c520528e2c518828c2),(4,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step353829 : Forces 13 101 14 [1,4,0,10,2,0,7,11,8,13,6,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step263694 : Forces 13 101 13 [1,4,0,10,2,0,7,11,8,0,6,3] [] Required := by
  refine splitGap ?_ step353826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353827⟩, True.intro⟩, True.intro⟩, step353828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175654 : Forces 13 101 12 [1,4,0,10,2,0,7,11,8,0,6,3] [] Required := by
  refine advance 3 5 ?_ step263694
  decide +kernel

theorem step353830 : Forces 13 101 14 [1,4,0,10,2,0,7,0,8,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step353831 : Forces 13 101 14 [1,4,13,10,2,0,7,0,8,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step353832 : Forces 13 101 14 [1,4,0,10,2,13,7,0,8,11,6,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step353833 : Forces 13 101 14 [1,4,0,10,2,0,7,13,8,11,6,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step263695 : Forces 13 101 13 [1,4,0,10,2,0,7,0,8,11,6,3] [] Required := by
  refine splitGap ?_ step353830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353831⟩, True.intro⟩, True.intro⟩, step353832⟩, True.intro⟩, step353833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175655 : Forces 13 101 12 [1,4,0,10,2,0,7,0,8,11,6,3] [] Required := by
  refine advance 3 5 ?_ step263695
  decide +kernel

theorem step109014 : Forces 13 101 11 [1,4,0,10,2,0,7,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step175651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175652⟩, True.intro⟩, True.intro⟩, step175653⟩, True.intro⟩, step175654⟩, True.intro⟩, step175655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175656 : Forces 13 101 12 [1,4,0,0,2,10,7,0,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step353834 : Forces 13 101 14 [1,4,11,0,2,10,7,0,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step353835 : Forces 13 101 14 [1,4,11,13,2,10,7,0,8,0,6,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step406280 : Forces 13 101 15 [1,4,11,0,2,10,7,13,8,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406281 : Forces 13 101 15 [1,4,11,14,2,10,7,13,8,0,6,3] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step406282 : Forces 13 101 15 [1,4,11,0,2,10,7,13,8,14,6,3] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step353836 : Forces 13 101 14 [1,4,11,0,2,10,7,13,8,0,6,3] [] Required := by
  refine splitGap ?_ step406280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353837 : Forces 13 101 14 [1,4,11,0,2,10,7,0,8,13,6,3] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step263696 : Forces 13 101 13 [1,4,11,0,2,10,7,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step353834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353836⟩, True.intro⟩, step353837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175657 : Forces 13 101 12 [1,4,11,0,2,10,7,0,8,0,6,3] [] Required := by
  refine advance 4 6 ?_ step263696
  decide +kernel

theorem step406283 : Forces 13 101 15 [1,4,0,11,2,10,7,0,8,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406284 : Forces 13 101 15 [1,4,14,11,2,10,7,0,8,0,6,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step406285 : Forces 13 101 15 [1,4,0,11,2,10,7,14,8,0,6,3] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520528e3c618830c2)] ?_
  decide +kernel

theorem step406286 : Forces 13 101 15 [1,4,0,11,2,10,7,0,8,14,6,3] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step353838 : Forces 13 101 14 [1,4,0,11,2,10,7,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step406283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406285⟩, True.intro⟩, step406286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263697 : Forces 13 101 13 [1,4,0,11,2,10,7,0,8,0,6,3] [] Required := by
  refine advance 3 5 ?_ step353838
  decide +kernel

theorem step175658 : Forces 13 101 12 [1,4,0,11,2,10,7,0,8,0,6,3] [] Required := by
  refine advance 4 6 ?_ step263697
  decide +kernel

theorem step175659 : Forces 13 101 12 [1,4,0,0,2,10,7,11,8,0,6,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step175660 : Forces 13 101 12 [1,4,0,0,2,10,7,0,8,11,6,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step109015 : Forces 13 101 11 [1,4,0,0,2,10,7,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step175656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175657⟩, step175658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175659⟩, True.intro⟩, step175660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175661 : Forces 13 101 12 [1,4,0,0,2,0,7,10,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step263698 : Forces 13 101 13 [1,4,11,0,2,0,7,10,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263699 : Forces 13 101 13 [1,4,11,12,2,0,7,10,8,0,6,3] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step353839 : Forces 13 101 14 [1,4,11,0,2,12,7,10,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step353840 : Forces 13 101 14 [1,4,11,13,2,12,7,10,8,0,6,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step353841 : Forces 13 101 14 [1,4,11,0,2,12,7,10,8,13,6,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step263700 : Forces 13 101 13 [1,4,11,0,2,12,7,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step353839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263701 : Forces 13 101 13 [1,4,11,0,2,0,7,10,8,12,6,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step175662 : Forces 13 101 12 [1,4,11,0,2,0,7,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step263698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263699⟩, True.intro⟩, step263700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263702 : Forces 13 101 13 [1,4,0,11,2,0,7,10,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step263703 : Forces 13 101 13 [1,4,12,11,2,0,7,10,8,0,6,3] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step263704 : Forces 13 101 13 [1,4,0,11,2,12,7,10,8,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step263705 : Forces 13 101 13 [1,4,0,11,2,0,7,10,8,12,6,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step175663 : Forces 13 101 12 [1,4,0,11,2,0,7,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step263702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263703⟩, True.intro⟩, True.intro⟩, step263704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175664 : Forces 13 101 12 [1,4,0,0,2,11,7,10,8,0,6,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step175665 : Forces 13 101 12 [1,4,0,0,2,0,7,10,8,11,6,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step109016 : Forces 13 101 11 [1,4,0,0,2,0,7,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step175661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175662⟩, step175663⟩, True.intro⟩, step175664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175666 : Forces 13 101 12 [1,4,0,0,2,0,7,0,8,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175667 : Forces 13 101 12 [1,4,11,0,2,0,7,0,8,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step263706 : Forces 13 101 13 [1,4,0,11,2,0,7,0,8,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step263707 : Forces 13 101 13 [1,4,12,11,2,0,7,0,8,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263708 : Forces 13 101 13 [1,4,0,11,2,12,7,0,8,10,6,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step263709 : Forces 13 101 13 [1,4,0,11,2,0,7,12,8,10,6,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step175668 : Forces 13 101 12 [1,4,0,11,2,0,7,0,8,10,6,3] [] Required := by
  refine splitGap ?_ step263706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263707⟩, True.intro⟩, True.intro⟩, step263708⟩, True.intro⟩, step263709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175669 : Forces 13 101 12 [1,4,0,0,2,11,7,0,8,10,6,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step175670 : Forces 13 101 12 [1,4,0,0,2,0,7,11,8,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step109017 : Forces 13 101 11 [1,4,0,0,2,0,7,0,8,10,6,3] [] Required := by
  refine splitGap ?_ step175666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175667⟩, step175668⟩, True.intro⟩, step175669⟩, True.intro⟩, step175670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56944 : Forces 13 101 10 [1,4,0,0,2,0,7,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step109012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109013⟩, step109014⟩, True.intro⟩, step109015⟩, True.intro⟩, step109016⟩, True.intro⟩, step109017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25880 : Forces 13 101 9 [1,4,0,0,2,0,7,0,8,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56944
  decide +kernel

theorem step109018 : Forces 13 101 11 [1,4,0,0,2,0,7,0,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109019 : Forces 13 101 11 [1,4,10,0,2,0,7,0,0,8,6,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step175671 : Forces 13 101 12 [1,4,0,10,2,0,7,0,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step175672 : Forces 13 101 12 [1,4,11,10,2,0,7,0,0,8,6,3] [] Required := by
  refine priced 10 [(1,p 0x653250722398a),(1,p 0x553250722398a)] ?_
  decide +kernel

theorem step175673 : Forces 13 101 12 [1,4,0,10,2,11,7,0,0,8,6,3] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step353842 : Forces 13 101 14 [1,4,0,10,2,0,7,11,0,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353843 : Forces 13 101 14 [1,4,13,10,2,0,7,11,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step444849 : Forces 13 101 17 [1,4,0,10,2,13,7,11,0,8,6,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444850 : Forces 13 101 17 [1,4,16,10,2,13,7,11,0,8,6,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step444851 : Forces 13 101 17 [1,4,0,10,2,13,7,11,16,8,6,3] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step433108 : Forces 13 101 16 [1,4,0,10,2,13,7,11,0,8,6,3] [] Required := by
  refine splitGap ?_ step444849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406287 : Forces 13 101 15 [1,4,0,10,2,13,7,11,0,8,6,3] [] Required := by
  refine advance 4 6 ?_ step433108
  decide +kernel

theorem step353844 : Forces 13 101 14 [1,4,0,10,2,13,7,11,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step406287
  decide +kernel

theorem step433109 : Forces 13 101 16 [1,4,0,10,2,0,7,11,13,8,6,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step433110 : Forces 13 101 16 [1,4,15,10,2,0,7,11,13,8,6,3] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step433111 : Forces 13 101 16 [1,4,0,10,2,15,7,11,13,8,6,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step406288 : Forces 13 101 15 [1,4,0,10,2,0,7,11,13,8,6,3] [] Required := by
  refine splitGap ?_ step433109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433110⟩, True.intro⟩, True.intro⟩, step433111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353845 : Forces 13 101 14 [1,4,0,10,2,0,7,11,13,8,6,3] [] Required := by
  refine advance 9 11 ?_ step406288
  decide +kernel

theorem step263710 : Forces 13 101 13 [1,4,0,10,2,0,7,11,0,8,6,3] [] Required := by
  refine splitGap ?_ step353842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353843⟩, True.intro⟩, True.intro⟩, step353844⟩, True.intro⟩, True.intro⟩, step353845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175674 : Forces 13 101 12 [1,4,0,10,2,0,7,11,0,8,6,3] [] Required := by
  refine advance 3 5 ?_ step263710
  decide +kernel

theorem step353846 : Forces 13 101 14 [1,4,0,10,2,0,7,0,11,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step353847 : Forces 13 101 14 [1,4,13,10,2,0,7,0,11,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step353848 : Forces 13 101 14 [1,4,0,10,2,13,7,0,11,8,6,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step433112 : Forces 13 101 16 [1,4,0,10,2,0,7,13,11,8,6,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step433113 : Forces 13 101 16 [1,4,15,10,2,0,7,13,11,8,6,3] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step433114 : Forces 13 101 16 [1,4,0,10,2,15,7,13,11,8,6,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step406289 : Forces 13 101 15 [1,4,0,10,2,0,7,13,11,8,6,3] [] Required := by
  refine splitGap ?_ step433112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433113⟩, True.intro⟩, True.intro⟩, step433114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353849 : Forces 13 101 14 [1,4,0,10,2,0,7,13,11,8,6,3] [] Required := by
  refine advance 9 11 ?_ step406289
  decide +kernel

theorem step263711 : Forces 13 101 13 [1,4,0,10,2,0,7,0,11,8,6,3] [] Required := by
  refine splitGap ?_ step353846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353847⟩, True.intro⟩, True.intro⟩, step353848⟩, True.intro⟩, step353849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175675 : Forces 13 101 12 [1,4,0,10,2,0,7,0,11,8,6,3] [] Required := by
  refine advance 3 5 ?_ step263711
  decide +kernel

theorem step109020 : Forces 13 101 11 [1,4,0,10,2,0,7,0,0,8,6,3] [] Required := by
  refine splitGap ?_ step175671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175672⟩, True.intro⟩, True.intro⟩, step175673⟩, True.intro⟩, step175674⟩, step175675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109021 : Forces 13 101 11 [1,4,0,0,2,10,7,0,0,8,6,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step109022 : Forces 13 101 11 [1,4,0,0,2,0,7,10,0,8,6,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step175676 : Forces 13 101 12 [1,4,0,0,2,0,7,0,10,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step263712 : Forces 13 101 13 [1,4,11,0,2,0,7,0,10,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step263713 : Forces 13 101 13 [1,4,11,12,2,0,7,0,10,8,6,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step263714 : Forces 13 101 13 [1,4,11,0,2,12,7,0,10,8,6,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step263715 : Forces 13 101 13 [1,4,11,0,2,0,7,12,10,8,6,3] [] Required := by
  refine priced 2 [(1,p 0x3463142908)] ?_
  decide +kernel

theorem step175677 : Forces 13 101 12 [1,4,11,0,2,0,7,0,10,8,6,3] [] Required := by
  refine splitGap ?_ step263712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263713⟩, True.intro⟩, step263714⟩, True.intro⟩, step263715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263716 : Forces 13 101 13 [1,4,0,11,2,0,7,0,10,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step263717 : Forces 13 101 13 [1,4,12,11,2,0,7,0,10,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step263718 : Forces 13 101 13 [1,4,0,11,2,12,7,0,10,8,6,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step263719 : Forces 13 101 13 [1,4,0,11,2,0,7,12,10,8,6,3] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step175678 : Forces 13 101 12 [1,4,0,11,2,0,7,0,10,8,6,3] [] Required := by
  refine splitGap ?_ step263716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263717⟩, True.intro⟩, True.intro⟩, step263718⟩, True.intro⟩, step263719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175679 : Forces 13 101 12 [1,4,0,0,2,11,7,0,10,8,6,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step175680 : Forces 13 101 12 [1,4,0,0,2,0,7,11,10,8,6,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step109023 : Forces 13 101 11 [1,4,0,0,2,0,7,0,10,8,6,3] [] Required := by
  refine splitGap ?_ step175676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175677⟩, step175678⟩, True.intro⟩, step175679⟩, True.intro⟩, step175680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56945 : Forces 13 101 10 [1,4,0,0,2,0,7,0,0,8,6,3] [] Required := by
  refine splitGap ?_ step109018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109019⟩, step109020⟩, True.intro⟩, step109021⟩, True.intro⟩, step109022⟩, step109023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25881 : Forces 13 101 9 [1,4,0,0,2,0,7,0,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step56945
  decide +kernel

theorem step11709 : Forces 13 101 8 [1,4,0,0,2,0,7,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step25875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25876⟩, step25877⟩, True.intro⟩, step25878⟩, True.intro⟩, step25879⟩, step25880⟩, step25881⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
