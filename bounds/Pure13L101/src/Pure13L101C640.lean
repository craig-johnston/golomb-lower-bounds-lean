import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30470 : Forces 13 101 9 [1,0,4,0,0,7,0,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step118865 : Forces 13 101 11 [1,8,4,0,0,7,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step118866 : Forces 13 101 11 [1,8,4,10,0,7,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x3262924d11ce61a2948),(5000,p 0x44739c294a)] ?_
  decide +kernel

theorem step188930 : Forces 13 101 12 [1,8,4,0,10,7,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188931 : Forces 13 101 12 [1,8,4,11,10,7,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step410362 : Forces 13 101 15 [1,8,4,0,10,7,11,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410363 : Forces 13 101 15 [1,8,4,14,10,7,11,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step434966 : Forces 13 101 16 [1,8,4,0,10,7,11,14,6,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434967 : Forces 13 101 16 [1,8,4,15,10,7,11,14,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step434968 : Forces 13 101 16 [1,8,4,0,10,7,11,14,6,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step410364 : Forces 13 101 15 [1,8,4,0,10,7,11,14,6,0,2,3] [] Required := by
  refine splitGap ?_ step434966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410365 : Forces 13 101 15 [1,8,4,0,10,7,11,0,6,14,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x4c841c58841842082102),(2857,p 0x94202108)] ?_
  decide +kernel

theorem step361635 : Forces 13 101 14 [1,8,4,0,10,7,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step410362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410364⟩, True.intro⟩, step410365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276422 : Forces 13 101 13 [1,8,4,0,10,7,11,0,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361635
  decide +kernel

theorem step188932 : Forces 13 101 12 [1,8,4,0,10,7,11,0,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276422
  decide +kernel

theorem step188933 : Forces 13 101 12 [1,8,4,0,10,7,0,11,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step188934 : Forces 13 101 12 [1,8,4,0,10,7,0,0,6,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118867 : Forces 13 101 11 [1,8,4,0,10,7,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step188930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188931⟩, True.intro⟩, True.intro⟩, step188932⟩, step188933⟩, True.intro⟩, step188934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188935 : Forces 13 101 12 [1,8,4,0,0,7,10,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step188936 : Forces 13 101 12 [1,8,4,11,0,7,10,0,6,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c3c62902946),(1666,p 0x4210)] ?_
  decide +kernel

theorem step410366 : Forces 13 101 15 [1,8,4,0,11,7,10,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410367 : Forces 13 101 15 [1,8,4,14,11,7,10,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step434969 : Forces 13 101 16 [1,8,4,0,11,7,10,14,6,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434970 : Forces 13 101 16 [1,8,4,15,11,7,10,14,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step434971 : Forces 13 101 16 [1,8,4,0,11,7,10,14,6,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step410368 : Forces 13 101 15 [1,8,4,0,11,7,10,14,6,0,2,3] [] Required := by
  refine splitGap ?_ step434969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410369 : Forces 13 101 15 [1,8,4,0,11,7,10,0,6,14,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x4c841c58841842082102),(2857,p 0x94202108)] ?_
  decide +kernel

theorem step361636 : Forces 13 101 14 [1,8,4,0,11,7,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step410366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410368⟩, True.intro⟩, step410369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276423 : Forces 13 101 13 [1,8,4,0,11,7,10,0,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361636
  decide +kernel

theorem step188937 : Forces 13 101 12 [1,8,4,0,11,7,10,0,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276423
  decide +kernel

theorem step188938 : Forces 13 101 12 [1,8,4,0,0,7,10,11,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step188939 : Forces 13 101 12 [1,8,4,0,0,7,10,0,6,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118868 : Forces 13 101 11 [1,8,4,0,0,7,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step188935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188936⟩, step188937⟩, True.intro⟩, True.intro⟩, step188938⟩, True.intro⟩, step188939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188940 : Forces 13 101 12 [1,8,4,0,0,7,0,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step188941 : Forces 13 101 12 [1,8,4,11,0,7,0,10,6,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step410370 : Forces 13 101 15 [1,8,4,0,11,7,0,10,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step410371 : Forces 13 101 15 [1,8,4,14,11,7,0,10,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step434972 : Forces 13 101 16 [1,8,4,0,11,7,14,10,6,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434973 : Forces 13 101 16 [1,8,4,15,11,7,14,10,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step434974 : Forces 13 101 16 [1,8,4,0,11,7,14,10,6,15,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step410372 : Forces 13 101 15 [1,8,4,0,11,7,14,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step434972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410373 : Forces 13 101 15 [1,8,4,0,11,7,0,10,6,14,2,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step361637 : Forces 13 101 14 [1,8,4,0,11,7,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step410370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410371⟩, True.intro⟩, True.intro⟩, step410372⟩, True.intro⟩, True.intro⟩, step410373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276424 : Forces 13 101 13 [1,8,4,0,11,7,0,10,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361637
  decide +kernel

theorem step188942 : Forces 13 101 12 [1,8,4,0,11,7,0,10,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276424
  decide +kernel

theorem step410374 : Forces 13 101 15 [1,8,4,0,0,7,11,10,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step410375 : Forces 13 101 15 [1,8,4,14,0,7,11,10,6,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step410376 : Forces 13 101 15 [1,8,4,0,14,7,11,10,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step410377 : Forces 13 101 15 [1,8,4,0,0,7,11,10,6,14,2,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step361638 : Forces 13 101 14 [1,8,4,0,0,7,11,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step410374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410375⟩, step410376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276425 : Forces 13 101 13 [1,8,4,0,0,7,11,10,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361638
  decide +kernel

theorem step188943 : Forces 13 101 12 [1,8,4,0,0,7,11,10,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276425
  decide +kernel

theorem step188944 : Forces 13 101 12 [1,8,4,0,0,7,0,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step118869 : Forces 13 101 11 [1,8,4,0,0,7,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step188940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188941⟩, step188942⟩, True.intro⟩, step188943⟩, True.intro⟩, True.intro⟩, step188944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118870 : Forces 13 101 11 [1,8,4,0,0,7,0,0,6,10,2,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step64547 : Forces 13 101 10 [1,8,4,0,0,7,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step118865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118866⟩, step118867⟩, True.intro⟩, step118868⟩, step118869⟩, True.intro⟩, step118870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30471 : Forces 13 101 9 [1,8,4,0,0,7,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64547
  decide +kernel

theorem step30472 : Forces 13 101 9 [1,0,4,8,0,7,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x32629255324e61e314818a3122082),(263,p 0x3262924d324e61e314818a3122082),(264,p 0x3262924d320e61e314818a3122082),(263,p 0x3262924d320e61a314818a3122082),(263,p 0x19314926990730d18a4122082),(263,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step64548 : Forces 13 101 10 [1,0,4,0,8,7,0,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step188945 : Forces 13 101 12 [1,9,4,0,8,7,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188946 : Forces 13 101 12 [1,9,4,11,8,7,0,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step276426 : Forces 13 101 13 [1,9,4,0,8,7,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276427 : Forces 13 101 13 [1,9,4,12,8,7,11,0,6,0,2,3] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step276428 : Forces 13 101 13 [1,9,4,0,8,7,11,12,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step276429 : Forces 13 101 13 [1,9,4,0,8,7,11,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step188947 : Forces 13 101 12 [1,9,4,0,8,7,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step276426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276428⟩, True.intro⟩, step276429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276430 : Forces 13 101 13 [1,9,4,0,8,7,0,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276431 : Forces 13 101 13 [1,9,4,12,8,7,0,11,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445522 : Forces 13 101 17 [1,9,4,0,8,7,12,11,6,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445523 : Forces 13 101 17 [1,9,4,16,8,7,12,11,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step445524 : Forces 13 101 17 [1,9,4,0,8,7,12,11,6,16,2,3] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step434975 : Forces 13 101 16 [1,9,4,0,8,7,12,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step445522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410378 : Forces 13 101 15 [1,9,4,0,8,7,12,11,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step434975
  decide +kernel

theorem step361639 : Forces 13 101 14 [1,9,4,0,8,7,12,11,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410378
  decide +kernel

theorem step276432 : Forces 13 101 13 [1,9,4,0,8,7,12,11,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step361639
  decide +kernel

theorem step276433 : Forces 13 101 13 [1,9,4,0,8,7,0,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step188948 : Forces 13 101 12 [1,9,4,0,8,7,0,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step276430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276431⟩, True.intro⟩, True.intro⟩, step276432⟩, True.intro⟩, True.intro⟩, step276433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188949 : Forces 13 101 12 [1,9,4,0,8,7,0,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118871 : Forces 13 101 11 [1,9,4,0,8,7,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step188945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188946⟩, True.intro⟩, True.intro⟩, step188947⟩, step188948⟩, True.intro⟩, step188949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64549 : Forces 13 101 10 [1,9,4,0,8,7,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118871
  decide +kernel

theorem step64550 : Forces 13 101 10 [1,0,4,9,8,7,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step118872 : Forces 13 101 11 [1,0,4,0,8,7,9,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118873 : Forces 13 101 11 [1,10,4,0,8,7,9,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118874 : Forces 13 101 11 [1,0,4,10,8,7,9,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step118875 : Forces 13 101 11 [1,0,4,0,8,7,9,10,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step118876 : Forces 13 101 11 [1,0,4,0,8,7,9,0,6,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step64551 : Forces 13 101 10 [1,0,4,0,8,7,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step118872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118873⟩, True.intro⟩, step118874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118875⟩, True.intro⟩, step118876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64552 : Forces 13 101 10 [1,0,4,0,8,7,0,9,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step64553 : Forces 13 101 10 [1,0,4,0,8,7,0,0,6,9,2,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step30473 : Forces 13 101 9 [1,0,4,0,8,7,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step64548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64549⟩, True.intro⟩, step64550⟩, True.intro⟩, True.intro⟩, step64551⟩, step64552⟩, True.intro⟩, step64553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64554 : Forces 13 101 10 [1,0,4,0,0,7,8,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step188950 : Forces 13 101 12 [1,9,4,0,0,7,8,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step188951 : Forces 13 101 12 [1,9,4,11,0,7,8,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step276434 : Forces 13 101 13 [1,9,4,0,11,7,8,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276435 : Forces 13 101 13 [1,9,4,12,11,7,8,0,6,0,2,3] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step276436 : Forces 13 101 13 [1,9,4,0,11,7,8,12,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step276437 : Forces 13 101 13 [1,9,4,0,11,7,8,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step188952 : Forces 13 101 12 [1,9,4,0,11,7,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step276434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276436⟩, True.intro⟩, step276437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276438 : Forces 13 101 13 [1,9,4,0,0,7,8,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step276439 : Forces 13 101 13 [1,9,4,12,0,7,8,11,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step276440 : Forces 13 101 13 [1,9,4,0,12,7,8,11,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step276441 : Forces 13 101 13 [1,9,4,0,0,7,8,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step188953 : Forces 13 101 12 [1,9,4,0,0,7,8,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step276438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276439⟩, step276440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188954 : Forces 13 101 12 [1,9,4,0,0,7,8,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118877 : Forces 13 101 11 [1,9,4,0,0,7,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step188950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188951⟩, step188952⟩, True.intro⟩, True.intro⟩, step188953⟩, True.intro⟩, step188954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64555 : Forces 13 101 10 [1,9,4,0,0,7,8,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118877
  decide +kernel

theorem step64556 : Forces 13 101 10 [1,0,4,9,0,7,8,0,6,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step118878 : Forces 13 101 11 [1,0,4,0,9,7,8,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118879 : Forces 13 101 11 [1,10,4,0,9,7,8,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step118880 : Forces 13 101 11 [1,0,4,10,9,7,8,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step118881 : Forces 13 101 11 [1,0,4,0,9,7,8,10,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step118882 : Forces 13 101 11 [1,0,4,0,9,7,8,0,6,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64557 : Forces 13 101 10 [1,0,4,0,9,7,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step118878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118879⟩, True.intro⟩, step118880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118881⟩, True.intro⟩, step118882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64558 : Forces 13 101 10 [1,0,4,0,0,7,8,9,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step64559 : Forces 13 101 10 [1,0,4,0,0,7,8,0,6,9,2,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step30474 : Forces 13 101 9 [1,0,4,0,0,7,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step64554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64555⟩, True.intro⟩, step64556⟩, step64557⟩, True.intro⟩, True.intro⟩, step64558⟩, True.intro⟩, step64559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64560 : Forces 13 101 10 [1,0,4,0,0,7,0,8,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step64561 : Forces 13 101 10 [1,9,4,0,0,7,0,8,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step64562 : Forces 13 101 10 [1,0,4,9,0,7,0,8,6,0,2,3] [] Required := by
  refine priced 10001 [(345,p 0x19314918a41324e622314818a3162882),(862,p 0x19314916a41324e61e314818a3122082),(345,p 0x2239cc14a50e1882),(172,p 0x39ce14a50e1882)] ?_
  decide +kernel

theorem step118883 : Forces 13 101 11 [1,0,4,0,9,7,0,8,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step118884 : Forces 13 101 11 [1,10,4,0,9,7,0,8,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step118885 : Forces 13 101 11 [1,0,4,10,9,7,0,8,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step188955 : Forces 13 101 12 [1,0,4,0,9,7,10,8,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188956 : Forces 13 101 12 [1,11,4,0,9,7,10,8,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step188957 : Forces 13 101 12 [1,0,4,11,9,7,10,8,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step188958 : Forces 13 101 12 [1,0,4,0,9,7,10,8,6,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step118886 : Forces 13 101 11 [1,0,4,0,9,7,10,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step188955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188956⟩, True.intro⟩, step188957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118887 : Forces 13 101 11 [1,0,4,0,9,7,0,8,6,10,2,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step64563 : Forces 13 101 10 [1,0,4,0,9,7,0,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step118883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118884⟩, True.intro⟩, step118885⟩, True.intro⟩, True.intro⟩, step118886⟩, True.intro⟩, True.intro⟩, step118887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118888 : Forces 13 101 11 [1,0,4,0,0,7,9,8,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step118889 : Forces 13 101 11 [1,10,4,0,0,7,9,8,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step118890 : Forces 13 101 11 [1,0,4,10,0,7,9,8,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step118891 : Forces 13 101 11 [1,0,4,0,10,7,9,8,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step118892 : Forces 13 101 11 [1,0,4,0,0,7,9,8,6,10,2,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step64564 : Forces 13 101 10 [1,0,4,0,0,7,9,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step118888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118889⟩, True.intro⟩, step118890⟩, step118891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64565 : Forces 13 101 10 [1,0,4,0,0,7,0,8,6,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step30475 : Forces 13 101 9 [1,0,4,0,0,7,0,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step64560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64561⟩, True.intro⟩, step64562⟩, step64563⟩, True.intro⟩, step64564⟩, True.intro⟩, True.intro⟩, step64565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30476 : Forces 13 101 9 [1,0,4,0,0,7,0,0,6,8,2,3] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step13985 : Forces 13 101 8 [1,0,4,0,0,7,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step30470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30471⟩, True.intro⟩, step30472⟩, step30473⟩, True.intro⟩, step30474⟩, step30475⟩, True.intro⟩, step30476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30477 : Forces 13 101 9 [1,0,4,0,0,0,7,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step118893 : Forces 13 101 11 [1,8,4,0,0,0,7,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step118894 : Forces 13 101 11 [1,8,4,10,0,0,7,0,6,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step188959 : Forces 13 101 12 [1,8,4,0,10,0,7,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188960 : Forces 13 101 12 [1,8,4,11,10,0,7,0,6,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step410379 : Forces 13 101 15 [1,8,4,0,10,11,7,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410380 : Forces 13 101 15 [1,8,4,14,10,11,7,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step410381 : Forces 13 101 15 [1,8,4,0,10,11,7,14,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step410382 : Forces 13 101 15 [1,8,4,0,10,11,7,0,6,14,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c58a41842082102),(2,p 0x132107122106)] ?_
  decide +kernel

theorem step361640 : Forces 13 101 14 [1,8,4,0,10,11,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step410379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410381⟩, True.intro⟩, step410382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276442 : Forces 13 101 13 [1,8,4,0,10,11,7,0,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361640
  decide +kernel

theorem step188961 : Forces 13 101 12 [1,8,4,0,10,11,7,0,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276442
  decide +kernel

theorem step410383 : Forces 13 101 15 [1,8,4,0,10,0,7,11,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410384 : Forces 13 101 15 [1,8,4,14,10,0,7,11,6,0,2,3] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step410385 : Forces 13 101 15 [1,8,4,0,10,14,7,11,6,0,2,3] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step410386 : Forces 13 101 15 [1,8,4,0,10,0,7,11,6,14,2,3] [] Required := by
  refine priced 10000 [(714,p 0x44831458a41852082902),(1429,p 0xf1cc5162106)] ?_
  decide +kernel

theorem step361641 : Forces 13 101 14 [1,8,4,0,10,0,7,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step410383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410384⟩, True.intro⟩, step410385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276443 : Forces 13 101 13 [1,8,4,0,10,0,7,11,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361641
  decide +kernel

theorem step188962 : Forces 13 101 12 [1,8,4,0,10,0,7,11,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276443
  decide +kernel

theorem step188963 : Forces 13 101 12 [1,8,4,0,10,0,7,0,6,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118895 : Forces 13 101 11 [1,8,4,0,10,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step188959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188960⟩, True.intro⟩, step188961⟩, True.intro⟩, step188962⟩, True.intro⟩, step188963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188964 : Forces 13 101 12 [1,8,4,0,0,10,7,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step188965 : Forces 13 101 12 [1,8,4,11,0,10,7,0,6,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c3c62902946),(1666,p 0x4210)] ?_
  decide +kernel

theorem step410387 : Forces 13 101 15 [1,8,4,0,11,10,7,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410388 : Forces 13 101 15 [1,8,4,14,11,10,7,0,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step410389 : Forces 13 101 15 [1,8,4,0,11,10,7,14,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step410390 : Forces 13 101 15 [1,8,4,0,11,10,7,0,6,14,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c58a41842082102),(2,p 0x132107122106)] ?_
  decide +kernel

theorem step361642 : Forces 13 101 14 [1,8,4,0,11,10,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step410387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410389⟩, True.intro⟩, step410390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276444 : Forces 13 101 13 [1,8,4,0,11,10,7,0,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361642
  decide +kernel

theorem step188966 : Forces 13 101 12 [1,8,4,0,11,10,7,0,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276444
  decide +kernel

theorem step188967 : Forces 13 101 12 [1,8,4,0,0,10,7,11,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step188968 : Forces 13 101 12 [1,8,4,0,0,10,7,0,6,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118896 : Forces 13 101 11 [1,8,4,0,0,10,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step188964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188965⟩, step188966⟩, True.intro⟩, True.intro⟩, step188967⟩, True.intro⟩, step188968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188969 : Forces 13 101 12 [1,8,4,0,0,0,7,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step188970 : Forces 13 101 12 [1,8,4,11,0,0,7,10,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step410391 : Forces 13 101 15 [1,8,4,0,11,0,7,10,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410392 : Forces 13 101 15 [1,8,4,14,11,0,7,10,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x19314922398a)] ?_
  decide +kernel

theorem step434976 : Forces 13 101 16 [1,8,4,0,11,14,7,10,6,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450582 : Forces 13 101 19 [1,8,4,15,11,14,7,10,6,0,2,3] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450583 : Forces 13 101 19 [1,8,4,15,11,14,7,10,6,18,2,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step449503 : Forces 13 101 18 [1,8,4,15,11,14,7,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step450582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445525 : Forces 13 101 17 [1,8,4,15,11,14,7,10,6,0,2,3] [] Required := by
  refine advance 6 8 ?_ step449503
  decide +kernel

theorem step434977 : Forces 13 101 16 [1,8,4,15,11,14,7,10,6,0,2,3] [] Required := by
  refine advance 7 9 ?_ step445525
  decide +kernel

theorem step434978 : Forces 13 101 16 [1,8,4,0,11,14,7,10,6,15,2,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step410393 : Forces 13 101 15 [1,8,4,0,11,14,7,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step434976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410394 : Forces 13 101 15 [1,8,4,0,11,0,7,10,6,14,2,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step361643 : Forces 13 101 14 [1,8,4,0,11,0,7,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step410391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410392⟩, True.intro⟩, step410393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276445 : Forces 13 101 13 [1,8,4,0,11,0,7,10,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361643
  decide +kernel

theorem step188971 : Forces 13 101 12 [1,8,4,0,11,0,7,10,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276445
  decide +kernel

theorem step188972 : Forces 13 101 12 [1,8,4,0,0,11,7,10,6,0,2,3] [] Required := by
  refine priced 2 [(1,p 0xb5285922106),(1,p 0x294a)] ?_
  decide +kernel

theorem step188973 : Forces 13 101 12 [1,8,4,0,0,0,7,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step118897 : Forces 13 101 11 [1,8,4,0,0,0,7,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step188969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188970⟩, step188971⟩, step188972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118898 : Forces 13 101 11 [1,8,4,0,0,0,7,0,6,10,2,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step64566 : Forces 13 101 10 [1,8,4,0,0,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step118893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118894⟩, step118895⟩, step118896⟩, True.intro⟩, step118897⟩, True.intro⟩, step118898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30478 : Forces 13 101 9 [1,8,4,0,0,0,7,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64566
  decide +kernel

theorem step30479 : Forces 13 101 9 [1,0,4,8,0,0,7,0,6,0,2,3] [] Required := by
  refine priced 10002 [(98,p 0x32629264b41c9a239481ca3162882),(98,p 0x32629264a41c9a239481ca3162882),(98,p 0x32629264a41c9a2394818a3162882),(294,p 0x3262924c941c99e314818a3122082),(294,p 0x3262924c941c89e314814a3122082),(687,p 0x325a924c941c89a294814a3122082)] ?_
  decide +kernel

theorem step64567 : Forces 13 101 10 [1,0,4,0,8,0,7,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step188974 : Forces 13 101 12 [1,9,4,0,8,0,7,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188975 : Forces 13 101 12 [1,9,4,11,8,0,7,0,6,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0x32629264b41c99262873103986),(345,p 0x193149264a0e4c73143188),(689,p 0xc98a493250722398a)] ?_
  decide +kernel

theorem step276446 : Forces 13 101 13 [1,9,4,0,8,11,7,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276447 : Forces 13 101 13 [1,9,4,12,8,11,7,0,6,0,2,3] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step276448 : Forces 13 101 13 [1,9,4,0,8,11,7,12,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step276449 : Forces 13 101 13 [1,9,4,0,8,11,7,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step188976 : Forces 13 101 12 [1,9,4,0,8,11,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step276446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276448⟩, True.intro⟩, step276449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276450 : Forces 13 101 13 [1,9,4,0,8,0,7,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step276451 : Forces 13 101 13 [1,9,4,12,8,0,7,11,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step434979 : Forces 13 101 16 [1,9,4,0,8,12,7,11,6,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434980 : Forces 13 101 16 [1,9,4,15,8,12,7,11,6,0,2,3] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step434981 : Forces 13 101 16 [1,9,4,0,8,12,7,11,6,15,2,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step410395 : Forces 13 101 15 [1,9,4,0,8,12,7,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step434979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361644 : Forces 13 101 14 [1,9,4,0,8,12,7,11,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410395
  decide +kernel

theorem step276452 : Forces 13 101 13 [1,9,4,0,8,12,7,11,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step361644
  decide +kernel

theorem step276453 : Forces 13 101 13 [1,9,4,0,8,0,7,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step188977 : Forces 13 101 12 [1,9,4,0,8,0,7,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step276450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276451⟩, True.intro⟩, step276452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188978 : Forces 13 101 12 [1,9,4,0,8,0,7,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118899 : Forces 13 101 11 [1,9,4,0,8,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step188974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188975⟩, True.intro⟩, step188976⟩, True.intro⟩, step188977⟩, True.intro⟩, step188978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64568 : Forces 13 101 10 [1,9,4,0,8,0,7,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118899
  decide +kernel

theorem step64569 : Forces 13 101 10 [1,0,4,9,8,0,7,0,6,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step118900 : Forces 13 101 11 [1,0,4,0,8,9,7,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step276454 : Forces 13 101 13 [1,10,4,0,8,9,7,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276455 : Forces 13 101 13 [1,10,4,12,8,9,7,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step361645 : Forces 13 101 14 [1,10,4,0,8,9,7,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step361646 : Forces 13 101 14 [1,10,4,13,8,9,7,12,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step361647 : Forces 13 101 14 [1,10,4,0,8,9,7,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step276456 : Forces 13 101 13 [1,10,4,0,8,9,7,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step361645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276457 : Forces 13 101 13 [1,10,4,0,8,9,7,0,6,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step188979 : Forces 13 101 12 [1,10,4,0,8,9,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step276454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276456⟩, True.intro⟩, step276457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118901 : Forces 13 101 11 [1,10,4,0,8,9,7,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step188979
  decide +kernel

theorem step118902 : Forces 13 101 11 [1,0,4,10,8,9,7,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step118903 : Forces 13 101 11 [1,0,4,0,8,9,7,10,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step118904 : Forces 13 101 11 [1,0,4,0,8,9,7,0,6,10,2,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step64570 : Forces 13 101 10 [1,0,4,0,8,9,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step118900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118901⟩, True.intro⟩, step118902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118903⟩, True.intro⟩, step118904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118905 : Forces 13 101 11 [1,0,4,0,8,0,7,9,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step118906 : Forces 13 101 11 [1,10,4,0,8,0,7,9,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step118907 : Forces 13 101 11 [1,0,4,10,8,0,7,9,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step118908 : Forces 13 101 11 [1,0,4,0,8,10,7,9,6,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f1883162882)] ?_
  decide +kernel

theorem step118909 : Forces 13 101 11 [1,0,4,0,8,0,7,9,6,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step64571 : Forces 13 101 10 [1,0,4,0,8,0,7,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step118905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118906⟩, True.intro⟩, step118907⟩, True.intro⟩, step118908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64572 : Forces 13 101 10 [1,0,4,0,8,0,7,0,6,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30480 : Forces 13 101 9 [1,0,4,0,8,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step64567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64568⟩, True.intro⟩, step64569⟩, True.intro⟩, step64570⟩, True.intro⟩, step64571⟩, True.intro⟩, step64572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64573 : Forces 13 101 10 [1,0,4,0,0,8,7,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step188980 : Forces 13 101 12 [1,9,4,0,0,8,7,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step188981 : Forces 13 101 12 [1,9,4,11,0,8,7,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step276458 : Forces 13 101 13 [1,9,4,0,11,8,7,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276459 : Forces 13 101 13 [1,9,4,12,11,8,7,0,6,0,2,3] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step276460 : Forces 13 101 13 [1,9,4,0,11,8,7,12,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step276461 : Forces 13 101 13 [1,9,4,0,11,8,7,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step188982 : Forces 13 101 12 [1,9,4,0,11,8,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step276458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276460⟩, True.intro⟩, step276461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276462 : Forces 13 101 13 [1,9,4,0,0,8,7,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step276463 : Forces 13 101 13 [1,9,4,12,0,8,7,11,6,0,2,3] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step445526 : Forces 13 101 17 [1,9,4,0,12,8,7,11,6,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445527 : Forces 13 101 17 [1,9,4,16,12,8,7,11,6,0,2,3] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step445528 : Forces 13 101 17 [1,9,4,0,12,8,7,11,6,16,2,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step434982 : Forces 13 101 16 [1,9,4,0,12,8,7,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step445526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410396 : Forces 13 101 15 [1,9,4,0,12,8,7,11,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step434982
  decide +kernel

theorem step361648 : Forces 13 101 14 [1,9,4,0,12,8,7,11,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410396
  decide +kernel

theorem step276464 : Forces 13 101 13 [1,9,4,0,12,8,7,11,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step361648
  decide +kernel

theorem step276465 : Forces 13 101 13 [1,9,4,0,0,8,7,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step188983 : Forces 13 101 12 [1,9,4,0,0,8,7,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step276462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276463⟩, step276464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188984 : Forces 13 101 12 [1,9,4,0,0,8,7,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118910 : Forces 13 101 11 [1,9,4,0,0,8,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step188980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188981⟩, step188982⟩, True.intro⟩, True.intro⟩, step188983⟩, True.intro⟩, step188984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64574 : Forces 13 101 10 [1,9,4,0,0,8,7,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118910
  decide +kernel

theorem step64575 : Forces 13 101 10 [1,0,4,9,0,8,7,0,6,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step118911 : Forces 13 101 11 [1,0,4,0,9,8,7,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118912 : Forces 13 101 11 [1,10,4,0,9,8,7,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step118913 : Forces 13 101 11 [1,0,4,10,9,8,7,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step118914 : Forces 13 101 11 [1,0,4,0,9,8,7,10,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step118915 : Forces 13 101 11 [1,0,4,0,9,8,7,0,6,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64576 : Forces 13 101 10 [1,0,4,0,9,8,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step118911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118912⟩, True.intro⟩, step118913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118914⟩, True.intro⟩, step118915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64577 : Forces 13 101 10 [1,0,4,0,0,8,7,9,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step64578 : Forces 13 101 10 [1,0,4,0,0,8,7,0,6,9,2,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step30481 : Forces 13 101 9 [1,0,4,0,0,8,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step64573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64574⟩, True.intro⟩, step64575⟩, step64576⟩, True.intro⟩, True.intro⟩, step64577⟩, True.intro⟩, step64578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64579 : Forces 13 101 10 [1,0,4,0,0,0,7,8,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step64580 : Forces 13 101 10 [1,9,4,0,0,0,7,8,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step64581 : Forces 13 101 10 [1,0,4,9,0,0,7,8,6,0,2,3] [] Required := by
  refine priced 10000 [(682,p 0x19314918a40b51c9a2394818a3162882),(227,p 0x64c52499e294814a3122082),(227,p 0x64b52489a294814a3122082),(455,p 0xf14a50e1882)] ?_
  decide +kernel

theorem step118916 : Forces 13 101 11 [1,0,4,0,9,0,7,8,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step118917 : Forces 13 101 11 [1,10,4,0,9,0,7,8,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step118918 : Forces 13 101 11 [1,0,4,10,9,0,7,8,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step118919 : Forces 13 101 11 [1,0,4,0,9,10,7,8,6,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f1883162882)] ?_
  decide +kernel

theorem step118920 : Forces 13 101 11 [1,0,4,0,9,0,7,8,6,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64582 : Forces 13 101 10 [1,0,4,0,9,0,7,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step118916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118917⟩, True.intro⟩, step118918⟩, True.intro⟩, step118919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118921 : Forces 13 101 11 [1,0,4,0,0,9,7,8,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step118922 : Forces 13 101 11 [1,10,4,0,0,9,7,8,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step118923 : Forces 13 101 11 [1,0,4,10,0,9,7,8,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step118924 : Forces 13 101 11 [1,0,4,0,10,9,7,8,6,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f1883162882)] ?_
  decide +kernel

theorem step118925 : Forces 13 101 11 [1,0,4,0,0,9,7,8,6,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64583 : Forces 13 101 10 [1,0,4,0,0,9,7,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step118921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118922⟩, True.intro⟩, step118923⟩, step118924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64584 : Forces 13 101 10 [1,0,4,0,0,0,7,8,6,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step30482 : Forces 13 101 9 [1,0,4,0,0,0,7,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step64579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64580⟩, True.intro⟩, step64581⟩, step64582⟩, step64583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30483 : Forces 13 101 9 [1,0,4,0,0,0,7,0,6,8,2,3] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step13986 : Forces 13 101 8 [1,0,4,0,0,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step30477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30478⟩, True.intro⟩, step30479⟩, step30480⟩, step30481⟩, True.intro⟩, step30482⟩, True.intro⟩, step30483⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
