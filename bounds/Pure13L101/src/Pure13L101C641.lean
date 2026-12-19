import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30484 : Forces 13 101 9 [1,0,4,0,0,0,0,7,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f1483162882),(1,p 0x3262924d13cd1083122082),(1,p 0x18a5113cd14840e1882)] ?_
  decide +kernel

theorem step30485 : Forces 13 101 9 [1,8,4,0,0,0,0,7,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step30486 : Forces 13 101 9 [1,0,4,8,0,0,0,7,6,0,2,3] [] Required := by
  refine priced 10003 [(259,p 0x32629231482a9a2394818a3162882),(517,p 0x32629231482699e314818a3162882),(345,p 0x3262922d482699e314814a3122082),(431,p 0x44f14a50e1882)] ?_
  decide +kernel

theorem step64585 : Forces 13 101 10 [1,0,4,0,8,0,0,7,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step64586 : Forces 13 101 10 [1,9,4,0,8,0,0,7,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step64587 : Forces 13 101 10 [1,0,4,9,8,0,0,7,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step118926 : Forces 13 101 11 [1,0,4,0,8,9,0,7,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step276466 : Forces 13 101 13 [1,10,4,0,8,9,0,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276467 : Forces 13 101 13 [1,10,4,12,8,9,0,7,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445529 : Forces 13 101 17 [1,10,4,0,8,9,12,7,6,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445530 : Forces 13 101 17 [1,10,4,16,8,9,12,7,6,0,2,3] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step445531 : Forces 13 101 17 [1,10,4,0,8,9,12,7,6,16,2,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step434983 : Forces 13 101 16 [1,10,4,0,8,9,12,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step445529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410397 : Forces 13 101 15 [1,10,4,0,8,9,12,7,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step434983
  decide +kernel

theorem step361649 : Forces 13 101 14 [1,10,4,0,8,9,12,7,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step410397
  decide +kernel

theorem step276468 : Forces 13 101 13 [1,10,4,0,8,9,12,7,6,0,2,3] [] Required := by
  refine advance 7 9 ?_ step361649
  decide +kernel

theorem step276469 : Forces 13 101 13 [1,10,4,0,8,9,0,7,6,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step188985 : Forces 13 101 12 [1,10,4,0,8,9,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step276466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276467⟩, True.intro⟩, True.intro⟩, step276468⟩, True.intro⟩, True.intro⟩, step276469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118927 : Forces 13 101 11 [1,10,4,0,8,9,0,7,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step188985
  decide +kernel

theorem step118928 : Forces 13 101 11 [1,0,4,10,8,9,0,7,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step118929 : Forces 13 101 11 [1,0,4,0,8,9,10,7,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step118930 : Forces 13 101 11 [1,0,4,0,8,9,0,7,6,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step64588 : Forces 13 101 10 [1,0,4,0,8,9,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step118926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118927⟩, True.intro⟩, step118928⟩, True.intro⟩, True.intro⟩, step118929⟩, True.intro⟩, True.intro⟩, step118930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118931 : Forces 13 101 11 [1,0,4,0,8,0,9,7,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step276470 : Forces 13 101 13 [1,10,4,0,8,0,9,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step276471 : Forces 13 101 13 [1,10,4,12,8,0,9,7,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step449504 : Forces 13 101 18 [1,10,4,0,8,12,9,7,6,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449505 : Forces 13 101 18 [1,10,4,17,8,12,9,7,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step449506 : Forces 13 101 18 [1,10,4,0,8,12,9,7,6,17,2,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step445532 : Forces 13 101 17 [1,10,4,0,8,12,9,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step449504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434984 : Forces 13 101 16 [1,10,4,0,8,12,9,7,6,0,2,3] [] Required := by
  refine advance 6 8 ?_ step445532
  decide +kernel

theorem step410398 : Forces 13 101 15 [1,10,4,0,8,12,9,7,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step434984
  decide +kernel

theorem step361650 : Forces 13 101 14 [1,10,4,0,8,12,9,7,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step410398
  decide +kernel

theorem step276472 : Forces 13 101 13 [1,10,4,0,8,12,9,7,6,0,2,3] [] Required := by
  refine advance 7 9 ?_ step361650
  decide +kernel

theorem step276473 : Forces 13 101 13 [1,10,4,0,8,0,9,7,6,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step188986 : Forces 13 101 12 [1,10,4,0,8,0,9,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step276470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276471⟩, True.intro⟩, step276472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118932 : Forces 13 101 11 [1,10,4,0,8,0,9,7,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step188986
  decide +kernel

theorem step118933 : Forces 13 101 11 [1,0,4,10,8,0,9,7,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step118934 : Forces 13 101 11 [1,0,4,0,8,10,9,7,6,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f1883162882)] ?_
  decide +kernel

theorem step118935 : Forces 13 101 11 [1,0,4,0,8,0,9,7,6,10,2,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step64589 : Forces 13 101 10 [1,0,4,0,8,0,9,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step118931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118932⟩, True.intro⟩, step118933⟩, True.intro⟩, step118934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64590 : Forces 13 101 10 [1,0,4,0,8,0,0,7,6,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step30487 : Forces 13 101 9 [1,0,4,0,8,0,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step64585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64586⟩, True.intro⟩, step64587⟩, True.intro⟩, step64588⟩, step64589⟩, True.intro⟩, True.intro⟩, step64590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64591 : Forces 13 101 10 [1,0,4,0,0,8,0,7,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step64592 : Forces 13 101 10 [1,9,4,0,0,8,0,7,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step64593 : Forces 13 101 10 [1,0,4,9,0,8,0,7,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step118936 : Forces 13 101 11 [1,0,4,0,9,8,0,7,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step276474 : Forces 13 101 13 [1,10,4,0,9,8,0,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276475 : Forces 13 101 13 [1,10,4,12,9,8,0,7,6,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c5245a904c839841ca)] ?_
  decide +kernel

theorem step445533 : Forces 13 101 17 [1,10,4,0,9,8,12,7,6,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445534 : Forces 13 101 17 [1,10,4,16,9,8,12,7,6,0,2,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step445535 : Forces 13 101 17 [1,10,4,0,9,8,12,7,6,16,2,3] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step434985 : Forces 13 101 16 [1,10,4,0,9,8,12,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step445533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410399 : Forces 13 101 15 [1,10,4,0,9,8,12,7,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step434985
  decide +kernel

theorem step361651 : Forces 13 101 14 [1,10,4,0,9,8,12,7,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step410399
  decide +kernel

theorem step276476 : Forces 13 101 13 [1,10,4,0,9,8,12,7,6,0,2,3] [] Required := by
  refine advance 7 9 ?_ step361651
  decide +kernel

theorem step276477 : Forces 13 101 13 [1,10,4,0,9,8,0,7,6,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step188987 : Forces 13 101 12 [1,10,4,0,9,8,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step276474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276475⟩, True.intro⟩, True.intro⟩, step276476⟩, True.intro⟩, True.intro⟩, step276477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118937 : Forces 13 101 11 [1,10,4,0,9,8,0,7,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step188987
  decide +kernel

theorem step118938 : Forces 13 101 11 [1,0,4,10,9,8,0,7,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step118939 : Forces 13 101 11 [1,0,4,0,9,8,10,7,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step118940 : Forces 13 101 11 [1,0,4,0,9,8,0,7,6,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step64594 : Forces 13 101 10 [1,0,4,0,9,8,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step118936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118937⟩, True.intro⟩, step118938⟩, True.intro⟩, True.intro⟩, step118939⟩, True.intro⟩, True.intro⟩, step118940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118941 : Forces 13 101 11 [1,0,4,0,0,8,9,7,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step118942 : Forces 13 101 11 [1,10,4,0,0,8,9,7,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482268a41842082102),(2,p 0x162108)] ?_
  decide +kernel

theorem step118943 : Forces 13 101 11 [1,0,4,10,0,8,9,7,6,0,2,3] [] Required := by
  refine priced 10000 [(57,p 0x64c524629031472641481ca31a3082),(1035,p 0x326292314822314818a3122082),(805,p 0x14a50e1882)] ?_
  decide +kernel

theorem step118944 : Forces 13 101 11 [1,0,4,0,10,8,9,7,6,0,2,3] [] Required := by
  refine priced 10003 [(263,p 0x326292314816a38f1883162882),(790,p 0x19314918a40d1883122082),(789,p 0x10840e1882)] ?_
  decide +kernel

theorem step118945 : Forces 13 101 11 [1,0,4,0,0,8,9,7,6,10,2,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step64595 : Forces 13 101 10 [1,0,4,0,0,8,9,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step118941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118942⟩, True.intro⟩, step118943⟩, step118944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64596 : Forces 13 101 10 [1,0,4,0,0,8,0,7,6,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step30488 : Forces 13 101 9 [1,0,4,0,0,8,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step64591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64592⟩, True.intro⟩, step64593⟩, step64594⟩, True.intro⟩, step64595⟩, True.intro⟩, True.intro⟩, step64596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64597 : Forces 13 101 10 [1,0,4,0,0,0,8,7,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step64598 : Forces 13 101 10 [1,9,4,0,0,0,8,7,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step64599 : Forces 13 101 10 [1,0,4,9,0,0,8,7,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step64600 : Forces 13 101 10 [1,0,4,0,9,0,8,7,6,0,2,3] [] Required := by
  refine priced 10000 [(132,p 0x19314918a40b51c992628f1883162882),(657,p 0x19314918a40b51c992628d1883162882),(132,p 0x19314918a40a51c992628d1883162882),(658,p 0x318c10840e1882)] ?_
  decide +kernel

theorem step118946 : Forces 13 101 11 [1,0,4,0,0,9,8,7,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step118947 : Forces 13 101 11 [1,10,4,0,0,9,8,7,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step118948 : Forces 13 101 11 [1,0,4,10,0,9,8,7,6,0,2,3] [] Required := by
  refine priced 10000 [(57,p 0x64c524629031472641481ca31a3082),(1035,p 0x326292314822314818a3122082),(805,p 0x14a50e1882)] ?_
  decide +kernel

theorem step118949 : Forces 13 101 11 [1,0,4,0,10,9,8,7,6,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f1883162882)] ?_
  decide +kernel

theorem step118950 : Forces 13 101 11 [1,0,4,0,0,9,8,7,6,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64601 : Forces 13 101 10 [1,0,4,0,0,9,8,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step118946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118947⟩, True.intro⟩, step118948⟩, step118949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64602 : Forces 13 101 10 [1,0,4,0,0,0,8,7,6,9,2,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step30489 : Forces 13 101 9 [1,0,4,0,0,0,8,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step64597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64598⟩, True.intro⟩, step64599⟩, step64600⟩, step64601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30490 : Forces 13 101 9 [1,0,4,0,0,0,0,7,6,8,2,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step13987 : Forces 13 101 8 [1,0,4,0,0,0,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step30484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30485⟩, True.intro⟩, step30486⟩, step30487⟩, step30488⟩, step30489⟩, True.intro⟩, True.intro⟩, step30490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13988 : Forces 13 101 8 [1,0,4,0,0,0,0,0,6,7,2,3] [] Required := by
  refine priced 10000 [(48,p 0x195d54d120831a3082),(104,p 0x195d54cf1c831a3082),(48,p 0x195d544f1c831a3082),(19,p 0x195d144f1c83162882),(200,p 0x195d144d1883162882),(200,p 0x1955144d1883162882),(19,p 0x1755144d1883162882),(19,p 0x174513cd1483162882),(57,p 0x174513cb1483122082),(38,p 0x154513cb1483122082),(19,p 0x1545134b1483122082),(915,p 0x1144f34910830e1882)] ?_
  decide +kernel

theorem step13989 : Forces 13 101 8 [1,0,4,0,0,0,0,0,0,6,2,3] [7] Required := by
  refine priced 18 [(1,p 0x6594d344f1483162882),(1,p 0x6534d13cd1083122082),(1,p 0x134d13cd14840e1882)] ?_
  decide +kernel

theorem step13990 : Forces 13 101 8 [1,7,4,0,0,0,0,0,0,6,2,3] [] Required := by
  refine collision 1 3 9 12 11 ?_
  decide +kernel

theorem step13991 : Forces 13 101 8 [1,0,4,7,0,0,0,0,0,6,2,3] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step13992 : Forces 13 101 8 [1,0,4,0,7,0,0,0,0,6,2,3] [] Required := by
  refine priced 4 [(1,p 0x2e9a278c628b14830e1882),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step13993 : Forces 13 101 8 [1,0,4,0,0,7,0,0,0,6,2,3] [] Required := by
  refine priced 9999 [(417,p 0x32ca641cc44d1883122082),(416,p 0x32ba641cc3cd1883122082),(417,p 0x329a241cc3cb14830e1882),(833,p 0x268a239cc34910830e1882)] ?_
  decide +kernel

theorem step64603 : Forces 13 101 10 [1,0,4,0,0,0,7,0,0,6,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step64604 : Forces 13 101 10 [1,9,4,0,0,0,7,0,0,6,2,3] [] Required := by
  refine priced 10000 [(10000,p 0x94a46962108)] ?_
  decide +kernel

theorem step64605 : Forces 13 101 10 [1,0,4,9,0,0,7,0,0,6,2,3] [] Required := by
  refine priced 10003 [(556,p 0x195c941c89e314814a3122082),(277,p 0x194c841c89e294814a3122082),(556,p 0x194c841c89a294814a3122082),(278,p 0x194c841c79a294814a3122082),(1944,p 0x21081a294a)] ?_
  decide +kernel

theorem step118951 : Forces 13 101 11 [1,0,4,0,9,0,7,0,0,6,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step118952 : Forces 13 101 11 [1,10,4,0,9,0,7,0,0,6,2,3] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step118953 : Forces 13 101 11 [1,0,4,10,9,0,7,0,0,6,2,3] [] Required := by
  refine priced 10002 [(182,p 0xcb2620e44831439881cc3162882),(409,p 0xcb2520e44831439881cc3162882),(182,p 0xcb2520e448314398818c3162882),(272,p 0x32990838f18c5122082),(546,p 0x26890838f18c50e1882)] ?_
  decide +kernel

theorem step118954 : Forces 13 101 11 [1,0,4,0,9,10,7,0,0,6,2,3] [] Required := by
  refine priced 10000 [(357,p 0xcb2620e250610828f1c83162882),(893,p 0x653210710830b14830e1882),(893,p 0x26890838910830e1882)] ?_
  decide +kernel

theorem step276478 : Forces 13 101 13 [1,0,4,0,9,0,7,10,0,6,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step276479 : Forces 13 101 13 [1,12,4,0,9,0,7,10,0,6,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step276480 : Forces 13 101 13 [1,0,4,12,9,0,7,10,0,6,2,3] [] Required := by
  refine priced 20 [(1,p 0x64c4a05a4e448314398818c3162882),(3,p 0x16948f18c50e1882)] ?_
  decide +kernel

theorem step276481 : Forces 13 101 13 [1,0,4,0,9,12,7,10,0,6,2,3] [] Required := by
  refine priced 16 [(3,p 0xc92940b14830e1882),(1,p 0x12948b10830e1882)] ?_
  decide +kernel

theorem step276482 : Forces 13 101 13 [1,0,4,0,9,0,7,10,12,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step188988 : Forces 13 101 12 [1,0,4,0,9,0,7,10,0,6,2,3] [] Required := by
  refine splitGap ?_ step276478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step276479⟩, True.intro⟩, step276480⟩, True.intro⟩, step276481⟩, True.intro⟩, True.intro⟩, step276482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118955 : Forces 13 101 11 [1,0,4,0,9,0,7,10,0,6,2,3] [] Required := by
  refine advance 9 12 ?_ step188988
  decide +kernel

theorem step118956 : Forces 13 101 11 [1,0,4,0,9,0,7,0,10,6,2,3] [] Required := by
  refine priced 10000 [(48,p 0x64b41ca92629120831a3082),(104,p 0x64b41ca92628f1c831a3082),(48,p 0x64b41ca90628f1c831a3082),(19,p 0x64b41c890628f1c83162882),(200,p 0x64b41c890628d1883162882),(200,p 0x64a41c890628d1883162882),(19,p 0x5ca41c890628d1883162882),(19,p 0x5c841c88e628d1483162882),(57,p 0x5c841c88e628b1483122082),(38,p 0x54841c88e628b1483122082),(19,p 0x54841c88c628b1483122082),(915,p 0x44841c78c628910830e1882)] ?_
  decide +kernel

theorem step64606 : Forces 13 101 10 [1,0,4,0,9,0,7,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step118951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118952⟩, True.intro⟩, step118953⟩, True.intro⟩, step118954⟩, True.intro⟩, step118955⟩, step118956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118957 : Forces 13 101 11 [1,0,4,0,0,9,7,0,0,6,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step118958 : Forces 13 101 11 [1,10,4,0,0,9,7,0,0,6,2,3] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step118959 : Forces 13 101 11 [1,0,4,10,0,9,7,0,0,6,2,3] [] Required := by
  refine priced 200 [(5,p 0xcb25a0e25062239481ca3162882),(4,p 0xcb2520e21061e314814a3122082),(16,p 0xca6420e21061e314814a3122082),(20,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step118960 : Forces 13 101 11 [1,0,4,0,10,9,7,0,0,6,2,3] [] Required := by
  refine priced 10000 [(357,p 0xcb2620e250610828f1c83162882),(893,p 0x653210710830b14830e1882),(893,p 0x26890838910830e1882)] ?_
  decide +kernel

theorem step276483 : Forces 13 101 13 [1,0,4,0,0,9,7,10,0,6,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step276484 : Forces 13 101 13 [1,12,4,0,0,9,7,10,0,6,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step276485 : Forces 13 101 13 [1,0,4,12,0,9,7,10,0,6,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step276486 : Forces 13 101 13 [1,0,4,0,12,9,7,10,0,6,2,3] [] Required := by
  refine priced 16 [(3,p 0xc92940b14830e1882),(1,p 0x12948b10830e1882)] ?_
  decide +kernel

theorem step276487 : Forces 13 101 13 [1,0,4,0,0,9,7,10,12,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x44f1483162882),(1,p 0x3cd1083122082),(1,p 0xd14840e1882)] ?_
  decide +kernel

theorem step188989 : Forces 13 101 12 [1,0,4,0,0,9,7,10,0,6,2,3] [] Required := by
  refine splitGap ?_ step276483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step276484⟩, True.intro⟩, step276485⟩, step276486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118961 : Forces 13 101 11 [1,0,4,0,0,9,7,10,0,6,2,3] [] Required := by
  refine advance 9 12 ?_ step188989
  decide +kernel

theorem step118962 : Forces 13 101 11 [1,0,4,0,0,9,7,0,10,6,2,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step64607 : Forces 13 101 10 [1,0,4,0,0,9,7,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step118957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118958⟩, True.intro⟩, step118959⟩, step118960⟩, True.intro⟩, True.intro⟩, step118961⟩, step118962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118963 : Forces 13 101 11 [1,0,4,0,0,0,7,9,0,6,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step118964 : Forces 13 101 11 [1,10,4,0,0,0,7,9,0,6,2,3] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step118965 : Forces 13 101 11 [1,0,4,10,0,0,7,9,0,6,2,3] [] Required := by
  refine priced 10002 [(682,p 0xc98940c49c9a239481ca3162882),(1136,p 0x12948f14a50e1882),(227,p 0x318c)] ?_
  decide +kernel

theorem step276488 : Forces 13 101 13 [1,0,4,0,10,0,7,9,0,6,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step276489 : Forces 13 101 13 [1,12,4,0,10,0,7,9,0,6,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step276490 : Forces 13 101 13 [1,0,4,12,10,0,7,9,0,6,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step361652 : Forces 13 101 14 [1,0,4,0,10,12,7,9,0,6,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step361653 : Forces 13 101 14 [1,13,4,0,10,12,7,9,0,6,2,3] [] Required := by
  refine priced 11 [(1,p 0xc98940949c68a41842082102),(2,p 0x2529122106)] ?_
  decide +kernel

theorem step410400 : Forces 13 101 15 [1,0,4,13,10,12,7,9,0,6,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step410401 : Forces 13 101 15 [1,14,4,13,10,12,7,9,0,6,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step410402 : Forces 13 101 15 [1,0,4,13,10,12,7,9,14,6,2,3] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step361654 : Forces 13 101 14 [1,0,4,13,10,12,7,9,0,6,2,3] [] Required := by
  refine splitGap ?_ step410400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step410401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361655 : Forces 13 101 14 [1,0,4,0,10,12,7,9,13,6,2,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step276491 : Forces 13 101 13 [1,0,4,0,10,12,7,9,0,6,2,3] [] Required := by
  refine splitGap ?_ step361652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step361653⟩, True.intro⟩, step361654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276492 : Forces 13 101 13 [1,0,4,0,10,0,7,9,12,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step188990 : Forces 13 101 12 [1,0,4,0,10,0,7,9,0,6,2,3] [] Required := by
  refine splitGap ?_ step276488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step276489⟩, True.intro⟩, step276490⟩, True.intro⟩, step276491⟩, True.intro⟩, True.intro⟩, step276492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118966 : Forces 13 101 11 [1,0,4,0,10,0,7,9,0,6,2,3] [] Required := by
  refine advance 9 12 ?_ step188990
  decide +kernel

theorem step276493 : Forces 13 101 13 [1,0,4,0,0,10,7,9,0,6,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step276494 : Forces 13 101 13 [1,12,4,0,0,10,7,9,0,6,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step276495 : Forces 13 101 13 [1,0,4,12,0,10,7,9,0,6,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step361656 : Forces 13 101 14 [1,0,4,0,12,10,7,9,0,6,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step361657 : Forces 13 101 14 [1,13,4,0,12,10,7,9,0,6,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step361658 : Forces 13 101 14 [1,0,4,13,12,10,7,9,0,6,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step361659 : Forces 13 101 14 [1,0,4,0,12,10,7,9,13,6,2,3] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step276496 : Forces 13 101 13 [1,0,4,0,12,10,7,9,0,6,2,3] [] Required := by
  refine splitGap ?_ step361656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step361657⟩, True.intro⟩, step361658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276497 : Forces 13 101 13 [1,0,4,0,0,10,7,9,12,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x44f1483162882),(1,p 0x3cd1083122082),(1,p 0xd14840e1882)] ?_
  decide +kernel

theorem step188991 : Forces 13 101 12 [1,0,4,0,0,10,7,9,0,6,2,3] [] Required := by
  refine splitGap ?_ step276493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step276494⟩, True.intro⟩, step276495⟩, step276496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118967 : Forces 13 101 11 [1,0,4,0,0,10,7,9,0,6,2,3] [] Required := by
  refine advance 9 12 ?_ step188991
  decide +kernel

theorem step118968 : Forces 13 101 11 [1,0,4,0,0,0,7,9,10,6,2,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step64608 : Forces 13 101 10 [1,0,4,0,0,0,7,9,0,6,2,3] [] Required := by
  refine splitGap ?_ step118963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118964⟩, True.intro⟩, step118965⟩, step118966⟩, step118967⟩, True.intro⟩, True.intro⟩, step118968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64609 : Forces 13 101 10 [1,0,4,0,0,0,7,0,9,6,2,3] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step30491 : Forces 13 101 9 [1,0,4,0,0,0,7,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step64603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64604⟩, True.intro⟩, step64605⟩, step64606⟩, step64607⟩, True.intro⟩, step64608⟩, step64609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13994 : Forces 13 101 8 [1,0,4,0,0,0,7,0,0,6,2,3] [] Required := by
  refine advance 9 11 ?_ step30491
  decide +kernel

theorem step64610 : Forces 13 101 10 [1,0,4,0,0,0,0,7,0,6,2,3] [9] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step64611 : Forces 13 101 10 [1,9,4,0,0,0,0,7,0,6,2,3] [] Required := by
  refine priced 10000 [(10000,p 0x94a46962108)] ?_
  decide +kernel

theorem step64612 : Forces 13 101 10 [1,0,4,9,0,0,0,7,0,6,2,3] [] Required := by
  refine priced 10000 [(833,p 0x1931282689e314818a3122082),(834,p 0x99294113cd14a40e1882),(833,p 0x4a5244d14a50a1082),(833,p 0x79a294a)] ?_
  decide +kernel

theorem step118969 : Forces 13 101 11 [1,0,4,0,9,0,0,7,0,6,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step118970 : Forces 13 101 11 [1,10,4,0,9,0,0,7,0,6,2,3] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step118971 : Forces 13 101 11 [1,0,4,10,9,0,0,7,0,6,2,3] [] Required := by
  refine priced 20 [(2,p 0xc989413448314318818c3162882),(1,p 0x264a5044f18c50e1882),(1,p 0x318c)] ?_
  decide +kernel

theorem step118972 : Forces 13 101 11 [1,0,4,0,9,10,0,7,0,6,2,3] [] Required := by
  refine priced 10 [(1,p 0xc98941320e610728d1883122082),(1,p 0x252910738910830e1882),(1,p 0x39ce)] ?_
  decide +kernel

theorem step276498 : Forces 13 101 13 [1,0,4,0,9,0,10,7,0,6,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step276499 : Forces 13 101 13 [1,12,4,0,9,0,10,7,0,6,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step276500 : Forces 13 101 13 [1,0,4,12,9,0,10,7,0,6,2,3] [] Required := by
  refine priced 10000 [(833,p 0x64c4a05a4e448314318818c3162882),(834,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step361660 : Forces 13 101 14 [1,0,4,0,9,12,10,7,0,6,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step361661 : Forces 13 101 14 [1,13,4,0,9,12,10,7,0,6,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step361662 : Forces 13 101 14 [1,0,4,13,9,12,10,7,0,6,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step361663 : Forces 13 101 14 [1,0,4,0,9,12,10,7,13,6,2,3] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step276501 : Forces 13 101 13 [1,0,4,0,9,12,10,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step361660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step361661⟩, True.intro⟩, step361662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276502 : Forces 13 101 13 [1,0,4,0,9,0,10,7,12,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step188992 : Forces 13 101 12 [1,0,4,0,9,0,10,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step276498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step276499⟩, True.intro⟩, step276500⟩, True.intro⟩, step276501⟩, True.intro⟩, True.intro⟩, step276502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118973 : Forces 13 101 11 [1,0,4,0,9,0,10,7,0,6,2,3] [] Required := by
  refine advance 9 12 ?_ step188992
  decide +kernel

theorem step118974 : Forces 13 101 11 [1,0,4,0,9,0,0,7,10,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step64613 : Forces 13 101 10 [1,0,4,0,9,0,0,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step118969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118970⟩, True.intro⟩, step118971⟩, True.intro⟩, step118972⟩, step118973⟩, True.intro⟩, step118974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64614 : Forces 13 101 10 [1,0,4,0,0,9,0,7,0,6,2,3] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step118975 : Forces 13 101 11 [1,0,4,0,0,0,9,7,0,6,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step118976 : Forces 13 101 11 [1,10,4,0,0,0,9,7,0,6,2,3] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step118977 : Forces 13 101 11 [1,0,4,10,0,0,9,7,0,6,2,3] [] Required := by
  refine priced 9998 [(833,p 0xc98940949c89e314814a3122082),(2500,p 0x12948d14a50a1082),(2500,p 0x318c)] ?_
  decide +kernel

theorem step276503 : Forces 13 101 13 [1,0,4,0,10,0,9,7,0,6,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step276504 : Forces 13 101 13 [1,12,4,0,10,0,9,7,0,6,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step276505 : Forces 13 101 13 [1,0,4,12,10,0,9,7,0,6,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step361664 : Forces 13 101 14 [1,0,4,0,10,12,9,7,0,6,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step361665 : Forces 13 101 14 [1,13,4,0,10,12,9,7,0,6,2,3] [] Required := by
  refine priced 11 [(1,p 0xc98940949c68a41842082102),(2,p 0x2529122106)] ?_
  decide +kernel

theorem step410403 : Forces 13 101 15 [1,0,4,13,10,12,9,7,0,6,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step410404 : Forces 13 101 15 [1,14,4,13,10,12,9,7,0,6,2,3] [] Required := by
  refine collision 1 4 4 7 31 ?_
  decide +kernel

theorem step410405 : Forces 13 101 15 [1,0,4,13,10,12,9,7,14,6,2,3] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step361666 : Forces 13 101 14 [1,0,4,13,10,12,9,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step410403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step410404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361667 : Forces 13 101 14 [1,0,4,0,10,12,9,7,13,6,2,3] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step276506 : Forces 13 101 13 [1,0,4,0,10,12,9,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step361664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step361665⟩, True.intro⟩, step361666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276507 : Forces 13 101 13 [1,0,4,0,10,0,9,7,12,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step188993 : Forces 13 101 12 [1,0,4,0,10,0,9,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step276503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step276504⟩, True.intro⟩, step276505⟩, True.intro⟩, step276506⟩, True.intro⟩, True.intro⟩, step276507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118978 : Forces 13 101 11 [1,0,4,0,10,0,9,7,0,6,2,3] [] Required := by
  refine advance 9 12 ?_ step188993
  decide +kernel

theorem step118979 : Forces 13 101 11 [1,0,4,0,0,10,9,7,0,6,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a04a4e44d1483122082),(1,p 0x4a5234910830e1882),(1,p 0x162108)] ?_
  decide +kernel

theorem step118980 : Forces 13 101 11 [1,0,4,0,0,0,9,7,10,6,2,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step64615 : Forces 13 101 10 [1,0,4,0,0,0,9,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step118975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118976⟩, True.intro⟩, step118977⟩, step118978⟩, step118979⟩, True.intro⟩, True.intro⟩, step118980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64616 : Forces 13 101 10 [1,0,4,0,0,0,0,7,9,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x4d344f1483162882),(1,p 0x4d13cd1083122082),(1,p 0x113cd14840e1882)] ?_
  decide +kernel

theorem step30492 : Forces 13 101 9 [1,0,4,0,0,0,0,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step64610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64611⟩, True.intro⟩, step64612⟩, step64613⟩, step64614⟩, step64615⟩, True.intro⟩, step64616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13995 : Forces 13 101 8 [1,0,4,0,0,0,0,7,0,6,2,3] [] Required := by
  refine advance 9 11 ?_ step30492
  decide +kernel

theorem step13996 : Forces 13 101 8 [1,0,4,0,0,0,0,0,7,6,2,3] [] Required := by
  refine priced 10000 [(48,p 0x195d54d120831a3082),(104,p 0x195d54cf1c831a3082),(48,p 0x195d544f1c831a3082),(19,p 0x195d144f1c83162882),(200,p 0x195d144d1883162882),(200,p 0x1955144d1883162882),(19,p 0x1755144d1883162882),(19,p 0x174513cd1483162882),(57,p 0x174513cb1483122082),(38,p 0x154513cb1483122082),(19,p 0x1545134b1483122082),(915,p 0x1144f34910830e1882)] ?_
  decide +kernel

theorem step6713 : Forces 13 101 7 [1,0,4,0,0,0,0,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step13989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13990⟩, True.intro⟩, step13991⟩, step13992⟩, step13993⟩, step13994⟩, step13995⟩, step13996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6714 : Forces 13 101 7 [1,0,0,4,0,0,0,0,0,0,2,3] [6] Required := by
  refine priced 18 [(1,p 0x196594d34472905962882),(1,p 0x196534d13c62904922082),(1,p 0x194d344f34529038e1882)] ?_
  decide +kernel

theorem step30493 : Forces 13 101 9 [1,6,0,4,0,0,0,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step30494 : Forces 13 101 9 [1,6,8,4,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca69a279a2948)] ?_
  decide +kernel

end Pure13L101
