import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42729 : Forces 13 101 9 [1,0,7,0,0,4,0,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step150943 : Forces 13 101 11 [1,8,7,0,0,4,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step230604 : Forces 13 101 12 [1,8,7,10,0,4,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step230605 : Forces 13 101 12 [1,8,7,10,11,4,0,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step230606 : Forces 13 101 12 [1,8,7,10,0,4,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step230607 : Forces 13 101 12 [1,8,7,10,0,4,0,11,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step230608 : Forces 13 101 12 [1,8,7,10,0,4,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150944 : Forces 13 101 11 [1,8,7,10,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230605⟩, True.intro⟩, step230606⟩, step230607⟩, True.intro⟩, step230608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230609 : Forces 13 101 12 [1,8,7,0,10,4,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step230610 : Forces 13 101 12 [1,8,7,11,10,4,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step230611 : Forces 13 101 12 [1,8,7,0,10,4,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step324769 : Forces 13 101 13 [1,8,7,0,10,4,0,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step324770 : Forces 13 101 13 [1,8,7,12,10,4,0,11,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step324771 : Forces 13 101 13 [1,8,7,0,10,4,12,11,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step324772 : Forces 13 101 13 [1,8,7,0,10,4,0,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230612 : Forces 13 101 12 [1,8,7,0,10,4,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step324769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324770⟩, True.intro⟩, True.intro⟩, step324771⟩, True.intro⟩, True.intro⟩, step324772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230613 : Forces 13 101 12 [1,8,7,0,10,4,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150945 : Forces 13 101 11 [1,8,7,0,10,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230610⟩, True.intro⟩, True.intro⟩, step230611⟩, step230612⟩, True.intro⟩, step230613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230614 : Forces 13 101 12 [1,8,7,0,0,4,10,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step324773 : Forces 13 101 13 [1,8,7,11,0,4,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step324774 : Forces 13 101 13 [1,8,7,11,12,4,10,0,6,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step324775 : Forces 13 101 13 [1,8,7,11,0,4,10,12,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step324776 : Forces 13 101 13 [1,8,7,11,0,4,10,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step230615 : Forces 13 101 12 [1,8,7,11,0,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324774⟩, True.intro⟩, True.intro⟩, step324775⟩, True.intro⟩, step324776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230616 : Forces 13 101 12 [1,8,7,0,11,4,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step324777 : Forces 13 101 13 [1,8,7,0,0,4,10,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step324778 : Forces 13 101 13 [1,8,7,12,0,4,10,11,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step324779 : Forces 13 101 13 [1,8,7,0,12,4,10,11,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step324780 : Forces 13 101 13 [1,8,7,0,0,4,10,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230617 : Forces 13 101 12 [1,8,7,0,0,4,10,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step324777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324778⟩, step324779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230618 : Forces 13 101 12 [1,8,7,0,0,4,10,0,6,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150946 : Forces 13 101 11 [1,8,7,0,0,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230615⟩, step230616⟩, True.intro⟩, True.intro⟩, step230617⟩, True.intro⟩, step230618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150947 : Forces 13 101 11 [1,8,7,0,0,4,0,10,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step150948 : Forces 13 101 11 [1,8,7,0,0,4,0,0,6,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step88599 : Forces 13 101 10 [1,8,7,0,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150944⟩, step150945⟩, True.intro⟩, step150946⟩, step150947⟩, True.intro⟩, step150948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42730 : Forces 13 101 9 [1,8,7,0,0,4,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88599
  decide +kernel

theorem step88600 : Forces 13 101 10 [1,0,7,8,0,4,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e622394814a3162882),(1,p 0x19314926990730f18a4122082),(1,p 0x314a2688e730d14a40e1882)] ?_
  decide +kernel

theorem step230619 : Forces 13 101 12 [1,9,7,8,0,4,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step230620 : Forces 13 101 12 [1,9,7,8,11,4,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step230621 : Forces 13 101 12 [1,9,7,8,0,4,11,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step230622 : Forces 13 101 12 [1,9,7,8,0,4,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step230623 : Forces 13 101 12 [1,9,7,8,0,4,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150949 : Forces 13 101 11 [1,9,7,8,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230620⟩, True.intro⟩, step230621⟩, step230622⟩, True.intro⟩, step230623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88601 : Forces 13 101 10 [1,9,7,8,0,4,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150949
  decide +kernel

theorem step88602 : Forces 13 101 10 [1,0,7,8,9,4,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step88603 : Forces 13 101 10 [1,0,7,8,0,4,9,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step88604 : Forces 13 101 10 [1,0,7,8,0,4,0,9,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step88605 : Forces 13 101 10 [1,0,7,8,0,4,0,0,6,9,3,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step42731 : Forces 13 101 9 [1,0,7,8,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step88600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88601⟩, True.intro⟩, True.intro⟩, step88602⟩, True.intro⟩, step88603⟩, step88604⟩, True.intro⟩, step88605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88606 : Forces 13 101 10 [1,0,7,0,8,4,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step230624 : Forces 13 101 12 [1,9,7,0,8,4,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step230625 : Forces 13 101 12 [1,9,7,11,8,4,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step391502 : Forces 13 101 14 [1,9,7,0,8,4,11,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step391503 : Forces 13 101 14 [1,9,7,13,8,4,11,0,6,0,3,2] [] Required := by
  refine priced 10002 [(441,p 0x64c524c9283894184a0a),(147,p 0x32629264941c4a0c),(687,p 0x3262924c941c420c),(49,p 0x64c5244a10),(147,p 0x54a5244a10)] ?_
  decide +kernel

theorem step426775 : Forces 13 101 15 [1,9,7,0,8,4,11,13,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426776 : Forces 13 101 15 [1,9,7,14,8,4,11,13,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step426777 : Forces 13 101 15 [1,9,7,0,8,4,11,13,6,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step391504 : Forces 13 101 14 [1,9,7,0,8,4,11,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step426775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391505 : Forces 13 101 14 [1,9,7,0,8,4,11,0,6,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step324781 : Forces 13 101 13 [1,9,7,0,8,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391504⟩, True.intro⟩, step391505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230626 : Forces 13 101 12 [1,9,7,0,8,4,11,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step324781
  decide +kernel

theorem step230627 : Forces 13 101 12 [1,9,7,0,8,4,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step230628 : Forces 13 101 12 [1,9,7,0,8,4,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150950 : Forces 13 101 11 [1,9,7,0,8,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230625⟩, True.intro⟩, True.intro⟩, step230626⟩, step230627⟩, True.intro⟩, step230628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88607 : Forces 13 101 10 [1,9,7,0,8,4,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150950
  decide +kernel

theorem step88608 : Forces 13 101 10 [1,0,7,9,8,4,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step150951 : Forces 13 101 11 [1,0,7,0,8,4,9,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step426778 : Forces 13 101 15 [1,10,7,0,8,4,9,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426779 : Forces 13 101 15 [1,10,7,14,8,4,9,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step442406 : Forces 13 101 16 [1,10,7,0,8,4,9,14,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442407 : Forces 13 101 16 [1,10,7,15,8,4,9,14,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step442408 : Forces 13 101 16 [1,10,7,0,8,4,9,14,6,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step426780 : Forces 13 101 15 [1,10,7,0,8,4,9,14,6,0,3,2] [] Required := by
  refine splitGap ?_ step442406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426781 : Forces 13 101 15 [1,10,7,0,8,4,9,0,6,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step391506 : Forces 13 101 14 [1,10,7,0,8,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426780⟩, True.intro⟩, step426781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324782 : Forces 13 101 13 [1,10,7,0,8,4,9,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step391506
  decide +kernel

theorem step230629 : Forces 13 101 12 [1,10,7,0,8,4,9,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step324782
  decide +kernel

theorem step150952 : Forces 13 101 11 [1,10,7,0,8,4,9,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230629
  decide +kernel

theorem step150953 : Forces 13 101 11 [1,0,7,10,8,4,9,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step150954 : Forces 13 101 11 [1,0,7,0,8,4,9,10,6,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0x64c5246290314718a3111c831a3082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step150955 : Forces 13 101 11 [1,0,7,0,8,4,9,0,6,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88609 : Forces 13 101 10 [1,0,7,0,8,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150952⟩, True.intro⟩, step150953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150954⟩, True.intro⟩, step150955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150956 : Forces 13 101 11 [1,0,7,0,8,4,0,9,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step391507 : Forces 13 101 14 [1,10,7,0,8,4,0,9,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step391508 : Forces 13 101 14 [1,10,7,13,8,4,0,9,6,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step391509 : Forces 13 101 14 [1,10,7,0,8,4,13,9,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step391510 : Forces 13 101 14 [1,10,7,0,8,4,0,9,6,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step324783 : Forces 13 101 13 [1,10,7,0,8,4,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step391507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391508⟩, True.intro⟩, True.intro⟩, step391509⟩, True.intro⟩, True.intro⟩, step391510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230630 : Forces 13 101 12 [1,10,7,0,8,4,0,9,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step324783
  decide +kernel

theorem step150957 : Forces 13 101 11 [1,10,7,0,8,4,0,9,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230630
  decide +kernel

theorem step150958 : Forces 13 101 11 [1,0,7,10,8,4,0,9,6,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step150959 : Forces 13 101 11 [1,0,7,0,8,4,10,9,6,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0x64c5246290314718a3111c831a3082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step150960 : Forces 13 101 11 [1,0,7,0,8,4,0,9,6,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step88610 : Forces 13 101 10 [1,0,7,0,8,4,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step150956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150957⟩, True.intro⟩, step150958⟩, True.intro⟩, True.intro⟩, step150959⟩, True.intro⟩, True.intro⟩, step150960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88611 : Forces 13 101 10 [1,0,7,0,8,4,0,0,6,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42732 : Forces 13 101 9 [1,0,7,0,8,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step88606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88607⟩, True.intro⟩, step88608⟩, True.intro⟩, True.intro⟩, step88609⟩, step88610⟩, True.intro⟩, step88611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88612 : Forces 13 101 10 [1,0,7,0,0,4,8,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step230631 : Forces 13 101 12 [1,9,7,0,0,4,8,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step391511 : Forces 13 101 14 [1,9,7,11,0,4,8,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391512 : Forces 13 101 14 [1,9,7,11,13,4,8,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step391513 : Forces 13 101 14 [1,9,7,11,0,4,8,13,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step391514 : Forces 13 101 14 [1,9,7,11,0,4,8,0,6,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step324784 : Forces 13 101 13 [1,9,7,11,0,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391512⟩, True.intro⟩, True.intro⟩, step391513⟩, True.intro⟩, step391514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230632 : Forces 13 101 12 [1,9,7,11,0,4,8,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step324784
  decide +kernel

theorem step391515 : Forces 13 101 14 [1,9,7,0,11,4,8,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426782 : Forces 13 101 15 [1,9,7,13,11,4,8,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426783 : Forces 13 101 15 [1,9,7,13,11,4,8,14,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step426784 : Forces 13 101 15 [1,9,7,13,11,4,8,0,6,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step391516 : Forces 13 101 14 [1,9,7,13,11,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426783⟩, True.intro⟩, step426784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426785 : Forces 13 101 15 [1,9,7,0,11,4,8,13,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426786 : Forces 13 101 15 [1,9,7,14,11,4,8,13,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step426787 : Forces 13 101 15 [1,9,7,0,11,4,8,13,6,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step391517 : Forces 13 101 14 [1,9,7,0,11,4,8,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step426785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391518 : Forces 13 101 14 [1,9,7,0,11,4,8,0,6,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step324785 : Forces 13 101 13 [1,9,7,0,11,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391517⟩, True.intro⟩, step391518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230633 : Forces 13 101 12 [1,9,7,0,11,4,8,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step324785
  decide +kernel

theorem step230634 : Forces 13 101 12 [1,9,7,0,0,4,8,11,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step230635 : Forces 13 101 12 [1,9,7,0,0,4,8,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150961 : Forces 13 101 11 [1,9,7,0,0,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230632⟩, step230633⟩, True.intro⟩, True.intro⟩, step230634⟩, True.intro⟩, step230635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88613 : Forces 13 101 10 [1,9,7,0,0,4,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150961
  decide +kernel

theorem step88614 : Forces 13 101 10 [1,0,7,9,0,4,8,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step150962 : Forces 13 101 11 [1,0,7,0,9,4,8,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step426788 : Forces 13 101 15 [1,10,7,0,9,4,8,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426789 : Forces 13 101 15 [1,10,7,14,9,4,8,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step442409 : Forces 13 101 16 [1,10,7,0,9,4,8,14,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442410 : Forces 13 101 16 [1,10,7,15,9,4,8,14,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step442411 : Forces 13 101 16 [1,10,7,0,9,4,8,14,6,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step426790 : Forces 13 101 15 [1,10,7,0,9,4,8,14,6,0,3,2] [] Required := by
  refine splitGap ?_ step442409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426791 : Forces 13 101 15 [1,10,7,0,9,4,8,0,6,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step391519 : Forces 13 101 14 [1,10,7,0,9,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426790⟩, True.intro⟩, step426791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324786 : Forces 13 101 13 [1,10,7,0,9,4,8,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step391519
  decide +kernel

theorem step230636 : Forces 13 101 12 [1,10,7,0,9,4,8,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step324786
  decide +kernel

theorem step150963 : Forces 13 101 11 [1,10,7,0,9,4,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230636
  decide +kernel

theorem step150964 : Forces 13 101 11 [1,0,7,10,9,4,8,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step150965 : Forces 13 101 11 [1,0,7,0,9,4,8,10,6,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0x64c5246290314718a3111c831a3082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step150966 : Forces 13 101 11 [1,0,7,0,9,4,8,0,6,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step88615 : Forces 13 101 10 [1,0,7,0,9,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150963⟩, True.intro⟩, step150964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150965⟩, True.intro⟩, step150966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150967 : Forces 13 101 11 [1,0,7,0,0,4,8,9,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step150968 : Forces 13 101 11 [1,10,7,0,0,4,8,9,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step150969 : Forces 13 101 11 [1,0,7,10,0,4,8,9,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step150970 : Forces 13 101 11 [1,0,7,0,10,4,8,9,6,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0x64c5246290314718a3111c831a3082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step150971 : Forces 13 101 11 [1,0,7,0,0,4,8,9,6,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step88616 : Forces 13 101 10 [1,0,7,0,0,4,8,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step150967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150968⟩, True.intro⟩, step150969⟩, step150970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88617 : Forces 13 101 10 [1,0,7,0,0,4,8,0,6,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42733 : Forces 13 101 9 [1,0,7,0,0,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step88612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88613⟩, True.intro⟩, step88614⟩, step88615⟩, True.intro⟩, True.intro⟩, step88616⟩, True.intro⟩, step88617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88618 : Forces 13 101 10 [1,0,7,0,0,4,0,8,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step230637 : Forces 13 101 12 [1,9,7,0,0,4,0,8,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step324787 : Forces 13 101 13 [1,9,7,11,0,4,0,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324788 : Forces 13 101 13 [1,9,7,11,12,4,0,8,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step324789 : Forces 13 101 13 [1,9,7,11,0,4,12,8,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step324790 : Forces 13 101 13 [1,9,7,11,0,4,0,8,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230638 : Forces 13 101 12 [1,9,7,11,0,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step324787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324788⟩, True.intro⟩, step324789⟩, True.intro⟩, True.intro⟩, step324790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324791 : Forces 13 101 13 [1,9,7,0,11,4,0,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step324792 : Forces 13 101 13 [1,9,7,12,11,4,0,8,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step324793 : Forces 13 101 13 [1,9,7,0,11,4,12,8,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step324794 : Forces 13 101 13 [1,9,7,0,11,4,0,8,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230639 : Forces 13 101 12 [1,9,7,0,11,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step324791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324792⟩, True.intro⟩, True.intro⟩, step324793⟩, True.intro⟩, True.intro⟩, step324794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324795 : Forces 13 101 13 [1,9,7,0,0,4,11,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step324796 : Forces 13 101 13 [1,9,7,12,0,4,11,8,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step324797 : Forces 13 101 13 [1,9,7,0,12,4,11,8,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step324798 : Forces 13 101 13 [1,9,7,0,0,4,11,8,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230640 : Forces 13 101 12 [1,9,7,0,0,4,11,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step324795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324796⟩, step324797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230641 : Forces 13 101 12 [1,9,7,0,0,4,0,8,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150972 : Forces 13 101 11 [1,9,7,0,0,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step230637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230638⟩, step230639⟩, True.intro⟩, step230640⟩, True.intro⟩, True.intro⟩, step230641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88619 : Forces 13 101 10 [1,9,7,0,0,4,0,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150972
  decide +kernel

theorem step150973 : Forces 13 101 11 [1,0,7,9,0,4,0,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step324799 : Forces 13 101 13 [1,10,7,9,0,4,0,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324800 : Forces 13 101 13 [1,10,7,9,12,4,0,8,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step324801 : Forces 13 101 13 [1,10,7,9,0,4,12,8,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step324802 : Forces 13 101 13 [1,10,7,9,0,4,0,8,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230642 : Forces 13 101 12 [1,10,7,9,0,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step324799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324800⟩, True.intro⟩, step324801⟩, True.intro⟩, True.intro⟩, step324802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150974 : Forces 13 101 11 [1,10,7,9,0,4,0,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230642
  decide +kernel

theorem step150975 : Forces 13 101 11 [1,0,7,9,10,4,0,8,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step150976 : Forces 13 101 11 [1,0,7,9,0,4,10,8,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step150977 : Forces 13 101 11 [1,0,7,9,0,4,0,8,6,10,3,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step88620 : Forces 13 101 10 [1,0,7,9,0,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step150973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150974⟩, True.intro⟩, True.intro⟩, step150975⟩, True.intro⟩, step150976⟩, True.intro⟩, True.intro⟩, step150977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150978 : Forces 13 101 11 [1,0,7,0,9,4,0,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step324803 : Forces 13 101 13 [1,10,7,0,9,4,0,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step324804 : Forces 13 101 13 [1,10,7,12,9,4,0,8,6,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0xc98a48c520a92730939439c8),(179,p 0xc98a48c520992730939439c8),(178,p 0x32629229481e39cc)] ?_
  decide +kernel

theorem step442412 : Forces 13 101 16 [1,10,7,0,9,4,12,8,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442413 : Forces 13 101 16 [1,10,7,15,9,4,12,8,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step442414 : Forces 13 101 16 [1,10,7,0,9,4,12,8,6,15,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step426792 : Forces 13 101 15 [1,10,7,0,9,4,12,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step442412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391520 : Forces 13 101 14 [1,10,7,0,9,4,12,8,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step426792
  decide +kernel

theorem step324805 : Forces 13 101 13 [1,10,7,0,9,4,12,8,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step391520
  decide +kernel

theorem step324806 : Forces 13 101 13 [1,10,7,0,9,4,0,8,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230643 : Forces 13 101 12 [1,10,7,0,9,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step324803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324804⟩, True.intro⟩, True.intro⟩, step324805⟩, True.intro⟩, True.intro⟩, step324806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150979 : Forces 13 101 11 [1,10,7,0,9,4,0,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230643
  decide +kernel

theorem step150980 : Forces 13 101 11 [1,0,7,10,9,4,0,8,6,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step150981 : Forces 13 101 11 [1,0,7,0,9,4,10,8,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step150982 : Forces 13 101 11 [1,0,7,0,9,4,0,8,6,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step88621 : Forces 13 101 10 [1,0,7,0,9,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step150978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150979⟩, True.intro⟩, step150980⟩, True.intro⟩, True.intro⟩, step150981⟩, True.intro⟩, True.intro⟩, step150982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150983 : Forces 13 101 11 [1,0,7,0,0,4,9,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step150984 : Forces 13 101 11 [1,10,7,0,0,4,9,8,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step150985 : Forces 13 101 11 [1,0,7,10,0,4,9,8,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step150986 : Forces 13 101 11 [1,0,7,0,10,4,9,8,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step150987 : Forces 13 101 11 [1,0,7,0,0,4,9,8,6,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88622 : Forces 13 101 10 [1,0,7,0,0,4,9,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step150983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150984⟩, True.intro⟩, step150985⟩, step150986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88623 : Forces 13 101 10 [1,0,7,0,0,4,0,8,6,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42734 : Forces 13 101 9 [1,0,7,0,0,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step88618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88619⟩, True.intro⟩, step88620⟩, step88621⟩, True.intro⟩, step88622⟩, True.intro⟩, True.intro⟩, step88623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42735 : Forces 13 101 9 [1,0,7,0,0,4,0,0,6,8,3,2] [] Required := by
  refine priced 10001 [(345,p 0xcaa49cc44f1c83122082),(172,p 0xaa641cc3cd1483122082),(173,p 0xaa241cc3cd10830e1882),(1207,p 0xa9e39cc34b10830e1882),(344,p 0x99e39cc34b10830e1882)] ?_
  decide +kernel

theorem step19230 : Forces 13 101 8 [1,0,7,0,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42730⟩, True.intro⟩, step42731⟩, step42732⟩, True.intro⟩, step42733⟩, step42734⟩, True.intro⟩, step42735⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
