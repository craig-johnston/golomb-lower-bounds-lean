import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42570 : Forces 13 101 9 [1,0,6,0,0,4,0,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step150538 : Forces 13 101 11 [1,8,6,0,0,4,0,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step229747 : Forces 13 101 12 [1,8,6,10,0,4,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step229748 : Forces 13 101 12 [1,8,6,10,11,4,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step229749 : Forces 13 101 12 [1,8,6,10,0,4,11,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step323627 : Forces 13 101 13 [1,8,6,10,0,4,0,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323628 : Forces 13 101 13 [1,8,6,10,12,4,0,11,7,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step323629 : Forces 13 101 13 [1,8,6,10,0,4,12,11,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step323630 : Forces 13 101 13 [1,8,6,10,0,4,0,11,7,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step229750 : Forces 13 101 12 [1,8,6,10,0,4,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step323627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323628⟩, True.intro⟩, step323629⟩, True.intro⟩, True.intro⟩, step323630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229751 : Forces 13 101 12 [1,8,6,10,0,4,0,0,7,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step150539 : Forces 13 101 11 [1,8,6,10,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step229747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229748⟩, True.intro⟩, step229749⟩, step229750⟩, True.intro⟩, step229751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150540 : Forces 13 101 11 [1,8,6,0,10,4,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step150541 : Forces 13 101 11 [1,8,6,0,0,4,10,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step229752 : Forces 13 101 12 [1,8,6,0,0,4,0,10,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step229753 : Forces 13 101 12 [1,8,6,11,0,4,0,10,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step229754 : Forces 13 101 12 [1,8,6,0,11,4,0,10,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step229755 : Forces 13 101 12 [1,8,6,0,0,4,11,10,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step229756 : Forces 13 101 12 [1,8,6,0,0,4,0,10,7,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step150542 : Forces 13 101 11 [1,8,6,0,0,4,0,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step229752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229753⟩, step229754⟩, True.intro⟩, step229755⟩, True.intro⟩, True.intro⟩, step229756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150543 : Forces 13 101 11 [1,8,6,0,0,4,0,0,7,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88168 : Forces 13 101 10 [1,8,6,0,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step150538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150539⟩, step150540⟩, True.intro⟩, step150541⟩, step150542⟩, True.intro⟩, step150543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42571 : Forces 13 101 9 [1,8,6,0,0,4,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88168
  decide +kernel

theorem step88169 : Forces 13 101 10 [1,0,6,8,0,4,0,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e622394814a3162882),(1,p 0x19314926990730f18a4122082),(1,p 0x314a2688e730d14a40e1882)] ?_
  decide +kernel

theorem step229757 : Forces 13 101 12 [1,9,6,8,0,4,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step229758 : Forces 13 101 12 [1,9,6,8,11,4,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step229759 : Forces 13 101 12 [1,9,6,8,0,4,11,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step323631 : Forces 13 101 13 [1,9,6,8,0,4,0,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323632 : Forces 13 101 13 [1,9,6,8,12,4,0,11,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step323633 : Forces 13 101 13 [1,9,6,8,0,4,12,11,7,0,3,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step323634 : Forces 13 101 13 [1,9,6,8,0,4,0,11,7,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229760 : Forces 13 101 12 [1,9,6,8,0,4,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step323631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323632⟩, True.intro⟩, step323633⟩, True.intro⟩, True.intro⟩, step323634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229761 : Forces 13 101 12 [1,9,6,8,0,4,0,0,7,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150544 : Forces 13 101 11 [1,9,6,8,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step229757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229758⟩, True.intro⟩, step229759⟩, step229760⟩, True.intro⟩, step229761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88170 : Forces 13 101 10 [1,9,6,8,0,4,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150544
  decide +kernel

theorem step88171 : Forces 13 101 10 [1,0,6,8,9,4,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step88172 : Forces 13 101 10 [1,0,6,8,0,4,9,0,7,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x1931492a4a0e25061e314818a3122082),(3,p 0x193149264a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830d14a4122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step150545 : Forces 13 101 11 [1,0,6,8,0,4,0,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step150546 : Forces 13 101 11 [1,10,6,8,0,4,0,9,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step150547 : Forces 13 101 11 [1,0,6,8,10,4,0,9,7,0,3,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step150548 : Forces 13 101 11 [1,0,6,8,0,4,10,9,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step150549 : Forces 13 101 11 [1,0,6,8,0,4,0,9,7,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step88173 : Forces 13 101 10 [1,0,6,8,0,4,0,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step150545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150546⟩, True.intro⟩, True.intro⟩, step150547⟩, True.intro⟩, step150548⟩, True.intro⟩, True.intro⟩, step150549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88174 : Forces 13 101 10 [1,0,6,8,0,4,0,0,7,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step42572 : Forces 13 101 9 [1,0,6,8,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step88169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88170⟩, True.intro⟩, True.intro⟩, step88171⟩, True.intro⟩, step88172⟩, step88173⟩, True.intro⟩, step88174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88175 : Forces 13 101 10 [1,0,6,0,8,4,0,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step229762 : Forces 13 101 12 [1,9,6,0,8,4,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step229763 : Forces 13 101 12 [1,9,6,11,8,4,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step229764 : Forces 13 101 12 [1,9,6,0,8,4,11,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step390676 : Forces 13 101 14 [1,9,6,0,8,4,0,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390677 : Forces 13 101 14 [1,9,6,13,8,4,0,11,7,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step426277 : Forces 13 101 15 [1,9,6,0,8,4,13,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426278 : Forces 13 101 15 [1,9,6,14,8,4,13,11,7,0,3,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step426279 : Forces 13 101 15 [1,9,6,0,8,4,13,11,7,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step390678 : Forces 13 101 14 [1,9,6,0,8,4,13,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step426277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390679 : Forces 13 101 14 [1,9,6,0,8,4,0,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step323635 : Forces 13 101 13 [1,9,6,0,8,4,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step390676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390677⟩, True.intro⟩, True.intro⟩, step390678⟩, True.intro⟩, True.intro⟩, step390679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229765 : Forces 13 101 12 [1,9,6,0,8,4,0,11,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323635
  decide +kernel

theorem step229766 : Forces 13 101 12 [1,9,6,0,8,4,0,0,7,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150550 : Forces 13 101 11 [1,9,6,0,8,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step229762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229763⟩, True.intro⟩, True.intro⟩, step229764⟩, step229765⟩, True.intro⟩, step229766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88176 : Forces 13 101 10 [1,9,6,0,8,4,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150550
  decide +kernel

theorem step88177 : Forces 13 101 10 [1,0,6,9,8,4,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step150551 : Forces 13 101 11 [1,0,6,0,8,4,9,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step426280 : Forces 13 101 15 [1,10,6,0,8,4,9,0,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426281 : Forces 13 101 15 [1,10,6,14,8,4,9,0,7,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step426282 : Forces 13 101 15 [1,10,6,0,8,4,9,14,7,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step426283 : Forces 13 101 15 [1,10,6,0,8,4,9,0,7,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step390680 : Forces 13 101 14 [1,10,6,0,8,4,9,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step426280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426282⟩, True.intro⟩, step426283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323636 : Forces 13 101 13 [1,10,6,0,8,4,9,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390680
  decide +kernel

theorem step229767 : Forces 13 101 12 [1,10,6,0,8,4,9,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323636
  decide +kernel

theorem step150552 : Forces 13 101 11 [1,10,6,0,8,4,9,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step229767
  decide +kernel

theorem step150553 : Forces 13 101 11 [1,0,6,10,8,4,9,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step150554 : Forces 13 101 11 [1,0,6,0,8,4,9,10,7,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step150555 : Forces 13 101 11 [1,0,6,0,8,4,9,0,7,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88178 : Forces 13 101 10 [1,0,6,0,8,4,9,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step150551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150552⟩, True.intro⟩, step150553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150554⟩, True.intro⟩, step150555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150556 : Forces 13 101 11 [1,0,6,0,8,4,0,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step150557 : Forces 13 101 11 [1,10,6,0,8,4,0,9,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step150558 : Forces 13 101 11 [1,0,6,10,8,4,0,9,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step150559 : Forces 13 101 11 [1,0,6,0,8,4,10,9,7,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step150560 : Forces 13 101 11 [1,0,6,0,8,4,0,9,7,10,3,2] [] Required := by
  refine priced 10002 [(294,p 0x1320e610728d1883162882),(882,p 0x1320e610728d18830e1882),(295,p 0x1320e60e728d18830e1882)] ?_
  decide +kernel

theorem step88179 : Forces 13 101 10 [1,0,6,0,8,4,0,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step150556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150557⟩, True.intro⟩, step150558⟩, True.intro⟩, True.intro⟩, step150559⟩, True.intro⟩, True.intro⟩, step150560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88180 : Forces 13 101 10 [1,0,6,0,8,4,0,0,7,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42573 : Forces 13 101 9 [1,0,6,0,8,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step88175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88176⟩, True.intro⟩, step88177⟩, True.intro⟩, True.intro⟩, step88178⟩, step88179⟩, True.intro⟩, step88180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88181 : Forces 13 101 10 [1,0,6,0,0,4,8,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step229768 : Forces 13 101 12 [1,9,6,0,0,4,8,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step390681 : Forces 13 101 14 [1,9,6,11,0,4,8,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step390682 : Forces 13 101 14 [1,9,6,11,13,4,8,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step426284 : Forces 13 101 15 [1,9,6,11,0,4,8,13,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step426285 : Forces 13 101 15 [1,9,6,11,14,4,8,13,7,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step426286 : Forces 13 101 15 [1,9,6,11,0,4,8,13,7,14,3,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step390683 : Forces 13 101 14 [1,9,6,11,0,4,8,13,7,0,3,2] [] Required := by
  refine splitGap ?_ step426284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390684 : Forces 13 101 14 [1,9,6,11,0,4,8,0,7,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step323637 : Forces 13 101 13 [1,9,6,11,0,4,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step390681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390682⟩, True.intro⟩, True.intro⟩, step390683⟩, True.intro⟩, step390684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229769 : Forces 13 101 12 [1,9,6,11,0,4,8,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323637
  decide +kernel

theorem step229770 : Forces 13 101 12 [1,9,6,0,11,4,8,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step390685 : Forces 13 101 14 [1,9,6,0,0,4,8,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step390686 : Forces 13 101 14 [1,9,6,13,0,4,8,11,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step426287 : Forces 13 101 15 [1,9,6,0,13,4,8,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426288 : Forces 13 101 15 [1,9,6,14,13,4,8,11,7,0,3,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step426289 : Forces 13 101 15 [1,9,6,0,13,4,8,11,7,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step390687 : Forces 13 101 14 [1,9,6,0,13,4,8,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step426287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390688 : Forces 13 101 14 [1,9,6,0,0,4,8,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step323638 : Forces 13 101 13 [1,9,6,0,0,4,8,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step390685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390686⟩, step390687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229771 : Forces 13 101 12 [1,9,6,0,0,4,8,11,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323638
  decide +kernel

theorem step229772 : Forces 13 101 12 [1,9,6,0,0,4,8,0,7,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150561 : Forces 13 101 11 [1,9,6,0,0,4,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step229768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229769⟩, step229770⟩, True.intro⟩, True.intro⟩, step229771⟩, True.intro⟩, step229772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88182 : Forces 13 101 10 [1,9,6,0,0,4,8,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150561
  decide +kernel

theorem step88183 : Forces 13 101 10 [1,0,6,9,0,4,8,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step150562 : Forces 13 101 11 [1,0,6,0,9,4,8,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step426290 : Forces 13 101 15 [1,10,6,0,9,4,8,0,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426291 : Forces 13 101 15 [1,10,6,14,9,4,8,0,7,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step426292 : Forces 13 101 15 [1,10,6,0,9,4,8,14,7,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step426293 : Forces 13 101 15 [1,10,6,0,9,4,8,0,7,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step390689 : Forces 13 101 14 [1,10,6,0,9,4,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step426290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426292⟩, True.intro⟩, step426293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323639 : Forces 13 101 13 [1,10,6,0,9,4,8,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390689
  decide +kernel

theorem step229773 : Forces 13 101 12 [1,10,6,0,9,4,8,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323639
  decide +kernel

theorem step150563 : Forces 13 101 11 [1,10,6,0,9,4,8,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step229773
  decide +kernel

theorem step150564 : Forces 13 101 11 [1,0,6,10,9,4,8,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step150565 : Forces 13 101 11 [1,0,6,0,9,4,8,10,7,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0x64c5246290314718a3111c831a3082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step150566 : Forces 13 101 11 [1,0,6,0,9,4,8,0,7,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step88184 : Forces 13 101 10 [1,0,6,0,9,4,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step150562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150563⟩, True.intro⟩, step150564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150565⟩, True.intro⟩, step150566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150567 : Forces 13 101 11 [1,0,6,0,0,4,8,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step150568 : Forces 13 101 11 [1,10,6,0,0,4,8,9,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step150569 : Forces 13 101 11 [1,0,6,10,0,4,8,9,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step150570 : Forces 13 101 11 [1,0,6,0,10,4,8,9,7,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0x64c5246290314718a3111c831a3082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step150571 : Forces 13 101 11 [1,0,6,0,0,4,8,9,7,10,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step88185 : Forces 13 101 10 [1,0,6,0,0,4,8,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step150567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150568⟩, True.intro⟩, step150569⟩, step150570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88186 : Forces 13 101 10 [1,0,6,0,0,4,8,0,7,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42574 : Forces 13 101 9 [1,0,6,0,0,4,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step88181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88182⟩, True.intro⟩, step88183⟩, step88184⟩, True.intro⟩, True.intro⟩, step88185⟩, True.intro⟩, step88186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88187 : Forces 13 101 10 [1,0,6,0,0,4,0,8,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step88188 : Forces 13 101 10 [1,9,6,0,0,4,0,8,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step88189 : Forces 13 101 10 [1,0,6,9,0,4,0,8,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step150572 : Forces 13 101 11 [1,0,6,0,9,4,0,8,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step323640 : Forces 13 101 13 [1,10,6,0,9,4,0,8,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step323641 : Forces 13 101 13 [1,10,6,12,9,4,0,8,7,0,3,2] [] Required := by
  refine priced 42 [(4,p 0xc98a48c520992730839439c8),(1,p 0x1931491e39cc)] ?_
  decide +kernel

theorem step323642 : Forces 13 101 13 [1,10,6,0,9,4,12,8,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step323643 : Forces 13 101 13 [1,10,6,0,9,4,0,8,7,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229774 : Forces 13 101 12 [1,10,6,0,9,4,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step323640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323641⟩, True.intro⟩, True.intro⟩, step323642⟩, True.intro⟩, True.intro⟩, step323643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150573 : Forces 13 101 11 [1,10,6,0,9,4,0,8,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step229774
  decide +kernel

theorem step150574 : Forces 13 101 11 [1,0,6,10,9,4,0,8,7,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step150575 : Forces 13 101 11 [1,0,6,0,9,4,10,8,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f1883122082)] ?_
  decide +kernel

theorem step150576 : Forces 13 101 11 [1,0,6,0,9,4,0,8,7,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step88190 : Forces 13 101 10 [1,0,6,0,9,4,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step150572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150573⟩, True.intro⟩, step150574⟩, True.intro⟩, True.intro⟩, step150575⟩, True.intro⟩, True.intro⟩, step150576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150577 : Forces 13 101 11 [1,0,6,0,0,4,9,8,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step150578 : Forces 13 101 11 [1,10,6,0,0,4,9,8,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step229775 : Forces 13 101 12 [1,0,6,10,0,4,9,8,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step229776 : Forces 13 101 12 [1,11,6,10,0,4,9,8,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step229777 : Forces 13 101 12 [1,0,6,10,11,4,9,8,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step229778 : Forces 13 101 12 [1,0,6,10,0,4,9,8,7,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step150579 : Forces 13 101 11 [1,0,6,10,0,4,9,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step229775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step229776⟩, True.intro⟩, True.intro⟩, step229777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150580 : Forces 13 101 11 [1,0,6,0,10,4,9,8,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f1883122082)] ?_
  decide +kernel

theorem step150581 : Forces 13 101 11 [1,0,6,0,0,4,9,8,7,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step88191 : Forces 13 101 10 [1,0,6,0,0,4,9,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step150577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150578⟩, True.intro⟩, step150579⟩, step150580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88192 : Forces 13 101 10 [1,0,6,0,0,4,0,8,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step42575 : Forces 13 101 9 [1,0,6,0,0,4,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step88187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88188⟩, True.intro⟩, step88189⟩, step88190⟩, True.intro⟩, step88191⟩, True.intro⟩, True.intro⟩, step88192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42576 : Forces 13 101 9 [1,0,6,0,0,4,0,0,7,8,3,2] [] Required := by
  refine priced 10001 [(345,p 0xcaa49cc44f1c83122082),(172,p 0xaa641cc3cd1483122082),(173,p 0xaa241cc3cd10830e1882),(1207,p 0xa9e39cc34b10830e1882),(344,p 0x99e39cc34b10830e1882)] ?_
  decide +kernel

theorem step19194 : Forces 13 101 8 [1,0,6,0,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step42570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42571⟩, True.intro⟩, step42572⟩, step42573⟩, True.intro⟩, step42574⟩, step42575⟩, True.intro⟩, step42576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42577 : Forces 13 101 9 [1,0,6,0,0,4,0,0,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step42578 : Forces 13 101 9 [1,8,6,0,0,4,0,0,0,7,3,2] [] Required := by
  refine priced 10001 [(870,p 0x1955120e61e68841842082102),(434,p 0x5514473986962106),(1305,p 0x5514473986922106),(434,p 0x1544739c6922106),(435,p 0x4c8420314a)] ?_
  decide +kernel

theorem step88193 : Forces 13 101 10 [1,0,6,8,0,4,0,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e622394814a3162882),(1,p 0xca6990730f18a4122082),(1,p 0x9a688e730d14a40e1882)] ?_
  decide +kernel

theorem step88194 : Forces 13 101 10 [1,9,6,8,0,4,0,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step88195 : Forces 13 101 10 [1,0,6,8,9,4,0,0,0,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x6594c939841ca1ce4162882),(1,p 0x329a641cc1ce5122082),(1,p 0x134d11ce60e1882)] ?_
  decide +kernel

theorem step229779 : Forces 13 101 12 [1,0,6,8,0,4,9,0,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250622394814a3162882),(1,p 0x653250710830f18a4122082),(1,p 0x26990838d14a40e1882)] ?_
  decide +kernel

theorem step229780 : Forces 13 101 12 [1,11,6,8,0,4,9,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step229781 : Forces 13 101 12 [1,0,6,8,11,4,9,0,0,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c2105162882),(1,p 0xca64a0e2106122082),(1,p 0x4d321070e1882)] ?_
  decide +kernel

theorem step442271 : Forces 13 101 16 [1,0,6,8,0,4,9,11,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step442272 : Forces 13 101 16 [1,15,6,8,0,4,9,11,0,7,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step442273 : Forces 13 101 16 [1,0,6,8,15,4,9,11,0,7,3,2] [] Required := by
  refine priced 6 [(1,p 0x192928122082)] ?_
  decide +kernel

theorem step442274 : Forces 13 101 16 [1,0,6,8,0,4,9,11,15,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step426294 : Forces 13 101 15 [1,0,6,8,0,4,9,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step442271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step442272⟩, True.intro⟩, True.intro⟩, step442273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390690 : Forces 13 101 14 [1,0,6,8,0,4,9,11,0,7,3,2] [] Required := by
  refine advance 2 4 ?_ step426294
  decide +kernel

theorem step323644 : Forces 13 101 13 [1,0,6,8,0,4,9,11,0,7,3,2] [] Required := by
  refine advance 5 7 ?_ step390690
  decide +kernel

theorem step229782 : Forces 13 101 12 [1,0,6,8,0,4,9,11,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step323644
  decide +kernel

theorem step229783 : Forces 13 101 12 [1,0,6,8,0,4,9,0,11,7,3,2] [] Required := by
  refine priced 10001 [(366,p 0x32520e25062239481ca3122082),(122,p 0x26420e21061e314818a30e1882),(1829,p 0x990838d14a40e1882)] ?_
  decide +kernel

theorem step150582 : Forces 13 101 11 [1,0,6,8,0,4,9,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step229779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step229780⟩, True.intro⟩, True.intro⟩, step229781⟩, True.intro⟩, True.intro⟩, step229782⟩, step229783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88196 : Forces 13 101 10 [1,0,6,8,0,4,9,0,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step150582
  decide +kernel

theorem step229784 : Forces 13 101 12 [1,0,6,8,0,4,0,9,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step229785 : Forces 13 101 12 [1,11,6,8,0,4,0,9,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step229786 : Forces 13 101 12 [1,0,6,8,11,4,0,9,0,7,3,2] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x1294911ce60e1882),(357,p 0x39ce)] ?_
  decide +kernel

theorem step390691 : Forces 13 101 14 [1,0,6,8,0,4,11,9,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step390692 : Forces 13 101 14 [1,13,6,8,0,4,11,9,0,7,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step390693 : Forces 13 101 14 [1,0,6,8,13,4,11,9,0,7,3,2] [] Required := by
  refine priced 10002 [(714,p 0x3262502527162882),(715,p 0x192528122082)] ?_
  decide +kernel

theorem step390694 : Forces 13 101 14 [1,0,6,8,0,4,11,9,13,7,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step323645 : Forces 13 101 13 [1,0,6,8,0,4,11,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step390691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step390692⟩, True.intro⟩, True.intro⟩, step390693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229787 : Forces 13 101 12 [1,0,6,8,0,4,11,9,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step323645
  decide +kernel

theorem step229788 : Forces 13 101 12 [1,0,6,8,0,4,0,9,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step150583 : Forces 13 101 11 [1,0,6,8,0,4,0,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step229784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step229785⟩, True.intro⟩, True.intro⟩, step229786⟩, True.intro⟩, step229787⟩, True.intro⟩, step229788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88197 : Forces 13 101 10 [1,0,6,8,0,4,0,9,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step150583
  decide +kernel

theorem step88198 : Forces 13 101 10 [1,0,6,8,0,4,0,0,9,7,3,2] [] Required := by
  refine priced 10000 [(417,p 0x65524e61e394818a3122082),(416,p 0x55120e61e314818a3122082),(1250,p 0x2688e730d14a40e1882)] ?_
  decide +kernel

theorem step42579 : Forces 13 101 9 [1,0,6,8,0,4,0,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step88193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88194⟩, True.intro⟩, True.intro⟩, step88195⟩, True.intro⟩, step88196⟩, step88197⟩, step88198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42580 : Forces 13 101 9 [1,0,6,0,8,4,0,0,0,7,3,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step42581 : Forces 13 101 9 [1,0,6,0,0,4,8,0,0,7,3,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step88199 : Forces 13 101 10 [1,0,6,0,0,4,0,8,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step88200 : Forces 13 101 10 [1,9,6,0,0,4,0,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step229789 : Forces 13 101 12 [1,0,6,9,0,4,0,8,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step229790 : Forces 13 101 12 [1,11,6,9,0,4,0,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step229791 : Forces 13 101 12 [1,0,6,9,11,4,0,8,0,7,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step229792 : Forces 13 101 12 [1,0,6,9,0,4,11,8,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step229793 : Forces 13 101 12 [1,0,6,9,0,4,0,8,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step150584 : Forces 13 101 11 [1,0,6,9,0,4,0,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step229789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step229790⟩, True.intro⟩, True.intro⟩, step229791⟩, True.intro⟩, step229792⟩, True.intro⟩, step229793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88201 : Forces 13 101 10 [1,0,6,9,0,4,0,8,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step150584
  decide +kernel

theorem step229794 : Forces 13 101 12 [1,0,6,0,9,4,0,8,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step229795 : Forces 13 101 12 [1,11,6,0,9,4,0,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step229796 : Forces 13 101 12 [1,0,6,11,9,4,0,8,0,7,3,2] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x1294911ce60e1882),(357,p 0x39ce)] ?_
  decide +kernel

theorem step426295 : Forces 13 101 15 [1,0,6,0,9,4,11,8,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step426296 : Forces 13 101 15 [1,14,6,0,9,4,11,8,0,7,3,2] [] Required := by
  refine collision 0 2 5 7 15 ?_
  decide +kernel

theorem step426297 : Forces 13 101 15 [1,0,6,14,9,4,11,8,0,7,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step426298 : Forces 13 101 15 [1,0,6,0,9,4,11,8,14,7,3,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step390695 : Forces 13 101 14 [1,0,6,0,9,4,11,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step426295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step426296⟩, True.intro⟩, step426297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323646 : Forces 13 101 13 [1,0,6,0,9,4,11,8,0,7,3,2] [] Required := by
  refine advance 4 6 ?_ step390695
  decide +kernel

theorem step229797 : Forces 13 101 12 [1,0,6,0,9,4,11,8,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step323646
  decide +kernel

theorem step229798 : Forces 13 101 12 [1,0,6,0,9,4,0,8,11,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x1120e60e728d18830e1882),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step150585 : Forces 13 101 11 [1,0,6,0,9,4,0,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step229794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step229795⟩, True.intro⟩, step229796⟩, True.intro⟩, True.intro⟩, step229797⟩, True.intro⟩, step229798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88202 : Forces 13 101 10 [1,0,6,0,9,4,0,8,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step150585
  decide +kernel

theorem step88203 : Forces 13 101 10 [1,0,6,0,0,4,9,8,0,7,3,2] [] Required := by
  refine priced 3335 [(31,p 0xc98940c49c624c4d120831a3082),(216,p 0xc98940a49c4a4c44f1883122082),(432,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step88204 : Forces 13 101 10 [1,0,6,0,0,4,0,8,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step42582 : Forces 13 101 9 [1,0,6,0,0,4,0,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step88199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88200⟩, True.intro⟩, step88201⟩, step88202⟩, True.intro⟩, step88203⟩, True.intro⟩, step88204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42583 : Forces 13 101 9 [1,0,6,0,0,4,0,0,8,7,3,2] [] Required := by
  refine priced 10001 [(345,p 0xcaa49cc44f1c83122082),(172,p 0xaa641cc3cd1483122082),(173,p 0xaa241cc3cd10830e1882),(1207,p 0xa9e39cc34b10830e1882),(344,p 0x99e39cc34b10830e1882)] ?_
  decide +kernel

theorem step19195 : Forces 13 101 8 [1,0,6,0,0,4,0,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step42577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42578⟩, True.intro⟩, step42579⟩, step42580⟩, True.intro⟩, step42581⟩, step42582⟩, step42583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19196 : Forces 13 101 8 [1,0,0,6,0,4,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step88205 : Forces 13 101 10 [1,7,0,6,0,4,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step150586 : Forces 13 101 11 [1,7,9,6,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step150587 : Forces 13 101 11 [1,7,9,6,10,4,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step229799 : Forces 13 101 12 [1,7,9,6,0,4,10,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step229800 : Forces 13 101 12 [1,7,9,6,11,4,10,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step229801 : Forces 13 101 12 [1,7,9,6,0,4,10,11,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step323647 : Forces 13 101 13 [1,7,9,6,0,4,10,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323648 : Forces 13 101 13 [1,7,9,6,12,4,10,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step323649 : Forces 13 101 13 [1,7,9,6,0,4,10,12,11,0,3,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step323650 : Forces 13 101 13 [1,7,9,6,0,4,10,0,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229802 : Forces 13 101 12 [1,7,9,6,0,4,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step323647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323648⟩, True.intro⟩, True.intro⟩, step323649⟩, True.intro⟩, step323650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229803 : Forces 13 101 12 [1,7,9,6,0,4,10,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150588 : Forces 13 101 11 [1,7,9,6,0,4,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step229799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229800⟩, True.intro⟩, True.intro⟩, step229801⟩, step229802⟩, step229803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229804 : Forces 13 101 12 [1,7,9,6,0,4,0,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step229805 : Forces 13 101 12 [1,7,9,6,11,4,0,10,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step229806 : Forces 13 101 12 [1,7,9,6,0,4,11,10,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step323651 : Forces 13 101 13 [1,7,9,6,0,4,0,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323652 : Forces 13 101 13 [1,7,9,6,12,4,0,10,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step323653 : Forces 13 101 13 [1,7,9,6,0,4,12,10,11,0,3,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step323654 : Forces 13 101 13 [1,7,9,6,0,4,0,10,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229807 : Forces 13 101 12 [1,7,9,6,0,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step323651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323652⟩, True.intro⟩, step323653⟩, True.intro⟩, True.intro⟩, step323654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229808 : Forces 13 101 12 [1,7,9,6,0,4,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150589 : Forces 13 101 11 [1,7,9,6,0,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step229804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229805⟩, True.intro⟩, step229806⟩, True.intro⟩, step229807⟩, step229808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229809 : Forces 13 101 12 [1,7,9,6,0,4,0,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step229810 : Forces 13 101 12 [1,7,9,6,11,4,0,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step229811 : Forces 13 101 12 [1,7,9,6,0,4,11,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step323655 : Forces 13 101 13 [1,7,9,6,0,4,0,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323656 : Forces 13 101 13 [1,7,9,6,12,4,0,11,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step323657 : Forces 13 101 13 [1,7,9,6,0,4,12,11,10,0,3,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step323658 : Forces 13 101 13 [1,7,9,6,0,4,0,11,10,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229812 : Forces 13 101 12 [1,7,9,6,0,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step323655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323656⟩, True.intro⟩, step323657⟩, True.intro⟩, True.intro⟩, step323658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229813 : Forces 13 101 12 [1,7,9,6,0,4,0,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150590 : Forces 13 101 11 [1,7,9,6,0,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step229809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229810⟩, True.intro⟩, step229811⟩, step229812⟩, True.intro⟩, step229813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150591 : Forces 13 101 11 [1,7,9,6,0,4,0,0,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step88206 : Forces 13 101 10 [1,7,9,6,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150587⟩, True.intro⟩, step150588⟩, step150589⟩, step150590⟩, step150591⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
