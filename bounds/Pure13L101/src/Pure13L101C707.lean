import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65759 : Forces 13 101 10 [1,7,0,0,0,4,0,0,6,9,2,3] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step31063 : Forces 13 101 9 [1,0,7,0,0,4,0,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step120754 : Forces 13 101 11 [1,8,7,0,0,4,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step192423 : Forces 13 101 12 [1,8,7,10,0,4,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step192424 : Forces 13 101 12 [1,8,7,10,11,4,0,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step192425 : Forces 13 101 12 [1,8,7,10,0,4,11,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step192426 : Forces 13 101 12 [1,8,7,10,0,4,0,11,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step192427 : Forces 13 101 12 [1,8,7,10,0,4,0,0,6,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120755 : Forces 13 101 11 [1,8,7,10,0,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192424⟩, True.intro⟩, step192425⟩, step192426⟩, True.intro⟩, step192427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192428 : Forces 13 101 12 [1,8,7,0,10,4,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step192429 : Forces 13 101 12 [1,8,7,11,10,4,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(435,p 0x19314932992730839439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344839839ca)] ?_
  decide +kernel

theorem step192430 : Forces 13 101 12 [1,8,7,0,10,4,11,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step280663 : Forces 13 101 13 [1,8,7,0,10,4,0,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step280664 : Forces 13 101 13 [1,8,7,12,10,4,0,11,6,0,2,3] [] Required := by
  refine priced 41 [(3,p 0xc98a48c520992730939439c8),(1,p 0xc98a48c520992730839439c8),(1,p 0x192d491e39cc)] ?_
  decide +kernel

theorem step280665 : Forces 13 101 13 [1,8,7,0,10,4,12,11,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step280666 : Forces 13 101 13 [1,8,7,0,10,4,0,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192431 : Forces 13 101 12 [1,8,7,0,10,4,0,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step280663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280664⟩, True.intro⟩, True.intro⟩, step280665⟩, True.intro⟩, True.intro⟩, step280666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192432 : Forces 13 101 12 [1,8,7,0,10,4,0,0,6,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120756 : Forces 13 101 11 [1,8,7,0,10,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192429⟩, True.intro⟩, True.intro⟩, step192430⟩, step192431⟩, True.intro⟩, step192432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192433 : Forces 13 101 12 [1,8,7,0,0,4,10,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step280667 : Forces 13 101 13 [1,8,7,11,0,4,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step280668 : Forces 13 101 13 [1,8,7,11,12,4,10,0,6,0,2,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step280669 : Forces 13 101 13 [1,8,7,11,0,4,10,12,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step280670 : Forces 13 101 13 [1,8,7,11,0,4,10,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192434 : Forces 13 101 12 [1,8,7,11,0,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280668⟩, True.intro⟩, True.intro⟩, step280669⟩, True.intro⟩, step280670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192435 : Forces 13 101 12 [1,8,7,0,11,4,10,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step280671 : Forces 13 101 13 [1,8,7,0,0,4,10,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step280672 : Forces 13 101 13 [1,8,7,12,0,4,10,11,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step280673 : Forces 13 101 13 [1,8,7,0,12,4,10,11,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step280674 : Forces 13 101 13 [1,8,7,0,0,4,10,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192436 : Forces 13 101 12 [1,8,7,0,0,4,10,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step280671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280672⟩, step280673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192437 : Forces 13 101 12 [1,8,7,0,0,4,10,0,6,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120757 : Forces 13 101 11 [1,8,7,0,0,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192434⟩, step192435⟩, True.intro⟩, True.intro⟩, step192436⟩, True.intro⟩, step192437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120758 : Forces 13 101 11 [1,8,7,0,0,4,0,10,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step120759 : Forces 13 101 11 [1,8,7,0,0,4,0,0,6,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step65760 : Forces 13 101 10 [1,8,7,0,0,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120755⟩, step120756⟩, True.intro⟩, step120757⟩, step120758⟩, True.intro⟩, step120759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31064 : Forces 13 101 9 [1,8,7,0,0,4,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65760
  decide +kernel

theorem step31065 : Forces 13 101 9 [1,0,7,8,0,4,0,0,6,0,2,3] [] Required := by
  refine priced 7 [(1,p 0x32629255324e61e314818a3122082)] ?_
  decide +kernel

theorem step65761 : Forces 13 101 10 [1,0,7,0,8,4,0,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step192438 : Forces 13 101 12 [1,9,7,0,8,4,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step192439 : Forces 13 101 12 [1,9,7,11,8,4,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step364123 : Forces 13 101 14 [1,9,7,0,8,4,11,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364124 : Forces 13 101 14 [1,9,7,13,8,4,11,0,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step411688 : Forces 13 101 15 [1,9,7,0,8,4,11,13,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411689 : Forces 13 101 15 [1,9,7,14,8,4,11,13,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step411690 : Forces 13 101 15 [1,9,7,0,8,4,11,13,6,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step364125 : Forces 13 101 14 [1,9,7,0,8,4,11,13,6,0,2,3] [] Required := by
  refine splitGap ?_ step411688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364126 : Forces 13 101 14 [1,9,7,0,8,4,11,0,6,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step280675 : Forces 13 101 13 [1,9,7,0,8,4,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364125⟩, True.intro⟩, step364126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192440 : Forces 13 101 12 [1,9,7,0,8,4,11,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step280675
  decide +kernel

theorem step192441 : Forces 13 101 12 [1,9,7,0,8,4,0,11,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step192442 : Forces 13 101 12 [1,9,7,0,8,4,0,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120760 : Forces 13 101 11 [1,9,7,0,8,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192439⟩, True.intro⟩, True.intro⟩, step192440⟩, step192441⟩, True.intro⟩, step192442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65762 : Forces 13 101 10 [1,9,7,0,8,4,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120760
  decide +kernel

theorem step65763 : Forces 13 101 10 [1,0,7,9,8,4,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step120761 : Forces 13 101 11 [1,0,7,0,8,4,9,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step411691 : Forces 13 101 15 [1,10,7,0,8,4,9,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411692 : Forces 13 101 15 [1,10,7,14,8,4,9,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step435617 : Forces 13 101 16 [1,10,7,0,8,4,9,14,6,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step435618 : Forces 13 101 16 [1,10,7,15,8,4,9,14,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step435619 : Forces 13 101 16 [1,10,7,0,8,4,9,14,6,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step411693 : Forces 13 101 15 [1,10,7,0,8,4,9,14,6,0,2,3] [] Required := by
  refine splitGap ?_ step435617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411694 : Forces 13 101 15 [1,10,7,0,8,4,9,0,6,14,2,3] [] Required := by
  refine priced 8 [(1,p 0x1321071a2106),(1,p 0x4c841c2908),(1,p 0x94202908)] ?_
  decide +kernel

theorem step364127 : Forces 13 101 14 [1,10,7,0,8,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step411691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411693⟩, True.intro⟩, step411694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280676 : Forces 13 101 13 [1,10,7,0,8,4,9,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364127
  decide +kernel

theorem step192443 : Forces 13 101 12 [1,10,7,0,8,4,9,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step280676
  decide +kernel

theorem step120762 : Forces 13 101 11 [1,10,7,0,8,4,9,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step192443
  decide +kernel

theorem step120763 : Forces 13 101 11 [1,0,7,10,8,4,9,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step120764 : Forces 13 101 11 [1,0,7,0,8,4,9,10,6,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120765 : Forces 13 101 11 [1,0,7,0,8,4,9,0,6,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step65764 : Forces 13 101 10 [1,0,7,0,8,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120762⟩, True.intro⟩, step120763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120764⟩, True.intro⟩, step120765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65765 : Forces 13 101 10 [1,0,7,0,8,4,0,9,6,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step65766 : Forces 13 101 10 [1,0,7,0,8,4,0,0,6,9,2,3] [] Required := by
  refine priced 9998 [(135,p 0x6592ce61272911c831a3082),(1216,p 0x4d11ce60e728d14830e1882),(946,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step31066 : Forces 13 101 9 [1,0,7,0,8,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65762⟩, True.intro⟩, step65763⟩, True.intro⟩, True.intro⟩, step65764⟩, step65765⟩, True.intro⟩, step65766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65767 : Forces 13 101 10 [1,0,7,0,0,4,8,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step192444 : Forces 13 101 12 [1,9,7,0,0,4,8,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step192445 : Forces 13 101 12 [1,9,7,11,0,4,8,0,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step364128 : Forces 13 101 14 [1,9,7,0,11,4,8,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364129 : Forces 13 101 14 [1,9,7,13,11,4,8,0,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step411695 : Forces 13 101 15 [1,9,7,0,11,4,8,13,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411696 : Forces 13 101 15 [1,9,7,14,11,4,8,13,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step411697 : Forces 13 101 15 [1,9,7,0,11,4,8,13,6,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step364130 : Forces 13 101 14 [1,9,7,0,11,4,8,13,6,0,2,3] [] Required := by
  refine splitGap ?_ step411695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364131 : Forces 13 101 14 [1,9,7,0,11,4,8,0,6,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step280677 : Forces 13 101 13 [1,9,7,0,11,4,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364130⟩, True.intro⟩, step364131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192446 : Forces 13 101 12 [1,9,7,0,11,4,8,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step280677
  decide +kernel

theorem step192447 : Forces 13 101 12 [1,9,7,0,0,4,8,11,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step192448 : Forces 13 101 12 [1,9,7,0,0,4,8,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120766 : Forces 13 101 11 [1,9,7,0,0,4,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192445⟩, step192446⟩, True.intro⟩, True.intro⟩, step192447⟩, True.intro⟩, step192448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65768 : Forces 13 101 10 [1,9,7,0,0,4,8,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120766
  decide +kernel

theorem step65769 : Forces 13 101 10 [1,0,7,9,0,4,8,0,6,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step120767 : Forces 13 101 11 [1,0,7,0,9,4,8,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step411698 : Forces 13 101 15 [1,10,7,0,9,4,8,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411699 : Forces 13 101 15 [1,10,7,14,9,4,8,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step435620 : Forces 13 101 16 [1,10,7,0,9,4,8,14,6,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step435621 : Forces 13 101 16 [1,10,7,15,9,4,8,14,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step435622 : Forces 13 101 16 [1,10,7,0,9,4,8,14,6,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step411700 : Forces 13 101 15 [1,10,7,0,9,4,8,14,6,0,2,3] [] Required := by
  refine splitGap ?_ step435620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411701 : Forces 13 101 15 [1,10,7,0,9,4,8,0,6,14,2,3] [] Required := by
  refine priced 8 [(1,p 0x1321071a2106),(1,p 0x4c841c2908),(1,p 0x94202908)] ?_
  decide +kernel

theorem step364132 : Forces 13 101 14 [1,10,7,0,9,4,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step411698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411700⟩, True.intro⟩, step411701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280678 : Forces 13 101 13 [1,10,7,0,9,4,8,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step364132
  decide +kernel

theorem step192449 : Forces 13 101 12 [1,10,7,0,9,4,8,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step280678
  decide +kernel

theorem step120768 : Forces 13 101 11 [1,10,7,0,9,4,8,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step192449
  decide +kernel

theorem step120769 : Forces 13 101 11 [1,0,7,10,9,4,8,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step120770 : Forces 13 101 11 [1,0,7,0,9,4,8,10,6,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120771 : Forces 13 101 11 [1,0,7,0,9,4,8,0,6,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65770 : Forces 13 101 10 [1,0,7,0,9,4,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120768⟩, True.intro⟩, step120769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120770⟩, True.intro⟩, step120771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120772 : Forces 13 101 11 [1,0,7,0,0,4,8,9,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step120773 : Forces 13 101 11 [1,10,7,0,0,4,8,9,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step120774 : Forces 13 101 11 [1,0,7,10,0,4,8,9,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step120775 : Forces 13 101 11 [1,0,7,0,10,4,8,9,6,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120776 : Forces 13 101 11 [1,0,7,0,0,4,8,9,6,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step65771 : Forces 13 101 10 [1,0,7,0,0,4,8,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step120772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120773⟩, True.intro⟩, step120774⟩, step120775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65772 : Forces 13 101 10 [1,0,7,0,0,4,8,0,6,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step31067 : Forces 13 101 9 [1,0,7,0,0,4,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65768⟩, True.intro⟩, step65769⟩, step65770⟩, True.intro⟩, True.intro⟩, step65771⟩, True.intro⟩, step65772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65773 : Forces 13 101 10 [1,0,7,0,0,4,0,8,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step192450 : Forces 13 101 12 [1,9,7,0,0,4,0,8,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step280679 : Forces 13 101 13 [1,9,7,11,0,4,0,8,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step280680 : Forces 13 101 13 [1,9,7,11,12,4,0,8,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step280681 : Forces 13 101 13 [1,9,7,11,0,4,12,8,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step280682 : Forces 13 101 13 [1,9,7,11,0,4,0,8,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192451 : Forces 13 101 12 [1,9,7,11,0,4,0,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step280679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280680⟩, True.intro⟩, step280681⟩, True.intro⟩, True.intro⟩, step280682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280683 : Forces 13 101 13 [1,9,7,0,11,4,0,8,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step280684 : Forces 13 101 13 [1,9,7,12,11,4,0,8,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step280685 : Forces 13 101 13 [1,9,7,0,11,4,12,8,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step280686 : Forces 13 101 13 [1,9,7,0,11,4,0,8,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192452 : Forces 13 101 12 [1,9,7,0,11,4,0,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step280683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280684⟩, True.intro⟩, True.intro⟩, step280685⟩, True.intro⟩, True.intro⟩, step280686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280687 : Forces 13 101 13 [1,9,7,0,0,4,11,8,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step280688 : Forces 13 101 13 [1,9,7,12,0,4,11,8,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step280689 : Forces 13 101 13 [1,9,7,0,12,4,11,8,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step280690 : Forces 13 101 13 [1,9,7,0,0,4,11,8,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192453 : Forces 13 101 12 [1,9,7,0,0,4,11,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step280687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280688⟩, step280689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192454 : Forces 13 101 12 [1,9,7,0,0,4,0,8,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120777 : Forces 13 101 11 [1,9,7,0,0,4,0,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step192450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192451⟩, step192452⟩, True.intro⟩, step192453⟩, True.intro⟩, True.intro⟩, step192454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65774 : Forces 13 101 10 [1,9,7,0,0,4,0,8,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120777
  decide +kernel

theorem step65775 : Forces 13 101 10 [1,0,7,9,0,4,0,8,6,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x19314916a41324e61e314818a3122082),(715,p 0xc98a49324e61e314818a3122082)] ?_
  decide +kernel

theorem step65776 : Forces 13 101 10 [1,0,7,0,9,4,0,8,6,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step120778 : Forces 13 101 11 [1,0,7,0,0,4,9,8,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step120779 : Forces 13 101 11 [1,10,7,0,0,4,9,8,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step120780 : Forces 13 101 11 [1,0,7,10,0,4,9,8,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step120781 : Forces 13 101 11 [1,0,7,0,10,4,9,8,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step120782 : Forces 13 101 11 [1,0,7,0,0,4,9,8,6,10,2,3] [] Required := by
  refine collision 5 8 8 12 21 ?_
  decide +kernel

theorem step65777 : Forces 13 101 10 [1,0,7,0,0,4,9,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step120778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120779⟩, True.intro⟩, step120780⟩, step120781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65778 : Forces 13 101 10 [1,0,7,0,0,4,0,8,6,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step31068 : Forces 13 101 9 [1,0,7,0,0,4,0,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step65773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65774⟩, True.intro⟩, step65775⟩, step65776⟩, True.intro⟩, step65777⟩, True.intro⟩, True.intro⟩, step65778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31069 : Forces 13 101 9 [1,0,7,0,0,4,0,0,6,8,2,3] [] Required := by
  refine priced 10000 [(102,p 0xcae49cc44f1c83122082),(306,p 0xca641cc3cd1883122082),(408,p 0x9a641cc3cd1483122082),(102,p 0x9a641cc3cd1083122082),(102,p 0x9a241cc3cd10830e1882),(307,p 0x9a241cc34d10830e1882),(714,p 0x2688e730d14840e1882)] ?_
  decide +kernel

theorem step14146 : Forces 13 101 8 [1,0,7,0,0,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step31063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31064⟩, True.intro⟩, step31065⟩, step31066⟩, True.intro⟩, step31067⟩, step31068⟩, True.intro⟩, step31069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31070 : Forces 13 101 9 [1,0,0,7,0,4,0,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step120783 : Forces 13 101 11 [1,8,0,7,0,4,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step192455 : Forces 13 101 12 [1,8,10,7,0,4,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step192456 : Forces 13 101 12 [1,8,10,7,11,4,0,0,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step280691 : Forces 13 101 13 [1,8,10,7,0,4,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step280692 : Forces 13 101 13 [1,8,10,7,12,4,11,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step280693 : Forces 13 101 13 [1,8,10,7,0,4,11,12,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step280694 : Forces 13 101 13 [1,8,10,7,0,4,11,0,6,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step192457 : Forces 13 101 12 [1,8,10,7,0,4,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280692⟩, True.intro⟩, True.intro⟩, step280693⟩, True.intro⟩, step280694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192458 : Forces 13 101 12 [1,8,10,7,0,4,0,11,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step192459 : Forces 13 101 12 [1,8,10,7,0,4,0,0,6,11,2,3] [] Required := by
  refine collision 0 3 8 11 19 ?_
  decide +kernel

theorem step120784 : Forces 13 101 11 [1,8,10,7,0,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192456⟩, True.intro⟩, step192457⟩, step192458⟩, True.intro⟩, step192459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192460 : Forces 13 101 12 [1,8,0,7,10,4,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step192461 : Forces 13 101 12 [1,8,11,7,10,4,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step280695 : Forces 13 101 13 [1,8,0,7,10,4,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step280696 : Forces 13 101 13 [1,8,12,7,10,4,11,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step280697 : Forces 13 101 13 [1,8,0,7,10,4,11,12,6,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c5a8c3c618830c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step280698 : Forces 13 101 13 [1,8,0,7,10,4,11,0,6,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192462 : Forces 13 101 12 [1,8,0,7,10,4,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280697⟩, True.intro⟩, step280698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192463 : Forces 13 101 12 [1,8,0,7,10,4,0,11,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step192464 : Forces 13 101 12 [1,8,0,7,10,4,0,0,6,11,2,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step120785 : Forces 13 101 11 [1,8,0,7,10,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192462⟩, step192463⟩, True.intro⟩, step192464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192465 : Forces 13 101 12 [1,8,0,7,0,4,10,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step280699 : Forces 13 101 13 [1,8,11,7,0,4,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step280700 : Forces 13 101 13 [1,8,11,7,12,4,10,0,6,0,2,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step280701 : Forces 13 101 13 [1,8,11,7,0,4,10,12,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step280702 : Forces 13 101 13 [1,8,11,7,0,4,10,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192466 : Forces 13 101 12 [1,8,11,7,0,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280700⟩, True.intro⟩, True.intro⟩, step280701⟩, True.intro⟩, step280702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280703 : Forces 13 101 13 [1,8,0,7,11,4,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step280704 : Forces 13 101 13 [1,8,12,7,11,4,10,0,6,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step280705 : Forces 13 101 13 [1,8,0,7,11,4,10,12,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step280706 : Forces 13 101 13 [1,8,0,7,11,4,10,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192467 : Forces 13 101 12 [1,8,0,7,11,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280705⟩, True.intro⟩, step280706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280707 : Forces 13 101 13 [1,8,0,7,0,4,10,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280708 : Forces 13 101 13 [1,8,12,7,0,4,10,11,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step280709 : Forces 13 101 13 [1,8,0,7,12,4,10,11,6,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c5a8c3c618830c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step280710 : Forces 13 101 13 [1,8,0,7,0,4,10,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192468 : Forces 13 101 12 [1,8,0,7,0,4,10,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step280707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280708⟩, True.intro⟩, step280709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192469 : Forces 13 101 12 [1,8,0,7,0,4,10,0,6,11,2,3] [] Required := by
  refine priced 9999 [(278,p 0x324a0e25061e394824418820c2),(833,p 0x2a4a0e21061e314824418820c2),(833,p 0x1321071e314824318818c2)] ?_
  decide +kernel

theorem step120786 : Forces 13 101 11 [1,8,0,7,0,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192466⟩, True.intro⟩, step192467⟩, True.intro⟩, True.intro⟩, step192468⟩, True.intro⟩, step192469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192470 : Forces 13 101 12 [1,8,0,7,0,4,0,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step280711 : Forces 13 101 13 [1,8,11,7,0,4,0,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step280712 : Forces 13 101 13 [1,8,11,7,12,4,0,10,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step280713 : Forces 13 101 13 [1,8,11,7,0,4,12,10,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step280714 : Forces 13 101 13 [1,8,11,7,0,4,0,10,6,12,2,3] [] Required := by
  refine collision 0 3 8 11 20 ?_
  decide +kernel

theorem step192471 : Forces 13 101 12 [1,8,11,7,0,4,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step280711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280712⟩, True.intro⟩, step280713⟩, True.intro⟩, True.intro⟩, step280714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280715 : Forces 13 101 13 [1,8,0,7,11,4,0,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step280716 : Forces 13 101 13 [1,8,12,7,11,4,0,10,6,0,2,3] [] Required := by
  refine priced 41 [(3,p 0xc98a48c520992730939439c8),(1,p 0xc98a48c520992730839439c8),(1,p 0x192d491e39cc)] ?_
  decide +kernel

theorem step280717 : Forces 13 101 13 [1,8,0,7,11,4,12,10,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step280718 : Forces 13 101 13 [1,8,0,7,11,4,0,10,6,12,2,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step192472 : Forces 13 101 12 [1,8,0,7,11,4,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step280715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280717⟩, True.intro⟩, True.intro⟩, step280718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280719 : Forces 13 101 13 [1,8,0,7,0,4,11,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280720 : Forces 13 101 13 [1,8,12,7,0,4,11,10,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step280721 : Forces 13 101 13 [1,8,0,7,12,4,11,10,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step280722 : Forces 13 101 13 [1,8,0,7,0,4,11,10,6,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step192473 : Forces 13 101 12 [1,8,0,7,0,4,11,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step280719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280720⟩, True.intro⟩, step280721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192474 : Forces 13 101 12 [1,8,0,7,0,4,0,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step120787 : Forces 13 101 11 [1,8,0,7,0,4,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step192470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192471⟩, True.intro⟩, step192472⟩, True.intro⟩, step192473⟩, True.intro⟩, True.intro⟩, step192474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120788 : Forces 13 101 11 [1,8,0,7,0,4,0,0,6,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x5d320e61e314824418820c2),(715,p 0x4d120e61e314824318818c2),(714,p 0x4d11ce61a314824318818c2)] ?_
  decide +kernel

theorem step65779 : Forces 13 101 10 [1,8,0,7,0,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120784⟩, True.intro⟩, step120785⟩, True.intro⟩, step120786⟩, step120787⟩, True.intro⟩, step120788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31071 : Forces 13 101 9 [1,8,0,7,0,4,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65779
  decide +kernel

theorem step31072 : Forces 13 101 9 [1,0,8,7,0,4,0,0,6,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925d324e61e314818a3122082),(715,p 0x3262924d324e61e314818a3122082)] ?_
  decide +kernel

theorem step65780 : Forces 13 101 10 [1,0,0,7,8,4,0,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step192475 : Forces 13 101 12 [1,9,0,7,8,4,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step192476 : Forces 13 101 12 [1,9,11,7,8,4,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step192477 : Forces 13 101 12 [1,9,0,7,8,4,11,0,6,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step192478 : Forces 13 101 12 [1,9,0,7,8,4,0,11,6,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c834518828c2),(555,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step192479 : Forces 13 101 12 [1,9,0,7,8,4,0,0,6,11,2,3] [] Required := by
  refine collision 3 6 8 11 19 ?_
  decide +kernel

theorem step120789 : Forces 13 101 11 [1,9,0,7,8,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192477⟩, step192478⟩, True.intro⟩, step192479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65781 : Forces 13 101 10 [1,9,0,7,8,4,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120789
  decide +kernel

theorem step65782 : Forces 13 101 10 [1,0,9,7,8,4,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step65783 : Forces 13 101 10 [1,0,0,7,8,4,9,0,6,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step65784 : Forces 13 101 10 [1,0,0,7,8,4,0,9,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step65785 : Forces 13 101 10 [1,0,0,7,8,4,0,0,6,9,2,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step31073 : Forces 13 101 9 [1,0,0,7,8,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65781⟩, step65782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65783⟩, step65784⟩, True.intro⟩, step65785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31074 : Forces 13 101 9 [1,0,0,7,0,4,8,0,6,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step65786 : Forces 13 101 10 [1,0,0,7,0,4,0,8,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step192480 : Forces 13 101 12 [1,9,0,7,0,4,0,8,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step280723 : Forces 13 101 13 [1,9,11,7,0,4,0,8,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step280724 : Forces 13 101 13 [1,9,11,7,12,4,0,8,6,0,2,3] [] Required := by
  refine priced 41 [(3,p 0xc98a48c520992730939439c8),(1,p 0xc98a48c520992730839439c8),(1,p 0x192d491e39cc)] ?_
  decide +kernel

theorem step280725 : Forces 13 101 13 [1,9,11,7,0,4,12,8,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step280726 : Forces 13 101 13 [1,9,11,7,0,4,0,8,6,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step192481 : Forces 13 101 12 [1,9,11,7,0,4,0,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step280723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280724⟩, True.intro⟩, step280725⟩, True.intro⟩, True.intro⟩, step280726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192482 : Forces 13 101 12 [1,9,0,7,11,4,0,8,6,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c834518828c2),(555,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step192483 : Forces 13 101 12 [1,9,0,7,0,4,11,8,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x326292314822394834418820c2)] ?_
  decide +kernel

theorem step192484 : Forces 13 101 12 [1,9,0,7,0,4,0,8,6,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step120790 : Forces 13 101 11 [1,9,0,7,0,4,0,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step192480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192481⟩, True.intro⟩, step192482⟩, True.intro⟩, step192483⟩, True.intro⟩, True.intro⟩, step192484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65787 : Forces 13 101 10 [1,9,0,7,0,4,0,8,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120790
  decide +kernel

theorem step65788 : Forces 13 101 10 [1,0,9,7,0,4,0,8,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e622394818a3122082)] ?_
  decide +kernel

theorem step65789 : Forces 13 101 10 [1,0,0,7,9,4,0,8,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61072873905962882)] ?_
  decide +kernel

theorem step65790 : Forces 13 101 10 [1,0,0,7,0,4,9,8,6,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step65791 : Forces 13 101 10 [1,0,0,7,0,4,0,8,6,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step31075 : Forces 13 101 9 [1,0,0,7,0,4,0,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step65786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65787⟩, step65788⟩, True.intro⟩, step65789⟩, True.intro⟩, step65790⟩, True.intro⟩, True.intro⟩, step65791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31076 : Forces 13 101 9 [1,0,0,7,0,4,0,0,6,8,2,3] [] Required := by
  refine priced 10001 [(857,p 0xca641cc3c72905922082),(572,p 0x9a641cc3c62904922082),(285,p 0x89e39cc34629038a1082)] ?_
  decide +kernel

theorem step14147 : Forces 13 101 8 [1,0,0,7,0,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step31070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31071⟩, step31072⟩, True.intro⟩, step31073⟩, True.intro⟩, step31074⟩, step31075⟩, True.intro⟩, step31076⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
