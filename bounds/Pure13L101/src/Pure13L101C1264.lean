import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step79174 : Forces 13 101 10 [1,7,0,0,0,3,0,0,5,9,4,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step37607 : Forces 13 101 9 [1,0,7,0,0,3,0,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step139591 : Forces 13 101 11 [1,8,7,0,0,3,0,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step216835 : Forces 13 101 12 [1,8,7,10,0,3,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step216836 : Forces 13 101 12 [1,8,7,10,11,3,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(182,p 0x32629265524e612728839039c6),(545,p 0x19314932992730939439c8),(546,p 0xc98a49344739839ca)] ?_
  decide +kernel

theorem step309671 : Forces 13 101 13 [1,8,7,10,0,3,11,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step309672 : Forces 13 101 13 [1,8,7,10,12,3,11,0,5,0,4,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step309673 : Forces 13 101 13 [1,8,7,10,0,3,11,12,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step309674 : Forces 13 101 13 [1,8,7,10,0,3,11,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step216837 : Forces 13 101 12 [1,8,7,10,0,3,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309672⟩, True.intro⟩, True.intro⟩, step309673⟩, True.intro⟩, step309674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216838 : Forces 13 101 12 [1,8,7,10,0,3,0,11,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step216839 : Forces 13 101 12 [1,8,7,10,0,3,0,0,5,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step139592 : Forces 13 101 11 [1,8,7,10,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216836⟩, True.intro⟩, step216837⟩, step216838⟩, True.intro⟩, step216839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216840 : Forces 13 101 12 [1,8,7,0,10,3,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step216841 : Forces 13 101 12 [1,8,7,11,10,3,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(182,p 0x32629265524e612728839039c6),(545,p 0x19314932992730939439c8),(546,p 0xc98a49344739839ca)] ?_
  decide +kernel

theorem step309675 : Forces 13 101 13 [1,8,7,0,10,3,11,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step309676 : Forces 13 101 13 [1,8,7,12,10,3,11,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step450713 : Forces 13 101 19 [1,8,7,0,10,3,11,12,5,0,4,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450714 : Forces 13 101 19 [1,8,7,18,10,3,11,12,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 28 ?_
  decide +kernel

theorem step450715 : Forces 13 101 19 [1,8,7,0,10,3,11,12,5,18,4,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step450025 : Forces 13 101 18 [1,8,7,0,10,3,11,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step450713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447288 : Forces 13 101 17 [1,8,7,0,10,3,11,12,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step450025
  decide +kernel

theorem step439556 : Forces 13 101 16 [1,8,7,0,10,3,11,12,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step447288
  decide +kernel

theorem step420725 : Forces 13 101 15 [1,8,7,0,10,3,11,12,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step439556
  decide +kernel

theorem step381404 : Forces 13 101 14 [1,8,7,0,10,3,11,12,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step420725
  decide +kernel

theorem step309677 : Forces 13 101 13 [1,8,7,0,10,3,11,12,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step381404
  decide +kernel

theorem step309678 : Forces 13 101 13 [1,8,7,0,10,3,11,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step216842 : Forces 13 101 12 [1,8,7,0,10,3,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309677⟩, True.intro⟩, step309678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216843 : Forces 13 101 12 [1,8,7,0,10,3,0,11,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step216844 : Forces 13 101 12 [1,8,7,0,10,3,0,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step139593 : Forces 13 101 11 [1,8,7,0,10,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216841⟩, True.intro⟩, True.intro⟩, step216842⟩, step216843⟩, True.intro⟩, step216844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216845 : Forces 13 101 12 [1,8,7,0,0,3,10,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step309679 : Forces 13 101 13 [1,8,7,11,0,3,10,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step309680 : Forces 13 101 13 [1,8,7,11,12,3,10,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step309681 : Forces 13 101 13 [1,8,7,11,0,3,10,12,5,0,4,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step309682 : Forces 13 101 13 [1,8,7,11,0,3,10,0,5,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step216846 : Forces 13 101 12 [1,8,7,11,0,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309680⟩, True.intro⟩, True.intro⟩, step309681⟩, True.intro⟩, step309682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309683 : Forces 13 101 13 [1,8,7,0,11,3,10,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step309684 : Forces 13 101 13 [1,8,7,12,11,3,10,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step450716 : Forces 13 101 19 [1,8,7,0,11,3,10,12,5,0,4,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450717 : Forces 13 101 19 [1,8,7,18,11,3,10,12,5,0,4,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step450718 : Forces 13 101 19 [1,8,7,0,11,3,10,12,5,18,4,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step450026 : Forces 13 101 18 [1,8,7,0,11,3,10,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step450716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447289 : Forces 13 101 17 [1,8,7,0,11,3,10,12,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step450026
  decide +kernel

theorem step439557 : Forces 13 101 16 [1,8,7,0,11,3,10,12,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step447289
  decide +kernel

theorem step420726 : Forces 13 101 15 [1,8,7,0,11,3,10,12,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step439557
  decide +kernel

theorem step381405 : Forces 13 101 14 [1,8,7,0,11,3,10,12,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step420726
  decide +kernel

theorem step309685 : Forces 13 101 13 [1,8,7,0,11,3,10,12,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step381405
  decide +kernel

theorem step309686 : Forces 13 101 13 [1,8,7,0,11,3,10,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step216847 : Forces 13 101 12 [1,8,7,0,11,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309685⟩, True.intro⟩, step309686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216848 : Forces 13 101 12 [1,8,7,0,0,3,10,11,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step216849 : Forces 13 101 12 [1,8,7,0,0,3,10,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step139594 : Forces 13 101 11 [1,8,7,0,0,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216846⟩, step216847⟩, True.intro⟩, True.intro⟩, step216848⟩, True.intro⟩, step216849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139595 : Forces 13 101 11 [1,8,7,0,0,3,0,10,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step139596 : Forces 13 101 11 [1,8,7,0,0,3,0,0,5,10,4,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step79175 : Forces 13 101 10 [1,8,7,0,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step139591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139592⟩, step139593⟩, True.intro⟩, step139594⟩, step139595⟩, True.intro⟩, step139596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37608 : Forces 13 101 9 [1,8,7,0,0,3,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step79175
  decide +kernel

theorem step37609 : Forces 13 101 9 [1,0,7,8,0,3,0,0,5,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x32629255324e61e314818a3122082)] ?_
  decide +kernel

theorem step79176 : Forces 13 101 10 [1,0,7,0,8,3,0,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step309687 : Forces 13 101 13 [1,9,7,0,8,3,0,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step309688 : Forces 13 101 13 [1,9,7,12,8,3,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step381406 : Forces 13 101 14 [1,9,7,0,8,3,12,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step381407 : Forces 13 101 14 [1,9,7,13,8,3,12,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step420727 : Forces 13 101 15 [1,9,7,0,8,3,12,13,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step420728 : Forces 13 101 15 [1,9,7,14,8,3,12,13,5,0,4,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step420729 : Forces 13 101 15 [1,9,7,0,8,3,12,13,5,14,4,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step381408 : Forces 13 101 14 [1,9,7,0,8,3,12,13,5,0,4,2] [] Required := by
  refine splitGap ?_ step420727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381409 : Forces 13 101 14 [1,9,7,0,8,3,12,0,5,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step309689 : Forces 13 101 13 [1,9,7,0,8,3,12,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step381406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381408⟩, True.intro⟩, step381409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309690 : Forces 13 101 13 [1,9,7,0,8,3,0,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step309691 : Forces 13 101 13 [1,9,7,0,8,3,0,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216850 : Forces 13 101 12 [1,9,7,0,8,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309688⟩, True.intro⟩, True.intro⟩, step309689⟩, step309690⟩, True.intro⟩, step309691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139597 : Forces 13 101 11 [1,9,7,0,8,3,0,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step216850
  decide +kernel

theorem step79177 : Forces 13 101 10 [1,9,7,0,8,3,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139597
  decide +kernel

theorem step79178 : Forces 13 101 10 [1,0,7,9,8,3,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step139598 : Forces 13 101 11 [1,0,7,0,8,3,9,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step139599 : Forces 13 101 11 [1,10,7,0,8,3,9,0,5,0,4,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step139600 : Forces 13 101 11 [1,0,7,10,8,3,9,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step139601 : Forces 13 101 11 [1,0,7,0,8,3,9,10,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x19314914a40f1883122082),(1,p 0xc98a48d10830e1882)] ?_
  decide +kernel

theorem step139602 : Forces 13 101 11 [1,0,7,0,8,3,9,0,5,10,4,2] [] Required := by
  refine priced 10 [(2,p 0x13210710830d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step79179 : Forces 13 101 10 [1,0,7,0,8,3,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step139598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139599⟩, True.intro⟩, step139600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139601⟩, True.intro⟩, step139602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79180 : Forces 13 101 10 [1,0,7,0,8,3,0,9,5,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e612728d1883162882),(555,p 0x19314918a41324e612728d1883122082),(1111,p 0xa1082)] ?_
  decide +kernel

theorem step79181 : Forces 13 101 10 [1,0,7,0,8,3,0,0,5,9,4,2] [] Required := by
  refine priced 4 [(1,p 0x5511ce60e728d10830e1882)] ?_
  decide +kernel

theorem step37610 : Forces 13 101 9 [1,0,7,0,8,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step79176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79177⟩, True.intro⟩, step79178⟩, True.intro⟩, True.intro⟩, step79179⟩, step79180⟩, True.intro⟩, step79181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79182 : Forces 13 101 10 [1,0,7,0,0,3,8,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step309692 : Forces 13 101 13 [1,9,7,0,0,3,8,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step309693 : Forces 13 101 13 [1,9,7,12,0,3,8,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step381410 : Forces 13 101 14 [1,9,7,0,12,3,8,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step381411 : Forces 13 101 14 [1,9,7,13,12,3,8,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step420730 : Forces 13 101 15 [1,9,7,0,12,3,8,13,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step420731 : Forces 13 101 15 [1,9,7,14,12,3,8,13,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step420732 : Forces 13 101 15 [1,9,7,0,12,3,8,13,5,14,4,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step381412 : Forces 13 101 14 [1,9,7,0,12,3,8,13,5,0,4,2] [] Required := by
  refine splitGap ?_ step420730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381413 : Forces 13 101 14 [1,9,7,0,12,3,8,0,5,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step309694 : Forces 13 101 13 [1,9,7,0,12,3,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step381410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381412⟩, True.intro⟩, step381413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309695 : Forces 13 101 13 [1,9,7,0,0,3,8,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step309696 : Forces 13 101 13 [1,9,7,0,0,3,8,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216851 : Forces 13 101 12 [1,9,7,0,0,3,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309693⟩, step309694⟩, True.intro⟩, True.intro⟩, step309695⟩, True.intro⟩, step309696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139603 : Forces 13 101 11 [1,9,7,0,0,3,8,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step216851
  decide +kernel

theorem step79183 : Forces 13 101 10 [1,9,7,0,0,3,8,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139603
  decide +kernel

theorem step79184 : Forces 13 101 10 [1,0,7,9,0,3,8,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step139604 : Forces 13 101 11 [1,0,7,0,9,3,8,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step139605 : Forces 13 101 11 [1,10,7,0,9,3,8,0,5,0,4,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step139606 : Forces 13 101 11 [1,0,7,10,9,3,8,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step139607 : Forces 13 101 11 [1,0,7,0,9,3,8,10,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x19314914a40f1883122082),(1,p 0xc98a48d10830e1882)] ?_
  decide +kernel

theorem step139608 : Forces 13 101 11 [1,0,7,0,9,3,8,0,5,10,4,2] [] Required := by
  refine priced 10 [(2,p 0x13210710830d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step79185 : Forces 13 101 10 [1,0,7,0,9,3,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step139604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139605⟩, True.intro⟩, step139606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139607⟩, True.intro⟩, step139608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79186 : Forces 13 101 10 [1,0,7,0,0,3,8,9,5,0,4,2] [] Required := by
  refine priced 10000 [(1111,p 0x64c524529044d1483122082),(185,p 0x3262923cd1083122082),(185,p 0x3252923c910830e1882),(371,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step79187 : Forces 13 101 10 [1,0,7,0,0,3,8,0,5,9,4,2] [] Required := by
  refine priced 10005 [(152,p 0x64c41c5a0c4cf1c83122082),(909,p 0x4c941c420c3cd1083122082),(757,p 0x4c841c420c3cd10830e1882)] ?_
  decide +kernel

theorem step37611 : Forces 13 101 9 [1,0,7,0,0,3,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step79182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79183⟩, True.intro⟩, step79184⟩, step79185⟩, True.intro⟩, True.intro⟩, step79186⟩, True.intro⟩, step79187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79188 : Forces 13 101 10 [1,0,7,0,0,3,0,8,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step216852 : Forces 13 101 12 [1,9,7,0,0,3,0,8,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step309697 : Forces 13 101 13 [1,9,7,11,0,3,0,8,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309698 : Forces 13 101 13 [1,9,7,11,12,3,0,8,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step309699 : Forces 13 101 13 [1,9,7,11,0,3,12,8,5,0,4,2] [] Required := by
  refine collision 0 4 5 9 28 ?_
  decide +kernel

theorem step309700 : Forces 13 101 13 [1,9,7,11,0,3,0,8,5,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step216853 : Forces 13 101 12 [1,9,7,11,0,3,0,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step309697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309698⟩, True.intro⟩, step309699⟩, True.intro⟩, True.intro⟩, step309700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309701 : Forces 13 101 13 [1,9,7,0,11,3,0,8,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step309702 : Forces 13 101 13 [1,9,7,12,11,3,0,8,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step309703 : Forces 13 101 13 [1,9,7,0,11,3,12,8,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52068c41842082102),(1,p 0x2108)] ?_
  decide +kernel

theorem step309704 : Forces 13 101 13 [1,9,7,0,11,3,0,8,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216854 : Forces 13 101 12 [1,9,7,0,11,3,0,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step309701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309702⟩, True.intro⟩, True.intro⟩, step309703⟩, True.intro⟩, True.intro⟩, step309704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309705 : Forces 13 101 13 [1,9,7,0,0,3,11,8,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step309706 : Forces 13 101 13 [1,9,7,12,0,3,11,8,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step309707 : Forces 13 101 13 [1,9,7,0,12,3,11,8,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52068c41842082102),(1,p 0x2108)] ?_
  decide +kernel

theorem step309708 : Forces 13 101 13 [1,9,7,0,0,3,11,8,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216855 : Forces 13 101 12 [1,9,7,0,0,3,11,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step309705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309706⟩, step309707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216856 : Forces 13 101 12 [1,9,7,0,0,3,0,8,5,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step139609 : Forces 13 101 11 [1,9,7,0,0,3,0,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step216852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216853⟩, step216854⟩, True.intro⟩, step216855⟩, True.intro⟩, True.intro⟩, step216856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79189 : Forces 13 101 10 [1,9,7,0,0,3,0,8,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139609
  decide +kernel

theorem step79190 : Forces 13 101 10 [1,0,7,9,0,3,0,8,5,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step79191 : Forces 13 101 10 [1,0,7,0,9,3,0,8,5,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e612728d1883162882),(555,p 0x19314918a41324e612728d1883122082),(1111,p 0xa1082)] ?_
  decide +kernel

theorem step79192 : Forces 13 101 10 [1,0,7,0,0,3,9,8,5,0,4,2] [] Required := by
  refine priced 10000 [(1111,p 0x64c524529044d1483122082),(185,p 0x3262923cd1083122082),(185,p 0x3252923c910830e1882),(371,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step79193 : Forces 13 101 10 [1,0,7,0,0,3,0,8,5,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step37612 : Forces 13 101 9 [1,0,7,0,0,3,0,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step79188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79189⟩, True.intro⟩, step79190⟩, step79191⟩, True.intro⟩, step79192⟩, True.intro⟩, True.intro⟩, step79193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37613 : Forces 13 101 9 [1,0,7,0,0,3,0,0,5,8,4,2] [] Required := by
  refine priced 10001 [(143,p 0xcaa51cc44f1c83122082),(571,p 0xaa641cc3cd1883122082),(572,p 0xaa241cc3cd10830e1882),(285,p 0xa9e39cc34910830e1882),(572,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step16892 : Forces 13 101 8 [1,0,7,0,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step37607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37608⟩, True.intro⟩, step37609⟩, step37610⟩, True.intro⟩, step37611⟩, step37612⟩, True.intro⟩, step37613⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
