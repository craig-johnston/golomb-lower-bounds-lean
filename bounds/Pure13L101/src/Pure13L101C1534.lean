import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41901 : Forces 13 101 9 [1,0,4,0,0,6,0,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step147928 : Forces 13 101 11 [1,8,4,0,0,6,0,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step147929 : Forces 13 101 11 [1,8,4,10,0,6,0,0,7,0,3,2] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step225777 : Forces 13 101 12 [1,8,4,0,10,6,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step225778 : Forces 13 101 12 [1,8,4,11,10,6,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step424531 : Forces 13 101 15 [1,8,4,0,10,6,11,0,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424532 : Forces 13 101 15 [1,8,4,14,10,6,11,0,7,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step441516 : Forces 13 101 16 [1,8,4,0,10,6,11,14,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441517 : Forces 13 101 16 [1,8,4,15,10,6,11,14,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step441518 : Forces 13 101 16 [1,8,4,0,10,6,11,14,7,15,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step424533 : Forces 13 101 15 [1,8,4,0,10,6,11,14,7,0,3,2] [] Required := by
  refine splitGap ?_ step441516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424534 : Forces 13 101 15 [1,8,4,0,10,6,11,0,7,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step387681 : Forces 13 101 14 [1,8,4,0,10,6,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step424531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424533⟩, True.intro⟩, step424534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318811 : Forces 13 101 13 [1,8,4,0,10,6,11,0,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387681
  decide +kernel

theorem step225779 : Forces 13 101 12 [1,8,4,0,10,6,11,0,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318811
  decide +kernel

theorem step424535 : Forces 13 101 15 [1,8,4,0,10,6,0,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step424536 : Forces 13 101 15 [1,8,4,14,10,6,0,11,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step441519 : Forces 13 101 16 [1,8,4,0,10,6,14,11,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441520 : Forces 13 101 16 [1,8,4,15,10,6,14,11,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step441521 : Forces 13 101 16 [1,8,4,0,10,6,14,11,7,15,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step424537 : Forces 13 101 15 [1,8,4,0,10,6,14,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step441519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424538 : Forces 13 101 15 [1,8,4,0,10,6,0,11,7,14,3,2] [] Required := by
  refine priced 4 [(1,p 0x111ce6122106),(1,p 0x1ce7122106)] ?_
  decide +kernel

theorem step387682 : Forces 13 101 14 [1,8,4,0,10,6,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step424535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424536⟩, True.intro⟩, True.intro⟩, step424537⟩, True.intro⟩, True.intro⟩, step424538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318812 : Forces 13 101 13 [1,8,4,0,10,6,0,11,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387682
  decide +kernel

theorem step225780 : Forces 13 101 12 [1,8,4,0,10,6,0,11,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318812
  decide +kernel

theorem step225781 : Forces 13 101 12 [1,8,4,0,10,6,0,0,7,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step147930 : Forces 13 101 11 [1,8,4,0,10,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step225777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225778⟩, True.intro⟩, True.intro⟩, step225779⟩, step225780⟩, True.intro⟩, step225781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225782 : Forces 13 101 12 [1,8,4,0,0,6,10,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step225783 : Forces 13 101 12 [1,8,4,11,0,6,10,0,7,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step424539 : Forces 13 101 15 [1,8,4,0,11,6,10,0,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424540 : Forces 13 101 15 [1,8,4,14,11,6,10,0,7,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step441522 : Forces 13 101 16 [1,8,4,0,11,6,10,14,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441523 : Forces 13 101 16 [1,8,4,15,11,6,10,14,7,0,3,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step441524 : Forces 13 101 16 [1,8,4,0,11,6,10,14,7,15,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step424541 : Forces 13 101 15 [1,8,4,0,11,6,10,14,7,0,3,2] [] Required := by
  refine splitGap ?_ step441522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424542 : Forces 13 101 15 [1,8,4,0,11,6,10,0,7,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step387683 : Forces 13 101 14 [1,8,4,0,11,6,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step424539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424541⟩, True.intro⟩, step424542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318813 : Forces 13 101 13 [1,8,4,0,11,6,10,0,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387683
  decide +kernel

theorem step225784 : Forces 13 101 12 [1,8,4,0,11,6,10,0,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318813
  decide +kernel

theorem step424543 : Forces 13 101 15 [1,8,4,0,0,6,10,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step424544 : Forces 13 101 15 [1,8,4,14,0,6,10,11,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step441525 : Forces 13 101 16 [1,8,4,0,14,6,10,11,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441526 : Forces 13 101 16 [1,8,4,15,14,6,10,11,7,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step441527 : Forces 13 101 16 [1,8,4,0,14,6,10,11,7,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step424545 : Forces 13 101 15 [1,8,4,0,14,6,10,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step441525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424546 : Forces 13 101 15 [1,8,4,0,0,6,10,11,7,14,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step387684 : Forces 13 101 14 [1,8,4,0,0,6,10,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step424543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424544⟩, step424545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318814 : Forces 13 101 13 [1,8,4,0,0,6,10,11,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387684
  decide +kernel

theorem step225785 : Forces 13 101 12 [1,8,4,0,0,6,10,11,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318814
  decide +kernel

theorem step225786 : Forces 13 101 12 [1,8,4,0,0,6,10,0,7,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step147931 : Forces 13 101 11 [1,8,4,0,0,6,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step225782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225783⟩, step225784⟩, True.intro⟩, True.intro⟩, step225785⟩, True.intro⟩, step225786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225787 : Forces 13 101 12 [1,8,4,0,0,6,0,10,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step424547 : Forces 13 101 15 [1,8,4,11,0,6,0,10,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step448368 : Forces 13 101 17 [1,8,4,11,14,6,0,10,7,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step450813 : Forces 13 101 19 [1,8,4,11,14,6,16,10,7,0,3,2] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450814 : Forces 13 101 19 [1,8,4,11,14,6,16,10,7,18,3,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step450308 : Forces 13 101 18 [1,8,4,11,14,6,16,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step450813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448369 : Forces 13 101 17 [1,8,4,11,14,6,16,10,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step450308
  decide +kernel

theorem step448370 : Forces 13 101 17 [1,8,4,11,14,6,0,10,7,16,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step441528 : Forces 13 101 16 [1,8,4,11,14,6,0,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step448368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448369⟩, True.intro⟩, True.intro⟩, step448370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424548 : Forces 13 101 15 [1,8,4,11,14,6,0,10,7,0,3,2] [] Required := by
  refine advance 2 4 ?_ step441528
  decide +kernel

theorem step424549 : Forces 13 101 15 [1,8,4,11,0,6,14,10,7,0,3,2] [] Required := by
  refine collision 0 4 6 8 24 ?_
  decide +kernel

theorem step424550 : Forces 13 101 15 [1,8,4,11,0,6,0,10,7,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step387685 : Forces 13 101 14 [1,8,4,11,0,6,0,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step424547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424548⟩, True.intro⟩, step424549⟩, True.intro⟩, True.intro⟩, step424550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318815 : Forces 13 101 13 [1,8,4,11,0,6,0,10,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387685
  decide +kernel

theorem step225788 : Forces 13 101 12 [1,8,4,11,0,6,0,10,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318815
  decide +kernel

theorem step225789 : Forces 13 101 12 [1,8,4,0,11,6,0,10,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step225790 : Forces 13 101 12 [1,8,4,0,0,6,11,10,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step225791 : Forces 13 101 12 [1,8,4,0,0,6,0,10,7,11,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step147932 : Forces 13 101 11 [1,8,4,0,0,6,0,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step225787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225788⟩, step225789⟩, True.intro⟩, step225790⟩, True.intro⟩, True.intro⟩, step225791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147933 : Forces 13 101 11 [1,8,4,0,0,6,0,0,7,10,3,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step86516 : Forces 13 101 10 [1,8,4,0,0,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step147928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147929⟩, step147930⟩, True.intro⟩, step147931⟩, step147932⟩, True.intro⟩, step147933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41902 : Forces 13 101 9 [1,8,4,0,0,6,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step86516
  decide +kernel

theorem step86517 : Forces 13 101 10 [1,0,4,8,0,6,0,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e622394814a3162882),(1,p 0x19314926990730f18a4122082),(1,p 0x314a2688e730d14a40e1882)] ?_
  decide +kernel

theorem step86518 : Forces 13 101 10 [1,9,4,8,0,6,0,0,7,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249a239cc3462902946),(1666,p 0x44739c294a),(3334,p 0x2239ce)] ?_
  decide +kernel

theorem step86519 : Forces 13 101 10 [1,0,4,8,9,6,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step86520 : Forces 13 101 10 [1,0,4,8,0,6,9,0,7,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x1931492a4a0e25061e314818a3122082),(3,p 0x193149264a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830d14a4122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step147934 : Forces 13 101 11 [1,0,4,8,0,6,0,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step387686 : Forces 13 101 14 [1,10,4,8,0,6,0,9,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step387687 : Forces 13 101 14 [1,10,4,8,13,6,0,9,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step387688 : Forces 13 101 14 [1,10,4,8,0,6,13,9,7,0,3,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step387689 : Forces 13 101 14 [1,10,4,8,0,6,0,9,7,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step318816 : Forces 13 101 13 [1,10,4,8,0,6,0,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step387686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387687⟩, True.intro⟩, step387688⟩, True.intro⟩, True.intro⟩, step387689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225792 : Forces 13 101 12 [1,10,4,8,0,6,0,9,7,0,3,2] [] Required := by
  refine advance 2 4 ?_ step318816
  decide +kernel

theorem step147935 : Forces 13 101 11 [1,10,4,8,0,6,0,9,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step225792
  decide +kernel

theorem step147936 : Forces 13 101 11 [1,0,4,8,10,6,0,9,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step147937 : Forces 13 101 11 [1,0,4,8,0,6,10,9,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step147938 : Forces 13 101 11 [1,0,4,8,0,6,0,9,7,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step86521 : Forces 13 101 10 [1,0,4,8,0,6,0,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step147934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147935⟩, True.intro⟩, True.intro⟩, step147936⟩, True.intro⟩, step147937⟩, True.intro⟩, True.intro⟩, step147938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86522 : Forces 13 101 10 [1,0,4,8,0,6,0,0,7,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step41903 : Forces 13 101 9 [1,0,4,8,0,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step86517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86518⟩, True.intro⟩, True.intro⟩, step86519⟩, True.intro⟩, step86520⟩, step86521⟩, True.intro⟩, step86522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86523 : Forces 13 101 10 [1,0,4,0,8,6,0,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step86524 : Forces 13 101 10 [1,9,4,0,8,6,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step86525 : Forces 13 101 10 [1,0,4,9,8,6,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step147939 : Forces 13 101 11 [1,0,4,0,8,6,9,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step147940 : Forces 13 101 11 [1,10,4,0,8,6,9,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step147941 : Forces 13 101 11 [1,0,4,10,8,6,9,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step225793 : Forces 13 101 12 [1,0,4,0,8,6,9,10,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225794 : Forces 13 101 12 [1,11,4,0,8,6,9,10,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step225795 : Forces 13 101 12 [1,0,4,11,8,6,9,10,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step225796 : Forces 13 101 12 [1,0,4,0,8,6,9,10,7,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step147942 : Forces 13 101 11 [1,0,4,0,8,6,9,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step225793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225794⟩, True.intro⟩, step225795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147943 : Forces 13 101 11 [1,0,4,0,8,6,9,0,7,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86526 : Forces 13 101 10 [1,0,4,0,8,6,9,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step147939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147940⟩, True.intro⟩, step147941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147942⟩, True.intro⟩, step147943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147944 : Forces 13 101 11 [1,0,4,0,8,6,0,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step147945 : Forces 13 101 11 [1,10,4,0,8,6,0,9,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step147946 : Forces 13 101 11 [1,0,4,10,8,6,0,9,7,0,3,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step147947 : Forces 13 101 11 [1,0,4,0,8,6,10,9,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step147948 : Forces 13 101 11 [1,0,4,0,8,6,0,9,7,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1320e610728d1883122082),(834,p 0x890730b10830e1882),(833,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step86527 : Forces 13 101 10 [1,0,4,0,8,6,0,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step147944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147945⟩, True.intro⟩, step147946⟩, True.intro⟩, True.intro⟩, step147947⟩, True.intro⟩, True.intro⟩, step147948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86528 : Forces 13 101 10 [1,0,4,0,8,6,0,0,7,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step41904 : Forces 13 101 9 [1,0,4,0,8,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step86523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86524⟩, True.intro⟩, step86525⟩, True.intro⟩, True.intro⟩, step86526⟩, step86527⟩, True.intro⟩, step86528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86529 : Forces 13 101 10 [1,0,4,0,0,6,8,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step86530 : Forces 13 101 10 [1,9,4,0,0,6,8,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step86531 : Forces 13 101 10 [1,0,4,9,0,6,8,0,7,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x1931492a4a0e25061e314818a3122082),(3,p 0x193149264a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830d14a4122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step147949 : Forces 13 101 11 [1,0,4,0,9,6,8,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step147950 : Forces 13 101 11 [1,10,4,0,9,6,8,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step147951 : Forces 13 101 11 [1,0,4,10,9,6,8,0,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step225797 : Forces 13 101 12 [1,0,4,0,9,6,8,10,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225798 : Forces 13 101 12 [1,11,4,0,9,6,8,10,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step225799 : Forces 13 101 12 [1,0,4,11,9,6,8,10,7,0,3,2] [] Required := by
  refine collision 2 5 5 8 24 ?_
  decide +kernel

theorem step225800 : Forces 13 101 12 [1,0,4,0,9,6,8,10,7,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step147952 : Forces 13 101 11 [1,0,4,0,9,6,8,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step225797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225798⟩, True.intro⟩, step225799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147953 : Forces 13 101 11 [1,0,4,0,9,6,8,0,7,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step86532 : Forces 13 101 10 [1,0,4,0,9,6,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step147949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147950⟩, True.intro⟩, step147951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147952⟩, True.intro⟩, step147953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147954 : Forces 13 101 11 [1,0,4,0,0,6,8,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step147955 : Forces 13 101 11 [1,10,4,0,0,6,8,9,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step147956 : Forces 13 101 11 [1,0,4,10,0,6,8,9,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step147957 : Forces 13 101 11 [1,0,4,0,10,6,8,9,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step147958 : Forces 13 101 11 [1,0,4,0,0,6,8,9,7,10,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step86533 : Forces 13 101 10 [1,0,4,0,0,6,8,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step147954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147955⟩, True.intro⟩, step147956⟩, step147957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86534 : Forces 13 101 10 [1,0,4,0,0,6,8,0,7,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step41905 : Forces 13 101 9 [1,0,4,0,0,6,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step86529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86530⟩, True.intro⟩, step86531⟩, step86532⟩, True.intro⟩, True.intro⟩, step86533⟩, True.intro⟩, step86534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86535 : Forces 13 101 10 [1,0,4,0,0,6,0,8,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step225801 : Forces 13 101 12 [1,9,4,0,0,6,0,8,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step225802 : Forces 13 101 12 [1,9,4,11,0,6,0,8,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step318817 : Forces 13 101 13 [1,9,4,0,11,6,0,8,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step318818 : Forces 13 101 13 [1,9,4,12,11,6,0,8,7,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0x64c52462904c939841ca),(741,p 0x32629231482649cc),(2593,p 0x39ce)] ?_
  decide +kernel

theorem step448371 : Forces 13 101 17 [1,9,4,0,11,6,12,8,7,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448372 : Forces 13 101 17 [1,9,4,16,11,6,12,8,7,0,3,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step448373 : Forces 13 101 17 [1,9,4,0,11,6,12,8,7,16,3,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step441529 : Forces 13 101 16 [1,9,4,0,11,6,12,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step448371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424551 : Forces 13 101 15 [1,9,4,0,11,6,12,8,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step441529
  decide +kernel

theorem step387690 : Forces 13 101 14 [1,9,4,0,11,6,12,8,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step424551
  decide +kernel

theorem step318819 : Forces 13 101 13 [1,9,4,0,11,6,12,8,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step387690
  decide +kernel

theorem step318820 : Forces 13 101 13 [1,9,4,0,11,6,0,8,7,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step225803 : Forces 13 101 12 [1,9,4,0,11,6,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step318817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318818⟩, True.intro⟩, True.intro⟩, step318819⟩, True.intro⟩, True.intro⟩, step318820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318821 : Forces 13 101 13 [1,9,4,0,0,6,11,8,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step318822 : Forces 13 101 13 [1,9,4,12,0,6,11,8,7,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step448374 : Forces 13 101 17 [1,9,4,0,12,6,11,8,7,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448375 : Forces 13 101 17 [1,9,4,16,12,6,11,8,7,0,3,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step448376 : Forces 13 101 17 [1,9,4,0,12,6,11,8,7,16,3,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step441530 : Forces 13 101 16 [1,9,4,0,12,6,11,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step448374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424552 : Forces 13 101 15 [1,9,4,0,12,6,11,8,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step441530
  decide +kernel

theorem step387691 : Forces 13 101 14 [1,9,4,0,12,6,11,8,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step424552
  decide +kernel

theorem step318823 : Forces 13 101 13 [1,9,4,0,12,6,11,8,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step387691
  decide +kernel

theorem step318824 : Forces 13 101 13 [1,9,4,0,0,6,11,8,7,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step225804 : Forces 13 101 12 [1,9,4,0,0,6,11,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step318821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318822⟩, step318823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225805 : Forces 13 101 12 [1,9,4,0,0,6,0,8,7,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step147959 : Forces 13 101 11 [1,9,4,0,0,6,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step225801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225802⟩, step225803⟩, True.intro⟩, step225804⟩, True.intro⟩, True.intro⟩, step225805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86536 : Forces 13 101 10 [1,9,4,0,0,6,0,8,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step147959
  decide +kernel

theorem step147960 : Forces 13 101 11 [1,0,4,9,0,6,0,8,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step147961 : Forces 13 101 11 [1,10,4,9,0,6,0,8,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step147962 : Forces 13 101 11 [1,0,4,9,10,6,0,8,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step147963 : Forces 13 101 11 [1,0,4,9,0,6,10,8,7,0,3,2] [] Required := by
  refine priced 10003 [(1071,p 0x32629229481e314818a3122082),(358,p 0x32629229481e314814a3122082),(357,p 0x14a50e1882)] ?_
  decide +kernel

theorem step147964 : Forces 13 101 11 [1,0,4,9,0,6,0,8,7,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86537 : Forces 13 101 10 [1,0,4,9,0,6,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step147960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147961⟩, True.intro⟩, True.intro⟩, step147962⟩, True.intro⟩, step147963⟩, True.intro⟩, True.intro⟩, step147964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86538 : Forces 13 101 10 [1,0,4,0,9,6,0,8,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step86539 : Forces 13 101 10 [1,0,4,0,0,6,9,8,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step86540 : Forces 13 101 10 [1,0,4,0,0,6,0,8,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step41906 : Forces 13 101 9 [1,0,4,0,0,6,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step86535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86536⟩, True.intro⟩, step86537⟩, step86538⟩, True.intro⟩, step86539⟩, True.intro⟩, True.intro⟩, step86540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41907 : Forces 13 101 9 [1,0,4,0,0,6,0,0,7,8,3,2] [] Required := by
  refine priced 10003 [(455,p 0xcaa49cc3cd1883122082),(795,p 0xaa239cc3cd14830e1882),(227,p 0xa9e39cc34910830e1882),(796,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step19039 : Forces 13 101 8 [1,0,4,0,0,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step41901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41902⟩, True.intro⟩, step41903⟩, step41904⟩, True.intro⟩, step41905⟩, step41906⟩, True.intro⟩, step41907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41908 : Forces 13 101 9 [1,0,4,0,0,6,0,0,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step41909 : Forces 13 101 9 [1,8,4,0,0,6,0,0,0,7,3,2] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step41910 : Forces 13 101 9 [1,0,4,8,0,6,0,0,0,7,3,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step86541 : Forces 13 101 10 [1,0,4,0,8,6,0,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f1483162882),(1,p 0x194d320e60e728d1083122082),(1,p 0x269a239cc14840e1882)] ?_
  decide +kernel

theorem step86542 : Forces 13 101 10 [1,9,4,0,8,6,0,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step86543 : Forces 13 101 10 [1,0,4,9,8,6,0,0,0,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x6594c939841ca1ce4162882),(1,p 0x329a641cc1ce5122082),(1,p 0x134d11ce60e1882)] ?_
  decide +kernel

theorem step86544 : Forces 13 101 10 [1,0,4,0,8,6,9,0,0,7,3,2] [] Required := by
  refine priced 10001 [(833,p 0x653210710830d14830e1882),(834,p 0x653210710830b14830e1882),(833,p 0x2a890838b10830e1882),(1667,p 0x4210)] ?_
  decide +kernel

theorem step225806 : Forces 13 101 12 [1,0,4,0,8,6,0,9,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step225807 : Forces 13 101 12 [1,11,4,0,8,6,0,9,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225808 : Forces 13 101 12 [1,0,4,11,8,6,0,9,0,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step387692 : Forces 13 101 14 [1,0,4,0,8,6,11,9,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387693 : Forces 13 101 14 [1,13,4,0,8,6,11,9,0,7,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step387694 : Forces 13 101 14 [1,0,4,13,8,6,11,9,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step387695 : Forces 13 101 14 [1,0,4,0,8,6,11,9,13,7,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step318825 : Forces 13 101 13 [1,0,4,0,8,6,11,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step387692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387693⟩, True.intro⟩, step387694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225809 : Forces 13 101 12 [1,0,4,0,8,6,11,9,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318825
  decide +kernel

theorem step225810 : Forces 13 101 12 [1,0,4,0,8,6,0,9,11,7,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1120e610728d1883122082),(715,p 0x1120e60e728d10830e1882),(714,p 0x1e39cc10840a1082),(714,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step147965 : Forces 13 101 11 [1,0,4,0,8,6,0,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step225806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225807⟩, True.intro⟩, step225808⟩, True.intro⟩, True.intro⟩, step225809⟩, True.intro⟩, step225810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86545 : Forces 13 101 10 [1,0,4,0,8,6,0,9,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step147965
  decide +kernel

theorem step86546 : Forces 13 101 10 [1,0,4,0,8,6,0,0,9,7,3,2] [] Required := by
  refine priced 10002 [(179,p 0x65524e610728d18830e1882),(1428,p 0x4d11ce60e728d14830e1882),(893,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step41911 : Forces 13 101 9 [1,0,4,0,8,6,0,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step86541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86542⟩, True.intro⟩, step86543⟩, True.intro⟩, True.intro⟩, step86544⟩, step86545⟩, step86546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86547 : Forces 13 101 10 [1,0,4,0,0,6,8,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step86548 : Forces 13 101 10 [1,9,4,0,0,6,8,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step225811 : Forces 13 101 12 [1,0,4,9,0,6,8,0,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250622394814a3162882),(1,p 0x653250710830f18a4122082),(1,p 0x26990838d14a40e1882)] ?_
  decide +kernel

theorem step225812 : Forces 13 101 12 [1,11,4,9,0,6,8,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225813 : Forces 13 101 12 [1,0,4,9,11,6,8,0,0,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c2105162882),(1,p 0xca64a0e2106122082),(1,p 0x4d321070e1882)] ?_
  decide +kernel

theorem step441531 : Forces 13 101 16 [1,0,4,9,0,6,8,11,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step441532 : Forces 13 101 16 [1,15,4,9,0,6,8,11,0,7,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441533 : Forces 13 101 16 [1,0,4,9,15,6,8,11,0,7,3,2] [] Required := by
  refine priced 6 [(1,p 0x192928122082)] ?_
  decide +kernel

theorem step441534 : Forces 13 101 16 [1,0,4,9,0,6,8,11,15,7,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step424553 : Forces 13 101 15 [1,0,4,9,0,6,8,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step441531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step441532⟩, True.intro⟩, True.intro⟩, step441533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387696 : Forces 13 101 14 [1,0,4,9,0,6,8,11,0,7,3,2] [] Required := by
  refine advance 5 7 ?_ step424553
  decide +kernel

theorem step318826 : Forces 13 101 13 [1,0,4,9,0,6,8,11,0,7,3,2] [] Required := by
  refine advance 2 4 ?_ step387696
  decide +kernel

theorem step225814 : Forces 13 101 12 [1,0,4,9,0,6,8,11,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318826
  decide +kernel

theorem step225815 : Forces 13 101 12 [1,0,4,9,0,6,8,0,11,7,3,2] [] Required := by
  refine priced 4 [(1,p 0x990838d14a40e1882),(1,p 0x8420294a)] ?_
  decide +kernel

theorem step147966 : Forces 13 101 11 [1,0,4,9,0,6,8,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step225811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225812⟩, True.intro⟩, True.intro⟩, step225813⟩, True.intro⟩, True.intro⟩, step225814⟩, step225815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86549 : Forces 13 101 10 [1,0,4,9,0,6,8,0,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step147966
  decide +kernel

theorem step86550 : Forces 13 101 10 [1,0,4,0,9,6,8,0,0,7,3,2] [] Required := by
  refine priced 10001 [(833,p 0x653210710830d14830e1882),(834,p 0x653210710830b14830e1882),(833,p 0x2a890838b10830e1882),(1667,p 0x4210)] ?_
  decide +kernel

theorem step225816 : Forces 13 101 12 [1,0,4,0,0,6,8,9,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step225817 : Forces 13 101 12 [1,11,4,0,0,6,8,9,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step387697 : Forces 13 101 14 [1,0,4,11,0,6,8,9,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step387698 : Forces 13 101 14 [1,13,4,11,0,6,8,9,0,7,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step448377 : Forces 13 101 17 [1,0,4,11,13,6,8,9,0,7,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step448378 : Forces 13 101 17 [1,16,4,11,13,6,8,9,0,7,3,2] [] Required := by
  refine collision 0 2 6 8 17 ?_
  decide +kernel

theorem step448379 : Forces 13 101 17 [1,0,4,11,13,6,8,9,16,7,3,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step441535 : Forces 13 101 16 [1,0,4,11,13,6,8,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step448377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step448378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424554 : Forces 13 101 15 [1,0,4,11,13,6,8,9,0,7,3,2] [] Required := by
  refine advance 2 4 ?_ step441535
  decide +kernel

theorem step387699 : Forces 13 101 14 [1,0,4,11,13,6,8,9,0,7,3,2] [] Required := by
  refine advance 5 7 ?_ step424554
  decide +kernel

theorem step387700 : Forces 13 101 14 [1,0,4,11,0,6,8,9,13,7,3,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step318827 : Forces 13 101 13 [1,0,4,11,0,6,8,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step387697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387698⟩, True.intro⟩, True.intro⟩, step387699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225818 : Forces 13 101 12 [1,0,4,11,0,6,8,9,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318827
  decide +kernel

theorem step225819 : Forces 13 101 12 [1,0,4,0,11,6,8,9,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step225820 : Forces 13 101 12 [1,0,4,0,0,6,8,9,11,7,3,2] [] Required := by
  refine collision 5 8 8 12 23 ?_
  decide +kernel

theorem step147967 : Forces 13 101 11 [1,0,4,0,0,6,8,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step225816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225817⟩, True.intro⟩, step225818⟩, step225819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86551 : Forces 13 101 10 [1,0,4,0,0,6,8,9,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step147967
  decide +kernel

theorem step86552 : Forces 13 101 10 [1,0,4,0,0,6,8,0,9,7,3,2] [] Required := by
  refine priced 9998 [(312,p 0x64c41c520c44f1c83162882),(1251,p 0x44841c420c3cb10830e1882),(312,p 0x22420e34910830e1882),(625,p 0x22420e2c910830a1082)] ?_
  decide +kernel

theorem step41912 : Forces 13 101 9 [1,0,4,0,0,6,8,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step86547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86548⟩, True.intro⟩, step86549⟩, step86550⟩, True.intro⟩, True.intro⟩, step86551⟩, step86552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86553 : Forces 13 101 10 [1,0,4,0,0,6,0,8,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step86554 : Forces 13 101 10 [1,9,4,0,0,6,0,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step225821 : Forces 13 101 12 [1,0,4,9,0,6,0,8,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step225822 : Forces 13 101 12 [1,11,4,9,0,6,0,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225823 : Forces 13 101 12 [1,0,4,9,11,6,0,8,0,7,3,2] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc1ce5122082)] ?_
  decide +kernel

theorem step424555 : Forces 13 101 15 [1,0,4,9,0,6,11,8,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step424556 : Forces 13 101 15 [1,14,4,9,0,6,11,8,0,7,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step424557 : Forces 13 101 15 [1,0,4,9,14,6,11,8,0,7,3,2] [] Required := by
  refine priced 6 [(1,p 0x192928122082)] ?_
  decide +kernel

theorem step424558 : Forces 13 101 15 [1,0,4,9,0,6,11,8,14,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step387701 : Forces 13 101 14 [1,0,4,9,0,6,11,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step424555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step424556⟩, True.intro⟩, True.intro⟩, step424557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318828 : Forces 13 101 13 [1,0,4,9,0,6,11,8,0,7,3,2] [] Required := by
  refine advance 2 4 ?_ step387701
  decide +kernel

theorem step225824 : Forces 13 101 12 [1,0,4,9,0,6,11,8,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318828
  decide +kernel

theorem step225825 : Forces 13 101 12 [1,0,4,9,0,6,0,8,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step147968 : Forces 13 101 11 [1,0,4,9,0,6,0,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step225821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225822⟩, True.intro⟩, True.intro⟩, step225823⟩, True.intro⟩, step225824⟩, True.intro⟩, step225825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86555 : Forces 13 101 10 [1,0,4,9,0,6,0,8,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step147968
  decide +kernel

theorem step225826 : Forces 13 101 12 [1,0,4,0,9,6,0,8,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step225827 : Forces 13 101 12 [1,11,4,0,9,6,0,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225828 : Forces 13 101 12 [1,0,4,11,9,6,0,8,0,7,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step387702 : Forces 13 101 14 [1,0,4,0,9,6,11,8,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387703 : Forces 13 101 14 [1,13,4,0,9,6,11,8,0,7,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step387704 : Forces 13 101 14 [1,0,4,13,9,6,11,8,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step387705 : Forces 13 101 14 [1,0,4,0,9,6,11,8,13,7,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step318829 : Forces 13 101 13 [1,0,4,0,9,6,11,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step387702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387703⟩, True.intro⟩, step387704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225829 : Forces 13 101 12 [1,0,4,0,9,6,11,8,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318829
  decide +kernel

theorem step225830 : Forces 13 101 12 [1,0,4,0,9,6,0,8,11,7,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1120e610728d1883122082),(715,p 0x1120e60e728d10830e1882),(714,p 0x1e39cc10840a1082),(714,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step147969 : Forces 13 101 11 [1,0,4,0,9,6,0,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step225826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225827⟩, True.intro⟩, step225828⟩, True.intro⟩, True.intro⟩, step225829⟩, True.intro⟩, step225830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86556 : Forces 13 101 10 [1,0,4,0,9,6,0,8,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step147969
  decide +kernel

theorem step225831 : Forces 13 101 12 [1,0,4,0,0,6,9,8,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step225832 : Forces 13 101 12 [1,11,4,0,0,6,9,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225833 : Forces 13 101 12 [1,0,4,11,0,6,9,8,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step225834 : Forces 13 101 12 [1,0,4,0,11,6,9,8,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step225835 : Forces 13 101 12 [1,0,4,0,0,6,9,8,11,7,3,2] [] Required := by
  refine collision 5 8 8 12 23 ?_
  decide +kernel

theorem step147970 : Forces 13 101 11 [1,0,4,0,0,6,9,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step225831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225832⟩, True.intro⟩, step225833⟩, step225834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86557 : Forces 13 101 10 [1,0,4,0,0,6,9,8,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step147970
  decide +kernel

theorem step86558 : Forces 13 101 10 [1,0,4,0,0,6,0,8,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step41913 : Forces 13 101 9 [1,0,4,0,0,6,0,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step86553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86554⟩, True.intro⟩, step86555⟩, step86556⟩, True.intro⟩, step86557⟩, True.intro⟩, step86558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41914 : Forces 13 101 9 [1,0,4,0,0,6,0,0,8,7,3,2] [] Required := by
  refine priced 10003 [(455,p 0xcaa49cc3cd1883122082),(795,p 0xaa239cc3cd14830e1882),(227,p 0xa9e39cc34910830e1882),(796,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step19040 : Forces 13 101 8 [1,0,4,0,0,6,0,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step41908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41909⟩, True.intro⟩, step41910⟩, step41911⟩, True.intro⟩, step41912⟩, step41913⟩, step41914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19041 : Forces 13 101 8 [1,0,4,0,0,0,6,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

end Pure13L101
