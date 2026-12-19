import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42016 : Forces 13 101 9 [1,0,4,0,0,7,0,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step148434 : Forces 13 101 11 [1,8,4,0,0,7,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step148435 : Forces 13 101 11 [1,8,4,10,0,7,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924d11ce61a2948),(5000,p 0x44739c294a)] ?_
  decide +kernel

theorem step226157 : Forces 13 101 12 [1,8,4,0,10,7,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step226158 : Forces 13 101 12 [1,8,4,11,10,7,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step424681 : Forces 13 101 15 [1,8,4,0,10,7,11,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424682 : Forces 13 101 15 [1,8,4,14,10,7,11,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step441601 : Forces 13 101 16 [1,8,4,0,10,7,11,14,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441602 : Forces 13 101 16 [1,8,4,15,10,7,11,14,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step441603 : Forces 13 101 16 [1,8,4,0,10,7,11,14,6,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step424683 : Forces 13 101 15 [1,8,4,0,10,7,11,14,6,0,3,2] [] Required := by
  refine splitGap ?_ step441601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424684 : Forces 13 101 15 [1,8,4,0,10,7,11,0,6,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step387807 : Forces 13 101 14 [1,8,4,0,10,7,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step424681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424683⟩, True.intro⟩, step424684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318993 : Forces 13 101 13 [1,8,4,0,10,7,11,0,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387807
  decide +kernel

theorem step226159 : Forces 13 101 12 [1,8,4,0,10,7,11,0,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318993
  decide +kernel

theorem step226160 : Forces 13 101 12 [1,8,4,0,10,7,0,11,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step226161 : Forces 13 101 12 [1,8,4,0,10,7,0,0,6,11,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step148436 : Forces 13 101 11 [1,8,4,0,10,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step226157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step226158⟩, True.intro⟩, True.intro⟩, step226159⟩, step226160⟩, True.intro⟩, step226161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226162 : Forces 13 101 12 [1,8,4,0,0,7,10,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step424685 : Forces 13 101 15 [1,8,4,11,0,7,10,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step424686 : Forces 13 101 15 [1,8,4,11,14,7,10,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step424687 : Forces 13 101 15 [1,8,4,11,0,7,10,14,6,0,3,2] [] Required := by
  refine collision 0 4 6 8 24 ?_
  decide +kernel

theorem step424688 : Forces 13 101 15 [1,8,4,11,0,7,10,0,6,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step387808 : Forces 13 101 14 [1,8,4,11,0,7,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step424685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424686⟩, True.intro⟩, True.intro⟩, step424687⟩, True.intro⟩, step424688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318994 : Forces 13 101 13 [1,8,4,11,0,7,10,0,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387808
  decide +kernel

theorem step226163 : Forces 13 101 12 [1,8,4,11,0,7,10,0,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318994
  decide +kernel

theorem step424689 : Forces 13 101 15 [1,8,4,0,11,7,10,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424690 : Forces 13 101 15 [1,8,4,14,11,7,10,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step441604 : Forces 13 101 16 [1,8,4,0,11,7,10,14,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441605 : Forces 13 101 16 [1,8,4,15,11,7,10,14,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step441606 : Forces 13 101 16 [1,8,4,0,11,7,10,14,6,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step424691 : Forces 13 101 15 [1,8,4,0,11,7,10,14,6,0,3,2] [] Required := by
  refine splitGap ?_ step441604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424692 : Forces 13 101 15 [1,8,4,0,11,7,10,0,6,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step387809 : Forces 13 101 14 [1,8,4,0,11,7,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step424689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424691⟩, True.intro⟩, step424692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318995 : Forces 13 101 13 [1,8,4,0,11,7,10,0,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387809
  decide +kernel

theorem step226164 : Forces 13 101 12 [1,8,4,0,11,7,10,0,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318995
  decide +kernel

theorem step226165 : Forces 13 101 12 [1,8,4,0,0,7,10,11,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step226166 : Forces 13 101 12 [1,8,4,0,0,7,10,0,6,11,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step148437 : Forces 13 101 11 [1,8,4,0,0,7,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step226162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step226163⟩, step226164⟩, True.intro⟩, True.intro⟩, step226165⟩, True.intro⟩, step226166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226167 : Forces 13 101 12 [1,8,4,0,0,7,0,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step226168 : Forces 13 101 12 [1,8,4,11,0,7,0,10,6,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step424693 : Forces 13 101 15 [1,8,4,0,11,7,0,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step424694 : Forces 13 101 15 [1,8,4,14,11,7,0,10,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step441607 : Forces 13 101 16 [1,8,4,0,11,7,14,10,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441608 : Forces 13 101 16 [1,8,4,15,11,7,14,10,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step441609 : Forces 13 101 16 [1,8,4,0,11,7,14,10,6,15,3,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step424695 : Forces 13 101 15 [1,8,4,0,11,7,14,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step441607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424696 : Forces 13 101 15 [1,8,4,0,11,7,0,10,6,14,3,2] [] Required := by
  refine priced 4 [(1,p 0x111ce6122106),(1,p 0x1ce7122106)] ?_
  decide +kernel

theorem step387810 : Forces 13 101 14 [1,8,4,0,11,7,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step424693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424694⟩, True.intro⟩, True.intro⟩, step424695⟩, True.intro⟩, True.intro⟩, step424696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318996 : Forces 13 101 13 [1,8,4,0,11,7,0,10,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387810
  decide +kernel

theorem step226169 : Forces 13 101 12 [1,8,4,0,11,7,0,10,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318996
  decide +kernel

theorem step424697 : Forces 13 101 15 [1,8,4,0,0,7,11,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step424698 : Forces 13 101 15 [1,8,4,14,0,7,11,10,6,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step424699 : Forces 13 101 15 [1,8,4,0,14,7,11,10,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step424700 : Forces 13 101 15 [1,8,4,0,0,7,11,10,6,14,3,2] [] Required := by
  refine priced 2 [(1,p 0x6922106)] ?_
  decide +kernel

theorem step387811 : Forces 13 101 14 [1,8,4,0,0,7,11,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step424697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424698⟩, step424699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318997 : Forces 13 101 13 [1,8,4,0,0,7,11,10,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387811
  decide +kernel

theorem step226170 : Forces 13 101 12 [1,8,4,0,0,7,11,10,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318997
  decide +kernel

theorem step226171 : Forces 13 101 12 [1,8,4,0,0,7,0,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step148438 : Forces 13 101 11 [1,8,4,0,0,7,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step226167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step226168⟩, step226169⟩, True.intro⟩, step226170⟩, True.intro⟩, True.intro⟩, step226171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148439 : Forces 13 101 11 [1,8,4,0,0,7,0,0,6,10,3,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step86885 : Forces 13 101 10 [1,8,4,0,0,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step148434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148435⟩, step148436⟩, True.intro⟩, step148437⟩, step148438⟩, True.intro⟩, step148439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42017 : Forces 13 101 9 [1,8,4,0,0,7,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step86885
  decide +kernel

theorem step42018 : Forces 13 101 9 [1,0,4,8,0,7,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(870,p 0x32629255324e61e314818a3122082),(217,p 0x3262924d324e61e314818a3122082),(435,p 0x3262924d320e61a314814a3122082),(217,p 0x2639ce14a50e1882)] ?_
  decide +kernel

theorem step86886 : Forces 13 101 10 [1,0,4,0,8,7,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step226172 : Forces 13 101 12 [1,9,4,0,8,7,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step226173 : Forces 13 101 12 [1,9,4,11,8,7,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step318998 : Forces 13 101 13 [1,9,4,0,8,7,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step318999 : Forces 13 101 13 [1,9,4,12,8,7,11,0,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step319000 : Forces 13 101 13 [1,9,4,0,8,7,11,12,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step319001 : Forces 13 101 13 [1,9,4,0,8,7,11,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step226174 : Forces 13 101 12 [1,9,4,0,8,7,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step318998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319000⟩, True.intro⟩, step319001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319002 : Forces 13 101 13 [1,9,4,0,8,7,0,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step319003 : Forces 13 101 13 [1,9,4,12,8,7,0,11,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448413 : Forces 13 101 17 [1,9,4,0,8,7,12,11,6,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448414 : Forces 13 101 17 [1,9,4,16,8,7,12,11,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step448415 : Forces 13 101 17 [1,9,4,0,8,7,12,11,6,16,3,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step441610 : Forces 13 101 16 [1,9,4,0,8,7,12,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step448413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424701 : Forces 13 101 15 [1,9,4,0,8,7,12,11,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step441610
  decide +kernel

theorem step387812 : Forces 13 101 14 [1,9,4,0,8,7,12,11,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step424701
  decide +kernel

theorem step319004 : Forces 13 101 13 [1,9,4,0,8,7,12,11,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step387812
  decide +kernel

theorem step319005 : Forces 13 101 13 [1,9,4,0,8,7,0,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226175 : Forces 13 101 12 [1,9,4,0,8,7,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step319002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step319003⟩, True.intro⟩, True.intro⟩, step319004⟩, True.intro⟩, True.intro⟩, step319005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226176 : Forces 13 101 12 [1,9,4,0,8,7,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step148440 : Forces 13 101 11 [1,9,4,0,8,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step226172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step226173⟩, True.intro⟩, True.intro⟩, step226174⟩, step226175⟩, True.intro⟩, step226176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86887 : Forces 13 101 10 [1,9,4,0,8,7,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148440
  decide +kernel

theorem step86888 : Forces 13 101 10 [1,0,4,9,8,7,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step148441 : Forces 13 101 11 [1,0,4,0,8,7,9,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step148442 : Forces 13 101 11 [1,10,4,0,8,7,9,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step148443 : Forces 13 101 11 [1,0,4,10,8,7,9,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step148444 : Forces 13 101 11 [1,0,4,0,8,7,9,10,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step148445 : Forces 13 101 11 [1,0,4,0,8,7,9,0,6,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step86889 : Forces 13 101 10 [1,0,4,0,8,7,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step148441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148442⟩, True.intro⟩, step148443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148444⟩, True.intro⟩, step148445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86890 : Forces 13 101 10 [1,0,4,0,8,7,0,9,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step86891 : Forces 13 101 10 [1,0,4,0,8,7,0,0,6,9,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step42019 : Forces 13 101 9 [1,0,4,0,8,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step86886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86887⟩, True.intro⟩, step86888⟩, True.intro⟩, True.intro⟩, step86889⟩, step86890⟩, True.intro⟩, step86891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86892 : Forces 13 101 10 [1,0,4,0,0,7,8,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step226177 : Forces 13 101 12 [1,9,4,0,0,7,8,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step226178 : Forces 13 101 12 [1,9,4,11,0,7,8,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step319006 : Forces 13 101 13 [1,9,4,0,11,7,8,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step319007 : Forces 13 101 13 [1,9,4,12,11,7,8,0,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step319008 : Forces 13 101 13 [1,9,4,0,11,7,8,12,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step319009 : Forces 13 101 13 [1,9,4,0,11,7,8,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step226179 : Forces 13 101 12 [1,9,4,0,11,7,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step319006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step319007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319008⟩, True.intro⟩, step319009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319010 : Forces 13 101 13 [1,9,4,0,0,7,8,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step319011 : Forces 13 101 13 [1,9,4,12,0,7,8,11,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step319012 : Forces 13 101 13 [1,9,4,0,12,7,8,11,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step319013 : Forces 13 101 13 [1,9,4,0,0,7,8,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226180 : Forces 13 101 12 [1,9,4,0,0,7,8,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step319010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step319011⟩, step319012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226181 : Forces 13 101 12 [1,9,4,0,0,7,8,0,6,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step148446 : Forces 13 101 11 [1,9,4,0,0,7,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step226177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step226178⟩, step226179⟩, True.intro⟩, True.intro⟩, step226180⟩, True.intro⟩, step226181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86893 : Forces 13 101 10 [1,9,4,0,0,7,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148446
  decide +kernel

theorem step86894 : Forces 13 101 10 [1,0,4,9,0,7,8,0,6,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x1931492a4a0e25061e314818a3122082),(3,p 0x193149264a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830d14a4122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step148447 : Forces 13 101 11 [1,0,4,0,9,7,8,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step148448 : Forces 13 101 11 [1,10,4,0,9,7,8,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step148449 : Forces 13 101 11 [1,0,4,10,9,7,8,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step148450 : Forces 13 101 11 [1,0,4,0,9,7,8,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step148451 : Forces 13 101 11 [1,0,4,0,9,7,8,0,6,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86895 : Forces 13 101 10 [1,0,4,0,9,7,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step148447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148448⟩, True.intro⟩, step148449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148450⟩, True.intro⟩, step148451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86896 : Forces 13 101 10 [1,0,4,0,0,7,8,9,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step86897 : Forces 13 101 10 [1,0,4,0,0,7,8,0,6,9,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step42020 : Forces 13 101 9 [1,0,4,0,0,7,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step86892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86893⟩, True.intro⟩, step86894⟩, step86895⟩, True.intro⟩, True.intro⟩, step86896⟩, True.intro⟩, step86897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86898 : Forces 13 101 10 [1,0,4,0,0,7,0,8,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step86899 : Forces 13 101 10 [1,9,4,0,0,7,0,8,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step148452 : Forces 13 101 11 [1,0,4,9,0,7,0,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step148453 : Forces 13 101 11 [1,10,4,9,0,7,0,8,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148454 : Forces 13 101 11 [1,0,4,9,10,7,0,8,6,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step148455 : Forces 13 101 11 [1,0,4,9,0,7,10,8,6,0,3,2] [] Required := by
  refine priced 10003 [(1071,p 0x32629229481e314818a3122082),(358,p 0x32629229481e314814a3122082),(357,p 0x14a50e1882)] ?_
  decide +kernel

theorem step148456 : Forces 13 101 11 [1,0,4,9,0,7,0,8,6,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step86900 : Forces 13 101 10 [1,0,4,9,0,7,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step148452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148453⟩, True.intro⟩, True.intro⟩, step148454⟩, True.intro⟩, step148455⟩, True.intro⟩, True.intro⟩, step148456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148457 : Forces 13 101 11 [1,0,4,0,9,7,0,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step148458 : Forces 13 101 11 [1,10,4,0,9,7,0,8,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148459 : Forces 13 101 11 [1,0,4,10,9,7,0,8,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step226182 : Forces 13 101 12 [1,0,4,0,9,7,10,8,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226183 : Forces 13 101 12 [1,11,4,0,9,7,10,8,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step226184 : Forces 13 101 12 [1,0,4,11,9,7,10,8,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step226185 : Forces 13 101 12 [1,0,4,0,9,7,10,8,6,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step148460 : Forces 13 101 11 [1,0,4,0,9,7,10,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step226182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226183⟩, True.intro⟩, step226184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148461 : Forces 13 101 11 [1,0,4,0,9,7,0,8,6,10,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step86901 : Forces 13 101 10 [1,0,4,0,9,7,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step148457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148458⟩, True.intro⟩, step148459⟩, True.intro⟩, True.intro⟩, step148460⟩, True.intro⟩, True.intro⟩, step148461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148462 : Forces 13 101 11 [1,0,4,0,0,7,9,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step148463 : Forces 13 101 11 [1,10,4,0,0,7,9,8,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148464 : Forces 13 101 11 [1,0,4,10,0,7,9,8,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step148465 : Forces 13 101 11 [1,0,4,0,10,7,9,8,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step148466 : Forces 13 101 11 [1,0,4,0,0,7,9,8,6,10,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step86902 : Forces 13 101 10 [1,0,4,0,0,7,9,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step148462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148463⟩, True.intro⟩, step148464⟩, step148465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86903 : Forces 13 101 10 [1,0,4,0,0,7,0,8,6,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42021 : Forces 13 101 9 [1,0,4,0,0,7,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step86898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86899⟩, True.intro⟩, step86900⟩, step86901⟩, True.intro⟩, step86902⟩, True.intro⟩, True.intro⟩, step86903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42022 : Forces 13 101 9 [1,0,4,0,0,7,0,0,6,8,3,2] [] Required := by
  refine priced 10003 [(455,p 0xcaa49cc3cd1883122082),(795,p 0xaa239cc3cd14830e1882),(227,p 0xa9e39cc34910830e1882),(796,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step19061 : Forces 13 101 8 [1,0,4,0,0,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42017⟩, True.intro⟩, step42018⟩, step42019⟩, True.intro⟩, step42020⟩, step42021⟩, True.intro⟩, step42022⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
