import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42325 : Forces 13 101 9 [1,0,6,0,4,0,0,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step149702 : Forces 13 101 11 [1,8,6,0,4,0,0,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step149703 : Forces 13 101 11 [1,8,6,10,4,0,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step149704 : Forces 13 101 11 [1,8,6,0,4,10,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step228303 : Forces 13 101 12 [1,8,6,0,4,0,10,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step228304 : Forces 13 101 12 [1,8,6,11,4,0,10,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step228305 : Forces 13 101 12 [1,8,6,0,4,11,10,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step321784 : Forces 13 101 13 [1,8,6,0,4,0,10,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321785 : Forces 13 101 13 [1,8,6,12,4,0,10,11,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step389375 : Forces 13 101 14 [1,8,6,0,4,12,10,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389376 : Forces 13 101 14 [1,8,6,13,4,12,10,11,7,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step389377 : Forces 13 101 14 [1,8,6,0,4,12,10,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step321786 : Forces 13 101 13 [1,8,6,0,4,12,10,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step389375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321787 : Forces 13 101 13 [1,8,6,0,4,0,10,11,7,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step228306 : Forces 13 101 12 [1,8,6,0,4,0,10,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step321784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321785⟩, True.intro⟩, step321786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228307 : Forces 13 101 12 [1,8,6,0,4,0,10,0,7,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step149705 : Forces 13 101 11 [1,8,6,0,4,0,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step228303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228304⟩, True.intro⟩, step228305⟩, True.intro⟩, step228306⟩, True.intro⟩, step228307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228308 : Forces 13 101 12 [1,8,6,0,4,0,0,10,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step228309 : Forces 13 101 12 [1,8,6,11,4,0,0,10,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step228310 : Forces 13 101 12 [1,8,6,0,4,11,0,10,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step321788 : Forces 13 101 13 [1,8,6,0,4,0,11,10,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321789 : Forces 13 101 13 [1,8,6,12,4,0,11,10,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step389378 : Forces 13 101 14 [1,8,6,0,4,12,11,10,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389379 : Forces 13 101 14 [1,8,6,13,4,12,11,10,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step389380 : Forces 13 101 14 [1,8,6,0,4,12,11,10,7,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321790 : Forces 13 101 13 [1,8,6,0,4,12,11,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step389378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321791 : Forces 13 101 13 [1,8,6,0,4,0,11,10,7,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228311 : Forces 13 101 12 [1,8,6,0,4,0,11,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step321788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321789⟩, True.intro⟩, step321790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228312 : Forces 13 101 12 [1,8,6,0,4,0,0,10,7,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step149706 : Forces 13 101 11 [1,8,6,0,4,0,0,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step228308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228309⟩, True.intro⟩, step228310⟩, step228311⟩, True.intro⟩, True.intro⟩, step228312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149707 : Forces 13 101 11 [1,8,6,0,4,0,0,0,7,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step87605 : Forces 13 101 10 [1,8,6,0,4,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step149702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149703⟩, True.intro⟩, step149704⟩, step149705⟩, step149706⟩, True.intro⟩, step149707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42326 : Forces 13 101 9 [1,8,6,0,4,0,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87605
  decide +kernel

theorem step42327 : Forces 13 101 9 [1,0,6,8,4,0,0,0,7,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x3262926534c8314398818c31a3082),(2,p 0x3262926534c8314398818c3162882),(1,p 0x193149329a6398a1cc4162882),(2,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step87606 : Forces 13 101 10 [1,0,6,0,4,8,0,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step228313 : Forces 13 101 12 [1,9,6,0,4,8,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step228314 : Forces 13 101 12 [1,9,6,11,4,8,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step389381 : Forces 13 101 14 [1,9,6,0,4,8,11,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step389382 : Forces 13 101 14 [1,9,6,13,4,8,11,0,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step425589 : Forces 13 101 15 [1,9,6,0,4,8,11,13,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425590 : Forces 13 101 15 [1,9,6,14,4,8,11,13,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step425591 : Forces 13 101 15 [1,9,6,0,4,8,11,13,7,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389383 : Forces 13 101 14 [1,9,6,0,4,8,11,13,7,0,3,2] [] Required := by
  refine splitGap ?_ step425589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389384 : Forces 13 101 14 [1,9,6,0,4,8,11,0,7,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321792 : Forces 13 101 13 [1,9,6,0,4,8,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step389381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389383⟩, True.intro⟩, step389384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228315 : Forces 13 101 12 [1,9,6,0,4,8,11,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321792
  decide +kernel

theorem step389385 : Forces 13 101 14 [1,9,6,0,4,8,0,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389386 : Forces 13 101 14 [1,9,6,13,4,8,0,11,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step425592 : Forces 13 101 15 [1,9,6,0,4,8,13,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425593 : Forces 13 101 15 [1,9,6,14,4,8,13,11,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step425594 : Forces 13 101 15 [1,9,6,0,4,8,13,11,7,14,3,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step389387 : Forces 13 101 14 [1,9,6,0,4,8,13,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step425592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389388 : Forces 13 101 14 [1,9,6,0,4,8,0,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step321793 : Forces 13 101 13 [1,9,6,0,4,8,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step389385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389386⟩, True.intro⟩, True.intro⟩, step389387⟩, True.intro⟩, True.intro⟩, step389388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228316 : Forces 13 101 12 [1,9,6,0,4,8,0,11,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321793
  decide +kernel

theorem step228317 : Forces 13 101 12 [1,9,6,0,4,8,0,0,7,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149708 : Forces 13 101 11 [1,9,6,0,4,8,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step228313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228314⟩, True.intro⟩, True.intro⟩, step228315⟩, step228316⟩, True.intro⟩, step228317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87607 : Forces 13 101 10 [1,9,6,0,4,8,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149708
  decide +kernel

theorem step87608 : Forces 13 101 10 [1,0,6,9,4,8,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step149709 : Forces 13 101 11 [1,0,6,0,4,8,9,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step149710 : Forces 13 101 11 [1,10,6,0,4,8,9,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step149711 : Forces 13 101 11 [1,0,6,10,4,8,9,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step149712 : Forces 13 101 11 [1,0,6,0,4,8,9,10,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step149713 : Forces 13 101 11 [1,0,6,0,4,8,9,0,7,10,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step87609 : Forces 13 101 10 [1,0,6,0,4,8,9,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step149709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149710⟩, True.intro⟩, step149711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149712⟩, True.intro⟩, step149713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149714 : Forces 13 101 11 [1,0,6,0,4,8,0,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step149715 : Forces 13 101 11 [1,10,6,0,4,8,0,9,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step149716 : Forces 13 101 11 [1,0,6,10,4,8,0,9,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step228318 : Forces 13 101 12 [1,0,6,0,4,8,10,9,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step228319 : Forces 13 101 12 [1,11,6,0,4,8,10,9,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step228320 : Forces 13 101 12 [1,0,6,11,4,8,10,9,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step228321 : Forces 13 101 12 [1,0,6,0,4,8,10,9,7,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149717 : Forces 13 101 11 [1,0,6,0,4,8,10,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step228318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228319⟩, True.intro⟩, step228320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149718 : Forces 13 101 11 [1,0,6,0,4,8,0,9,7,10,3,2] [] Required := by
  refine priced 10002 [(294,p 0x1320e610728d1883162882),(882,p 0x1320e610728d18830e1882),(295,p 0x1320e60e728d18830e1882)] ?_
  decide +kernel

theorem step87610 : Forces 13 101 10 [1,0,6,0,4,8,0,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step149714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149715⟩, True.intro⟩, step149716⟩, True.intro⟩, True.intro⟩, step149717⟩, True.intro⟩, True.intro⟩, step149718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87611 : Forces 13 101 10 [1,0,6,0,4,8,0,0,7,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42328 : Forces 13 101 9 [1,0,6,0,4,8,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step87606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87607⟩, True.intro⟩, step87608⟩, True.intro⟩, True.intro⟩, step87609⟩, step87610⟩, True.intro⟩, step87611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87612 : Forces 13 101 10 [1,0,6,0,4,0,8,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step228322 : Forces 13 101 12 [1,9,6,0,4,0,8,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step228323 : Forces 13 101 12 [1,9,6,11,4,0,8,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step228324 : Forces 13 101 12 [1,9,6,0,4,11,8,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step321794 : Forces 13 101 13 [1,9,6,0,4,0,8,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321795 : Forces 13 101 13 [1,9,6,12,4,0,8,11,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step321796 : Forces 13 101 13 [1,9,6,0,4,12,8,11,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step321797 : Forces 13 101 13 [1,9,6,0,4,0,8,11,7,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step228325 : Forces 13 101 12 [1,9,6,0,4,0,8,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step321794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321795⟩, True.intro⟩, step321796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228326 : Forces 13 101 12 [1,9,6,0,4,0,8,0,7,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149719 : Forces 13 101 11 [1,9,6,0,4,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step228322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228323⟩, True.intro⟩, step228324⟩, True.intro⟩, step228325⟩, True.intro⟩, step228326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87613 : Forces 13 101 10 [1,9,6,0,4,0,8,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149719
  decide +kernel

theorem step87614 : Forces 13 101 10 [1,0,6,9,4,0,8,0,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step149720 : Forces 13 101 11 [1,0,6,0,4,9,8,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step149721 : Forces 13 101 11 [1,10,6,0,4,9,8,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step149722 : Forces 13 101 11 [1,0,6,10,4,9,8,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step149723 : Forces 13 101 11 [1,0,6,0,4,9,8,10,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step149724 : Forces 13 101 11 [1,0,6,0,4,9,8,0,7,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step87615 : Forces 13 101 10 [1,0,6,0,4,9,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step149720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149721⟩, True.intro⟩, step149722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149723⟩, True.intro⟩, step149724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149725 : Forces 13 101 11 [1,0,6,0,4,0,8,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step149726 : Forces 13 101 11 [1,10,6,0,4,0,8,9,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step149727 : Forces 13 101 11 [1,0,6,10,4,0,8,9,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step228327 : Forces 13 101 12 [1,0,6,0,4,10,8,9,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step228328 : Forces 13 101 12 [1,11,6,0,4,10,8,9,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step228329 : Forces 13 101 12 [1,0,6,11,4,10,8,9,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step228330 : Forces 13 101 12 [1,0,6,0,4,10,8,9,7,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149728 : Forces 13 101 11 [1,0,6,0,4,10,8,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step228327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228328⟩, True.intro⟩, step228329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149729 : Forces 13 101 11 [1,0,6,0,4,0,8,9,7,10,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step87616 : Forces 13 101 10 [1,0,6,0,4,0,8,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step149725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149726⟩, True.intro⟩, step149727⟩, True.intro⟩, step149728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87617 : Forces 13 101 10 [1,0,6,0,4,0,8,0,7,9,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42329 : Forces 13 101 9 [1,0,6,0,4,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step87612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87613⟩, True.intro⟩, step87614⟩, True.intro⟩, step87615⟩, True.intro⟩, step87616⟩, True.intro⟩, step87617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87618 : Forces 13 101 10 [1,0,6,0,4,0,0,8,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step87619 : Forces 13 101 10 [1,9,6,0,4,0,0,8,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step87620 : Forces 13 101 10 [1,0,6,9,4,0,0,8,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step149730 : Forces 13 101 11 [1,0,6,0,4,9,0,8,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step321798 : Forces 13 101 13 [1,10,6,0,4,9,0,8,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step321799 : Forces 13 101 13 [1,10,6,12,4,9,0,8,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step425595 : Forces 13 101 15 [1,10,6,0,4,9,12,8,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425596 : Forces 13 101 15 [1,10,6,14,4,9,12,8,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step425597 : Forces 13 101 15 [1,10,6,0,4,9,12,8,7,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step389389 : Forces 13 101 14 [1,10,6,0,4,9,12,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step425595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321800 : Forces 13 101 13 [1,10,6,0,4,9,12,8,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step389389
  decide +kernel

theorem step321801 : Forces 13 101 13 [1,10,6,0,4,9,0,8,7,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228331 : Forces 13 101 12 [1,10,6,0,4,9,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step321798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321799⟩, True.intro⟩, True.intro⟩, step321800⟩, True.intro⟩, True.intro⟩, step321801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149731 : Forces 13 101 11 [1,10,6,0,4,9,0,8,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step228331
  decide +kernel

theorem step149732 : Forces 13 101 11 [1,0,6,10,4,9,0,8,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step228332 : Forces 13 101 12 [1,0,6,0,4,9,10,8,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step228333 : Forces 13 101 12 [1,11,6,0,4,9,10,8,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step228334 : Forces 13 101 12 [1,0,6,11,4,9,10,8,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step228335 : Forces 13 101 12 [1,0,6,0,4,9,10,8,7,11,3,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step149733 : Forces 13 101 11 [1,0,6,0,4,9,10,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step228332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228333⟩, True.intro⟩, step228334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149734 : Forces 13 101 11 [1,0,6,0,4,9,0,8,7,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87621 : Forces 13 101 10 [1,0,6,0,4,9,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step149730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149731⟩, True.intro⟩, step149732⟩, True.intro⟩, True.intro⟩, step149733⟩, True.intro⟩, True.intro⟩, step149734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149735 : Forces 13 101 11 [1,0,6,0,4,0,9,8,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step149736 : Forces 13 101 11 [1,10,6,0,4,0,9,8,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step149737 : Forces 13 101 11 [1,0,6,10,4,0,9,8,7,0,3,2] [] Required := by
  refine priced 10000 [(882,p 0xc98a48c520528e4c8314398818c3162882),(294,p 0xc94a48f18c5122082),(295,p 0x18c60e1882)] ?_
  decide +kernel

theorem step149738 : Forces 13 101 11 [1,0,6,0,4,10,9,8,7,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882)] ?_
  decide +kernel

theorem step149739 : Forces 13 101 11 [1,0,6,0,4,0,9,8,7,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87622 : Forces 13 101 10 [1,0,6,0,4,0,9,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step149735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149736⟩, True.intro⟩, step149737⟩, True.intro⟩, step149738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87623 : Forces 13 101 10 [1,0,6,0,4,0,0,8,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step42330 : Forces 13 101 9 [1,0,6,0,4,0,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step87618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87619⟩, True.intro⟩, step87620⟩, True.intro⟩, step87621⟩, step87622⟩, True.intro⟩, True.intro⟩, step87623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42331 : Forces 13 101 9 [1,0,6,0,4,0,0,0,7,8,3,2] [] Required := by
  refine priced 10002 [(417,p 0xcb2890628f1883162882),(1041,p 0x9a278c628b14830e1882),(625,p 0x2689e318a14840e1882)] ?_
  decide +kernel

theorem step19137 : Forces 13 101 8 [1,0,6,0,4,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step42325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42326⟩, True.intro⟩, step42327⟩, True.intro⟩, step42328⟩, step42329⟩, step42330⟩, True.intro⟩, step42331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42332 : Forces 13 101 9 [1,0,6,0,4,0,0,0,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step42333 : Forces 13 101 9 [1,8,6,0,4,0,0,0,0,7,3,2] [] Required := by
  refine priced 2 [(1,p 0x154513463142908)] ?_
  decide +kernel

theorem step42334 : Forces 13 101 9 [1,0,6,8,4,0,0,0,0,7,3,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step42335 : Forces 13 101 9 [1,0,6,0,4,8,0,0,0,7,3,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step87624 : Forces 13 101 10 [1,0,6,0,4,0,8,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step87625 : Forces 13 101 10 [1,9,6,0,4,0,8,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step87626 : Forces 13 101 10 [1,0,6,9,4,0,8,0,0,7,3,2] [] Required := by
  refine priced 9999 [(833,p 0xcb2520e448314398818c3162882),(834,p 0xa90840f18c50a1082),(833,p 0x21080a1082)] ?_
  decide +kernel

theorem step87627 : Forces 13 101 10 [1,0,6,0,4,9,8,0,0,7,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(834,p 0x5d3210710830b14830e1882),(833,p 0x553210710830b10830e1882)] ?_
  decide +kernel

theorem step228336 : Forces 13 101 12 [1,0,6,0,4,0,8,9,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step228337 : Forces 13 101 12 [1,11,6,0,4,0,8,9,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step228338 : Forces 13 101 12 [1,0,6,11,4,0,8,9,0,7,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step389390 : Forces 13 101 14 [1,0,6,0,4,11,8,9,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step389391 : Forces 13 101 14 [1,13,6,0,4,11,8,9,0,7,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step389392 : Forces 13 101 14 [1,0,6,13,4,11,8,9,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step389393 : Forces 13 101 14 [1,0,6,0,4,11,8,9,13,7,3,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step321802 : Forces 13 101 13 [1,0,6,0,4,11,8,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step389390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step389391⟩, True.intro⟩, step389392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228339 : Forces 13 101 12 [1,0,6,0,4,11,8,9,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step321802
  decide +kernel

theorem step228340 : Forces 13 101 12 [1,0,6,0,4,0,8,9,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step149740 : Forces 13 101 11 [1,0,6,0,4,0,8,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step228336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228337⟩, True.intro⟩, step228338⟩, True.intro⟩, step228339⟩, True.intro⟩, True.intro⟩, step228340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87628 : Forces 13 101 10 [1,0,6,0,4,0,8,9,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step149740
  decide +kernel

theorem step87629 : Forces 13 101 10 [1,0,6,0,4,0,8,0,9,7,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42336 : Forces 13 101 9 [1,0,6,0,4,0,8,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step87624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87625⟩, True.intro⟩, step87626⟩, True.intro⟩, step87627⟩, True.intro⟩, step87628⟩, step87629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87630 : Forces 13 101 10 [1,0,6,0,4,0,0,8,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step87631 : Forces 13 101 10 [1,9,6,0,4,0,0,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step87632 : Forces 13 101 10 [1,0,6,9,4,0,0,8,0,7,3,2] [] Required := by
  refine priced 8 [(1,p 0xc989411447314318818c3162882),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step228341 : Forces 13 101 12 [1,0,6,0,4,9,0,8,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step228342 : Forces 13 101 12 [1,11,6,0,4,9,0,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step228343 : Forces 13 101 12 [1,0,6,11,4,9,0,8,0,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step425598 : Forces 13 101 15 [1,0,6,0,4,9,11,8,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step425599 : Forces 13 101 15 [1,14,6,0,4,9,11,8,0,7,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step425600 : Forces 13 101 15 [1,0,6,14,4,9,11,8,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step425601 : Forces 13 101 15 [1,0,6,0,4,9,11,8,14,7,3,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step389394 : Forces 13 101 14 [1,0,6,0,4,9,11,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step425598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step425599⟩, True.intro⟩, step425600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321803 : Forces 13 101 13 [1,0,6,0,4,9,11,8,0,7,3,2] [] Required := by
  refine advance 4 6 ?_ step389394
  decide +kernel

theorem step228344 : Forces 13 101 12 [1,0,6,0,4,9,11,8,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step321803
  decide +kernel

theorem step228345 : Forces 13 101 12 [1,0,6,0,4,9,0,8,11,7,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1120e610728d1883122082),(715,p 0x1120e60e728d10830e1882),(714,p 0x1e39cc10840a1082),(714,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step149741 : Forces 13 101 11 [1,0,6,0,4,9,0,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step228341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228342⟩, True.intro⟩, step228343⟩, True.intro⟩, True.intro⟩, step228344⟩, True.intro⟩, step228345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87633 : Forces 13 101 10 [1,0,6,0,4,9,0,8,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step149741
  decide +kernel

theorem step228346 : Forces 13 101 12 [1,0,6,0,4,0,9,8,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step228347 : Forces 13 101 12 [1,11,6,0,4,0,9,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step228348 : Forces 13 101 12 [1,0,6,11,4,0,9,8,0,7,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step389395 : Forces 13 101 14 [1,0,6,0,4,11,9,8,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step389396 : Forces 13 101 14 [1,13,6,0,4,11,9,8,0,7,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step389397 : Forces 13 101 14 [1,0,6,13,4,11,9,8,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step389398 : Forces 13 101 14 [1,0,6,0,4,11,9,8,13,7,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step321804 : Forces 13 101 13 [1,0,6,0,4,11,9,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step389395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step389396⟩, True.intro⟩, step389397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228349 : Forces 13 101 12 [1,0,6,0,4,11,9,8,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step321804
  decide +kernel

theorem step228350 : Forces 13 101 12 [1,0,6,0,4,0,9,8,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step149742 : Forces 13 101 11 [1,0,6,0,4,0,9,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step228346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228347⟩, True.intro⟩, step228348⟩, True.intro⟩, step228349⟩, True.intro⟩, True.intro⟩, step228350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87634 : Forces 13 101 10 [1,0,6,0,4,0,9,8,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step149742
  decide +kernel

theorem step87635 : Forces 13 101 10 [1,0,6,0,4,0,0,8,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step42337 : Forces 13 101 9 [1,0,6,0,4,0,0,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step87630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87631⟩, True.intro⟩, step87632⟩, True.intro⟩, step87633⟩, step87634⟩, True.intro⟩, step87635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42338 : Forces 13 101 9 [1,0,6,0,4,0,0,0,8,7,3,2] [] Required := by
  refine priced 10002 [(417,p 0xcb2890628f1883162882),(1041,p 0x9a278c628b14830e1882),(625,p 0x2689e318a14840e1882)] ?_
  decide +kernel

theorem step19138 : Forces 13 101 8 [1,0,6,0,4,0,0,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step42332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42333⟩, True.intro⟩, step42334⟩, True.intro⟩, step42335⟩, step42336⟩, step42337⟩, step42338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19139 : Forces 13 101 8 [1,0,0,6,4,0,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca699062873105962882),(1,p 0xcb29a688e62863104922082),(1,p 0x6534d13c631438e1882)] ?_
  decide +kernel

end Pure13L101
