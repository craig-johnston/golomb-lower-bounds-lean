import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42477 : Forces 13 101 9 [1,0,7,0,4,0,0,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step150057 : Forces 13 101 11 [1,8,7,0,4,0,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step150058 : Forces 13 101 11 [1,8,7,10,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step229024 : Forces 13 101 12 [1,8,7,0,4,10,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step229025 : Forces 13 101 12 [1,8,7,11,4,10,0,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step322728 : Forces 13 101 13 [1,8,7,0,4,10,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step322729 : Forces 13 101 13 [1,8,7,12,4,10,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step390060 : Forces 13 101 14 [1,8,7,0,4,10,11,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step390061 : Forces 13 101 14 [1,8,7,13,4,10,11,12,6,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step390062 : Forces 13 101 14 [1,8,7,0,4,10,11,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322730 : Forces 13 101 13 [1,8,7,0,4,10,11,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step390060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322731 : Forces 13 101 13 [1,8,7,0,4,10,11,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229026 : Forces 13 101 12 [1,8,7,0,4,10,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322730⟩, True.intro⟩, step322731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322732 : Forces 13 101 13 [1,8,7,0,4,10,0,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step322733 : Forces 13 101 13 [1,8,7,12,4,10,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step390063 : Forces 13 101 14 [1,8,7,0,4,10,12,11,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step390064 : Forces 13 101 14 [1,8,7,13,4,10,12,11,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step390065 : Forces 13 101 14 [1,8,7,0,4,10,12,11,6,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step322734 : Forces 13 101 13 [1,8,7,0,4,10,12,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step390063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322735 : Forces 13 101 13 [1,8,7,0,4,10,0,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229027 : Forces 13 101 12 [1,8,7,0,4,10,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step322732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322733⟩, True.intro⟩, True.intro⟩, step322734⟩, True.intro⟩, True.intro⟩, step322735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229028 : Forces 13 101 12 [1,8,7,0,4,10,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150059 : Forces 13 101 11 [1,8,7,0,4,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step229024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229025⟩, True.intro⟩, True.intro⟩, step229026⟩, step229027⟩, True.intro⟩, step229028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229029 : Forces 13 101 12 [1,8,7,0,4,0,10,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step229030 : Forces 13 101 12 [1,8,7,11,4,0,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step229031 : Forces 13 101 12 [1,8,7,0,4,11,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step322736 : Forces 13 101 13 [1,8,7,0,4,0,10,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step322737 : Forces 13 101 13 [1,8,7,12,4,0,10,11,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step322738 : Forces 13 101 13 [1,8,7,0,4,12,10,11,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step322739 : Forces 13 101 13 [1,8,7,0,4,0,10,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229032 : Forces 13 101 12 [1,8,7,0,4,0,10,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step322736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322737⟩, True.intro⟩, step322738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229033 : Forces 13 101 12 [1,8,7,0,4,0,10,0,6,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150060 : Forces 13 101 11 [1,8,7,0,4,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step229029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229030⟩, True.intro⟩, step229031⟩, True.intro⟩, step229032⟩, True.intro⟩, step229033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150061 : Forces 13 101 11 [1,8,7,0,4,0,0,10,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step150062 : Forces 13 101 11 [1,8,7,0,4,0,0,0,6,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step87930 : Forces 13 101 10 [1,8,7,0,4,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150058⟩, True.intro⟩, step150059⟩, step150060⟩, step150061⟩, True.intro⟩, step150062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42478 : Forces 13 101 9 [1,8,7,0,4,0,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87930
  decide +kernel

theorem step42479 : Forces 13 101 9 [1,0,7,8,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x3262926534c8314398818c31a3082),(2,p 0x3262926534c8314398818c3162882),(1,p 0x193149329a6398a1cc4162882),(2,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step87931 : Forces 13 101 10 [1,0,7,0,4,8,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step229034 : Forces 13 101 12 [1,9,7,0,4,8,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step229035 : Forces 13 101 12 [1,9,7,11,4,8,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step390066 : Forces 13 101 14 [1,9,7,0,4,8,11,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step390067 : Forces 13 101 14 [1,9,7,13,4,8,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step390068 : Forces 13 101 14 [1,9,7,0,4,8,11,13,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step390069 : Forces 13 101 14 [1,9,7,0,4,8,11,0,6,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step322740 : Forces 13 101 13 [1,9,7,0,4,8,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step390066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390068⟩, True.intro⟩, step390069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229036 : Forces 13 101 12 [1,9,7,0,4,8,11,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step322740
  decide +kernel

theorem step229037 : Forces 13 101 12 [1,9,7,0,4,8,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step229038 : Forces 13 101 12 [1,9,7,0,4,8,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150063 : Forces 13 101 11 [1,9,7,0,4,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step229034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229035⟩, True.intro⟩, True.intro⟩, step229036⟩, step229037⟩, True.intro⟩, step229038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87932 : Forces 13 101 10 [1,9,7,0,4,8,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150063
  decide +kernel

theorem step87933 : Forces 13 101 10 [1,0,7,9,4,8,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step150064 : Forces 13 101 11 [1,0,7,0,4,8,9,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step150065 : Forces 13 101 11 [1,10,7,0,4,8,9,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step150066 : Forces 13 101 11 [1,0,7,10,4,8,9,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step150067 : Forces 13 101 11 [1,0,7,0,4,8,9,10,6,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step150068 : Forces 13 101 11 [1,0,7,0,4,8,9,0,6,10,3,2] [] Required := by
  refine collision 4 7 8 12 21 ?_
  decide +kernel

theorem step87934 : Forces 13 101 10 [1,0,7,0,4,8,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150065⟩, True.intro⟩, step150066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150067⟩, True.intro⟩, step150068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150069 : Forces 13 101 11 [1,0,7,0,4,8,0,9,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step390070 : Forces 13 101 14 [1,10,7,0,4,8,0,9,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390071 : Forces 13 101 14 [1,10,7,13,4,8,0,9,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step425973 : Forces 13 101 15 [1,10,7,0,4,8,13,9,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425974 : Forces 13 101 15 [1,10,7,14,4,8,13,9,6,0,3,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step425975 : Forces 13 101 15 [1,10,7,0,4,8,13,9,6,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step390072 : Forces 13 101 14 [1,10,7,0,4,8,13,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step425973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390073 : Forces 13 101 14 [1,10,7,0,4,8,0,9,6,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step322741 : Forces 13 101 13 [1,10,7,0,4,8,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step390070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390071⟩, True.intro⟩, True.intro⟩, step390072⟩, True.intro⟩, True.intro⟩, step390073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229039 : Forces 13 101 12 [1,10,7,0,4,8,0,9,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step322741
  decide +kernel

theorem step150070 : Forces 13 101 11 [1,10,7,0,4,8,0,9,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step229039
  decide +kernel

theorem step150071 : Forces 13 101 11 [1,0,7,10,4,8,0,9,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step150072 : Forces 13 101 11 [1,0,7,0,4,8,10,9,6,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step150073 : Forces 13 101 11 [1,0,7,0,4,8,0,9,6,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87935 : Forces 13 101 10 [1,0,7,0,4,8,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step150069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150070⟩, True.intro⟩, step150071⟩, True.intro⟩, True.intro⟩, step150072⟩, True.intro⟩, True.intro⟩, step150073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87936 : Forces 13 101 10 [1,0,7,0,4,8,0,0,6,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42480 : Forces 13 101 9 [1,0,7,0,4,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87932⟩, True.intro⟩, step87933⟩, True.intro⟩, True.intro⟩, step87934⟩, step87935⟩, True.intro⟩, step87936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87937 : Forces 13 101 10 [1,0,7,0,4,0,8,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step229040 : Forces 13 101 12 [1,9,7,0,4,0,8,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step229041 : Forces 13 101 12 [1,9,7,11,4,0,8,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step322742 : Forces 13 101 13 [1,9,7,0,4,11,8,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step322743 : Forces 13 101 13 [1,9,7,12,4,11,8,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step390074 : Forces 13 101 14 [1,9,7,0,4,11,8,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step390075 : Forces 13 101 14 [1,9,7,13,4,11,8,12,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step390076 : Forces 13 101 14 [1,9,7,0,4,11,8,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322744 : Forces 13 101 13 [1,9,7,0,4,11,8,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step390074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322745 : Forces 13 101 13 [1,9,7,0,4,11,8,0,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229042 : Forces 13 101 12 [1,9,7,0,4,11,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322744⟩, True.intro⟩, step322745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229043 : Forces 13 101 12 [1,9,7,0,4,0,8,11,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step229044 : Forces 13 101 12 [1,9,7,0,4,0,8,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150074 : Forces 13 101 11 [1,9,7,0,4,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step229040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229041⟩, True.intro⟩, step229042⟩, True.intro⟩, step229043⟩, True.intro⟩, step229044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87938 : Forces 13 101 10 [1,9,7,0,4,0,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150074
  decide +kernel

theorem step87939 : Forces 13 101 10 [1,0,7,9,4,0,8,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step150075 : Forces 13 101 11 [1,0,7,0,4,9,8,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step150076 : Forces 13 101 11 [1,10,7,0,4,9,8,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step150077 : Forces 13 101 11 [1,0,7,10,4,9,8,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step150078 : Forces 13 101 11 [1,0,7,0,4,9,8,10,6,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step150079 : Forces 13 101 11 [1,0,7,0,4,9,8,0,6,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step87940 : Forces 13 101 10 [1,0,7,0,4,9,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150076⟩, True.intro⟩, step150077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150078⟩, True.intro⟩, step150079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150080 : Forces 13 101 11 [1,0,7,0,4,0,8,9,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step150081 : Forces 13 101 11 [1,10,7,0,4,0,8,9,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step150082 : Forces 13 101 11 [1,0,7,10,4,0,8,9,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step150083 : Forces 13 101 11 [1,0,7,0,4,10,8,9,6,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step150084 : Forces 13 101 11 [1,0,7,0,4,0,8,9,6,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87941 : Forces 13 101 10 [1,0,7,0,4,0,8,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step150080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150081⟩, True.intro⟩, step150082⟩, True.intro⟩, step150083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87942 : Forces 13 101 10 [1,0,7,0,4,0,8,0,6,9,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42481 : Forces 13 101 9 [1,0,7,0,4,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87938⟩, True.intro⟩, step87939⟩, True.intro⟩, step87940⟩, True.intro⟩, step87941⟩, True.intro⟩, step87942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87943 : Forces 13 101 10 [1,0,7,0,4,0,0,8,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step229045 : Forces 13 101 12 [1,9,7,0,4,0,0,8,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step229046 : Forces 13 101 12 [1,9,7,11,4,0,0,8,6,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c5209a6418a1cc40c61863083182),(833,p 0x32629231482689062863103186)] ?_
  decide +kernel

theorem step322746 : Forces 13 101 13 [1,9,7,0,4,11,0,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step322747 : Forces 13 101 13 [1,9,7,12,4,11,0,8,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step390077 : Forces 13 101 14 [1,9,7,0,4,11,12,8,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step390078 : Forces 13 101 14 [1,9,7,13,4,11,12,8,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step390079 : Forces 13 101 14 [1,9,7,0,4,11,12,8,6,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step322748 : Forces 13 101 13 [1,9,7,0,4,11,12,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step390077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322749 : Forces 13 101 13 [1,9,7,0,4,11,0,8,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229047 : Forces 13 101 12 [1,9,7,0,4,11,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step322746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322747⟩, True.intro⟩, True.intro⟩, step322748⟩, True.intro⟩, True.intro⟩, step322749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322750 : Forces 13 101 13 [1,9,7,0,4,0,11,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step322751 : Forces 13 101 13 [1,9,7,12,4,0,11,8,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step322752 : Forces 13 101 13 [1,9,7,0,4,12,11,8,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step322753 : Forces 13 101 13 [1,9,7,0,4,0,11,8,6,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229048 : Forces 13 101 12 [1,9,7,0,4,0,11,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step322750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322751⟩, True.intro⟩, step322752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229049 : Forces 13 101 12 [1,9,7,0,4,0,0,8,6,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150085 : Forces 13 101 11 [1,9,7,0,4,0,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step229045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229046⟩, True.intro⟩, step229047⟩, step229048⟩, True.intro⟩, True.intro⟩, step229049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87944 : Forces 13 101 10 [1,9,7,0,4,0,0,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150085
  decide +kernel

theorem step87945 : Forces 13 101 10 [1,0,7,9,4,0,0,8,6,0,3,2] [] Required := by
  refine priced 10002 [(789,p 0x19314918a4134c8314398818c3162882),(264,p 0x19314914a413447314318818c3162882),(263,p 0xc94a49318c6122082)] ?_
  decide +kernel

theorem step150086 : Forces 13 101 11 [1,0,7,0,4,9,0,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step322754 : Forces 13 101 13 [1,10,7,0,4,9,0,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step322755 : Forces 13 101 13 [1,10,7,12,4,9,0,8,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step442120 : Forces 13 101 16 [1,10,7,0,4,9,12,8,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442121 : Forces 13 101 16 [1,10,7,15,4,9,12,8,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step442122 : Forces 13 101 16 [1,10,7,0,4,9,12,8,6,15,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step425976 : Forces 13 101 15 [1,10,7,0,4,9,12,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step442120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390080 : Forces 13 101 14 [1,10,7,0,4,9,12,8,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step425976
  decide +kernel

theorem step322756 : Forces 13 101 13 [1,10,7,0,4,9,12,8,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390080
  decide +kernel

theorem step322757 : Forces 13 101 13 [1,10,7,0,4,9,0,8,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229050 : Forces 13 101 12 [1,10,7,0,4,9,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step322754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322755⟩, True.intro⟩, True.intro⟩, step322756⟩, True.intro⟩, True.intro⟩, step322757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150087 : Forces 13 101 11 [1,10,7,0,4,9,0,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step229050
  decide +kernel

theorem step150088 : Forces 13 101 11 [1,0,7,10,4,9,0,8,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step150089 : Forces 13 101 11 [1,0,7,0,4,9,10,8,6,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step150090 : Forces 13 101 11 [1,0,7,0,4,9,0,8,6,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step87946 : Forces 13 101 10 [1,0,7,0,4,9,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step150086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150087⟩, True.intro⟩, step150088⟩, True.intro⟩, True.intro⟩, step150089⟩, True.intro⟩, True.intro⟩, step150090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87947 : Forces 13 101 10 [1,0,7,0,4,0,9,8,6,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step87948 : Forces 13 101 10 [1,0,7,0,4,0,0,8,6,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42482 : Forces 13 101 9 [1,0,7,0,4,0,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step87943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87944⟩, True.intro⟩, step87945⟩, True.intro⟩, step87946⟩, step87947⟩, True.intro⟩, True.intro⟩, step87948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42483 : Forces 13 101 9 [1,0,7,0,4,0,0,0,6,8,3,2] [] Required := by
  refine priced 10002 [(417,p 0xcb2890628f1883162882),(1041,p 0x9a278c628b14830e1882),(625,p 0x2689e318a14840e1882)] ?_
  decide +kernel

theorem step19173 : Forces 13 101 8 [1,0,7,0,4,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42478⟩, True.intro⟩, step42479⟩, True.intro⟩, step42480⟩, step42481⟩, step42482⟩, True.intro⟩, step42483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42484 : Forces 13 101 9 [1,0,0,7,4,0,0,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca699062873105962882),(1,p 0x64c5249a688e62863104922082),(1,p 0x62944d13c631438e1882)] ?_
  decide +kernel

theorem step150091 : Forces 13 101 11 [1,8,0,7,4,0,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step150092 : Forces 13 101 11 [1,8,10,7,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step322758 : Forces 13 101 13 [1,8,0,7,4,10,0,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step322759 : Forces 13 101 13 [1,8,12,7,4,10,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step390081 : Forces 13 101 14 [1,8,0,7,4,10,12,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390082 : Forces 13 101 14 [1,8,13,7,4,10,12,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step442123 : Forces 13 101 16 [1,8,0,7,4,10,12,13,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442124 : Forces 13 101 16 [1,8,15,7,4,10,12,13,6,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step442125 : Forces 13 101 16 [1,8,0,7,4,10,12,13,6,15,3,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step425977 : Forces 13 101 15 [1,8,0,7,4,10,12,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step442123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390083 : Forces 13 101 14 [1,8,0,7,4,10,12,13,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step425977
  decide +kernel

theorem step390084 : Forces 13 101 14 [1,8,0,7,4,10,12,0,6,13,3,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step322760 : Forces 13 101 13 [1,8,0,7,4,10,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step390081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390083⟩, True.intro⟩, step390084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390085 : Forces 13 101 14 [1,8,0,7,4,10,0,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step390086 : Forces 13 101 14 [1,8,13,7,4,10,0,12,6,0,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step442126 : Forces 13 101 16 [1,8,0,7,4,10,13,12,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442127 : Forces 13 101 16 [1,8,15,7,4,10,13,12,6,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step442128 : Forces 13 101 16 [1,8,0,7,4,10,13,12,6,15,3,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step425978 : Forces 13 101 15 [1,8,0,7,4,10,13,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step442126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390087 : Forces 13 101 14 [1,8,0,7,4,10,13,12,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step425978
  decide +kernel

theorem step390088 : Forces 13 101 14 [1,8,0,7,4,10,0,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322761 : Forces 13 101 13 [1,8,0,7,4,10,0,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step390085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390087⟩, True.intro⟩, True.intro⟩, step390088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322762 : Forces 13 101 13 [1,8,0,7,4,10,0,0,6,12,3,2] [] Required := by
  refine collision 3 6 8 11 21 ?_
  decide +kernel

theorem step229051 : Forces 13 101 12 [1,8,0,7,4,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322760⟩, step322761⟩, True.intro⟩, step322762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150093 : Forces 13 101 11 [1,8,0,7,4,10,0,0,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step229051
  decide +kernel

theorem step322763 : Forces 13 101 13 [1,8,0,7,4,0,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step322764 : Forces 13 101 13 [1,8,12,7,4,0,10,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step390089 : Forces 13 101 14 [1,8,0,7,4,12,10,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390090 : Forces 13 101 14 [1,8,13,7,4,12,10,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step390091 : Forces 13 101 14 [1,8,0,7,4,12,10,13,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step390092 : Forces 13 101 14 [1,8,0,7,4,12,10,0,6,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step322765 : Forces 13 101 13 [1,8,0,7,4,12,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step390089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390091⟩, True.intro⟩, step390092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390093 : Forces 13 101 14 [1,8,0,7,4,0,10,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step390094 : Forces 13 101 14 [1,8,13,7,4,0,10,12,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step425979 : Forces 13 101 15 [1,8,0,7,4,13,10,12,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425980 : Forces 13 101 15 [1,8,14,7,4,13,10,12,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step425981 : Forces 13 101 15 [1,8,0,7,4,13,10,12,6,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step390095 : Forces 13 101 14 [1,8,0,7,4,13,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step425979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390096 : Forces 13 101 14 [1,8,0,7,4,0,10,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322766 : Forces 13 101 13 [1,8,0,7,4,0,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step390093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390094⟩, True.intro⟩, True.intro⟩, step390095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390097 : Forces 13 101 14 [1,8,0,7,4,0,10,0,6,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step390098 : Forces 13 101 14 [1,8,13,7,4,0,10,0,6,12,3,2] [] Required := by
  refine collision 1 3 8 11 21 ?_
  decide +kernel

theorem step390099 : Forces 13 101 14 [1,8,0,7,4,13,10,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step390100 : Forces 13 101 14 [1,8,0,7,4,0,10,13,6,12,3,2] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step322767 : Forces 13 101 13 [1,8,0,7,4,0,10,0,6,12,3,2] [] Required := by
  refine splitGap ?_ step390097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390098⟩, True.intro⟩, True.intro⟩, step390099⟩, True.intro⟩, step390100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229052 : Forces 13 101 12 [1,8,0,7,4,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322764⟩, True.intro⟩, True.intro⟩, step322765⟩, True.intro⟩, step322766⟩, True.intro⟩, step322767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150094 : Forces 13 101 11 [1,8,0,7,4,0,10,0,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step229052
  decide +kernel

theorem step322768 : Forces 13 101 13 [1,8,0,7,4,0,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step322769 : Forces 13 101 13 [1,8,12,7,4,0,0,10,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482689062873103186)] ?_
  decide +kernel

theorem step322770 : Forces 13 101 13 [1,8,0,7,4,12,0,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step390101 : Forces 13 101 14 [1,8,0,7,4,0,12,10,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step390102 : Forces 13 101 14 [1,8,13,7,4,0,12,10,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step425982 : Forces 13 101 15 [1,8,0,7,4,13,12,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425983 : Forces 13 101 15 [1,8,14,7,4,13,12,10,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step425984 : Forces 13 101 15 [1,8,0,7,4,13,12,10,6,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step390103 : Forces 13 101 14 [1,8,0,7,4,13,12,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step425982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390104 : Forces 13 101 14 [1,8,0,7,4,0,12,10,6,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step322771 : Forces 13 101 13 [1,8,0,7,4,0,12,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step390101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390102⟩, True.intro⟩, True.intro⟩, step390103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322772 : Forces 13 101 13 [1,8,0,7,4,0,0,10,6,12,3,2] [] Required := by
  refine priced 9 [(1,p 0x133c731431882c418820c2),(2,p 0xf34631418c6)] ?_
  decide +kernel

theorem step229053 : Forces 13 101 12 [1,8,0,7,4,0,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step322768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322769⟩, True.intro⟩, True.intro⟩, step322770⟩, step322771⟩, True.intro⟩, True.intro⟩, step322772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150095 : Forces 13 101 11 [1,8,0,7,4,0,0,10,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step229053
  decide +kernel

theorem step150096 : Forces 13 101 11 [1,8,0,7,4,0,0,0,6,10,3,2] [] Required := by
  refine priced 25 [(2,p 0x65344731439882c518828c2),(1,p 0x4d13c731431882c418820c2),(6,p 0x89e318c)] ?_
  decide +kernel

theorem step87949 : Forces 13 101 10 [1,8,0,7,4,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150092⟩, True.intro⟩, True.intro⟩, step150093⟩, step150094⟩, step150095⟩, True.intro⟩, step150096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42485 : Forces 13 101 9 [1,8,0,7,4,0,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87949
  decide +kernel

theorem step42486 : Forces 13 101 9 [1,0,8,7,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x3262926534c8314398818c31a3082),(2,p 0x3262926534c8314398818c3162882),(1,p 0x193149329a6398a1cc4162882),(2,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step42487 : Forces 13 101 9 [1,0,0,7,4,8,0,0,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32629265324e61072873906962882),(1,p 0x52941ce70a1082)] ?_
  decide +kernel

theorem step87950 : Forces 13 101 10 [1,0,0,7,4,0,8,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step322773 : Forces 13 101 13 [1,9,0,7,4,0,8,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step322774 : Forces 13 101 13 [1,9,12,7,4,0,8,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step390105 : Forces 13 101 14 [1,9,0,7,4,12,8,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390106 : Forces 13 101 14 [1,9,13,7,4,12,8,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step390107 : Forces 13 101 14 [1,9,0,7,4,12,8,13,6,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step390108 : Forces 13 101 14 [1,9,0,7,4,12,8,0,6,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step322775 : Forces 13 101 13 [1,9,0,7,4,12,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step390105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390107⟩, True.intro⟩, step390108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390109 : Forces 13 101 14 [1,9,0,7,4,0,8,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step390110 : Forces 13 101 14 [1,9,13,7,4,0,8,12,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step390111 : Forces 13 101 14 [1,9,0,7,4,13,8,12,6,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step390112 : Forces 13 101 14 [1,9,0,7,4,0,8,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322776 : Forces 13 101 13 [1,9,0,7,4,0,8,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step390109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390110⟩, True.intro⟩, True.intro⟩, step390111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390113 : Forces 13 101 14 [1,9,0,7,4,0,8,0,6,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step390114 : Forces 13 101 14 [1,9,13,7,4,0,8,0,6,12,3,2] [] Required := by
  refine collision 0 3 8 12 23 ?_
  decide +kernel

theorem step390115 : Forces 13 101 14 [1,9,0,7,4,13,8,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step390116 : Forces 13 101 14 [1,9,0,7,4,0,8,13,6,12,3,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step322777 : Forces 13 101 13 [1,9,0,7,4,0,8,0,6,12,3,2] [] Required := by
  refine splitGap ?_ step390113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390114⟩, True.intro⟩, True.intro⟩, step390115⟩, True.intro⟩, step390116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229054 : Forces 13 101 12 [1,9,0,7,4,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322774⟩, True.intro⟩, True.intro⟩, step322775⟩, True.intro⟩, step322776⟩, True.intro⟩, step322777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150097 : Forces 13 101 11 [1,9,0,7,4,0,8,0,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step229054
  decide +kernel

theorem step87951 : Forces 13 101 10 [1,9,0,7,4,0,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150097
  decide +kernel

theorem step87952 : Forces 13 101 10 [1,0,9,7,4,0,8,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step87953 : Forces 13 101 10 [1,0,0,7,4,9,8,0,6,0,3,2] [] Required := by
  refine priced 10005 [(365,p 0x19314932620e250612828941079a3082),(677,p 0x64c52499283884185922082),(260,p 0x3262924c841c48a1082),(886,p 0xa1082)] ?_
  decide +kernel

theorem step87954 : Forces 13 101 10 [1,0,0,7,4,0,8,9,6,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step87955 : Forces 13 101 10 [1,0,0,7,4,0,8,0,6,9,3,2] [] Required := by
  refine priced 10000 [(364,p 0x64b41c88e62873105962882),(181,p 0x54941c78e62873105922082),(910,p 0x54941c78e628731058e1882),(181,p 0x54941c78e628631058e1882)] ?_
  decide +kernel

theorem step42488 : Forces 13 101 9 [1,0,0,7,4,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87951⟩, step87952⟩, True.intro⟩, True.intro⟩, step87953⟩, True.intro⟩, step87954⟩, True.intro⟩, step87955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42489 : Forces 13 101 9 [1,0,0,7,4,0,0,8,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step42490 : Forces 13 101 9 [1,0,0,7,4,0,0,0,6,8,3,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step19174 : Forces 13 101 8 [1,0,0,7,4,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42485⟩, step42486⟩, True.intro⟩, True.intro⟩, step42487⟩, step42488⟩, step42489⟩, True.intro⟩, step42490⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
