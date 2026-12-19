import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43132 : Forces 13 101 9 [1,0,7,0,6,0,0,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step152565 : Forces 13 101 11 [1,8,7,0,6,0,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step152566 : Forces 13 101 11 [1,8,7,10,6,0,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step152567 : Forces 13 101 11 [1,8,7,0,6,10,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step233226 : Forces 13 101 12 [1,8,7,0,6,0,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step328149 : Forces 13 101 13 [1,8,7,11,6,0,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step328150 : Forces 13 101 13 [1,8,7,11,6,12,10,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step328151 : Forces 13 101 13 [1,8,7,11,6,0,10,4,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step328152 : Forces 13 101 13 [1,8,7,11,6,0,10,4,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233227 : Forces 13 101 12 [1,8,7,11,6,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328150⟩, True.intro⟩, True.intro⟩, step328151⟩, step328152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328153 : Forces 13 101 13 [1,8,7,0,6,11,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step328154 : Forces 13 101 13 [1,8,7,12,6,11,10,4,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step328155 : Forces 13 101 13 [1,8,7,0,6,11,10,4,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step328156 : Forces 13 101 13 [1,8,7,0,6,11,10,4,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233228 : Forces 13 101 12 [1,8,7,0,6,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328155⟩, step328156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233229 : Forces 13 101 12 [1,8,7,0,6,0,10,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step233230 : Forces 13 101 12 [1,8,7,0,6,0,10,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152568 : Forces 13 101 11 [1,8,7,0,6,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233227⟩, True.intro⟩, step233228⟩, True.intro⟩, True.intro⟩, step233229⟩, step233230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233231 : Forces 13 101 12 [1,8,7,0,6,0,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step328157 : Forces 13 101 13 [1,8,7,11,6,0,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step328158 : Forces 13 101 13 [1,8,7,11,6,12,0,4,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step328159 : Forces 13 101 13 [1,8,7,11,6,0,12,4,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step328160 : Forces 13 101 13 [1,8,7,11,6,0,0,4,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233232 : Forces 13 101 12 [1,8,7,11,6,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328158⟩, step328159⟩, True.intro⟩, True.intro⟩, step328160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328161 : Forces 13 101 13 [1,8,7,0,6,11,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step328162 : Forces 13 101 13 [1,8,7,12,6,11,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step328163 : Forces 13 101 13 [1,8,7,0,6,11,12,4,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step328164 : Forces 13 101 13 [1,8,7,0,6,11,0,4,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233233 : Forces 13 101 12 [1,8,7,0,6,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328162⟩, True.intro⟩, True.intro⟩, step328163⟩, True.intro⟩, True.intro⟩, step328164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233234 : Forces 13 101 12 [1,8,7,0,6,0,11,4,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step233235 : Forces 13 101 12 [1,8,7,0,6,0,0,4,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152569 : Forces 13 101 11 [1,8,7,0,6,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233232⟩, True.intro⟩, step233233⟩, step233234⟩, True.intro⟩, True.intro⟩, step233235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152570 : Forces 13 101 11 [1,8,7,0,6,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step89680 : Forces 13 101 10 [1,8,7,0,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152566⟩, True.intro⟩, step152567⟩, step152568⟩, True.intro⟩, step152569⟩, step152570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43133 : Forces 13 101 9 [1,8,7,0,6,0,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89680
  decide +kernel

theorem step43134 : Forces 13 101 9 [1,0,7,8,6,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(1000,p 0x32c989413448314398818c3162882),(333,p 0xca64a504cf18c5122082)] ?_
  decide +kernel

theorem step89681 : Forces 13 101 10 [1,0,7,0,6,8,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step233236 : Forces 13 101 12 [1,9,7,0,6,8,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step233237 : Forces 13 101 12 [1,9,7,11,6,8,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step328165 : Forces 13 101 13 [1,9,7,0,6,8,11,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step328166 : Forces 13 101 13 [1,9,7,12,6,8,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step328167 : Forces 13 101 13 [1,9,7,0,6,8,11,4,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step328168 : Forces 13 101 13 [1,9,7,0,6,8,11,4,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233238 : Forces 13 101 12 [1,9,7,0,6,8,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328167⟩, step328168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328169 : Forces 13 101 13 [1,9,7,0,6,8,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step328170 : Forces 13 101 13 [1,9,7,12,6,8,0,4,11,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step328171 : Forces 13 101 13 [1,9,7,0,6,8,12,4,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step328172 : Forces 13 101 13 [1,9,7,0,6,8,0,4,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233239 : Forces 13 101 12 [1,9,7,0,6,8,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328170⟩, True.intro⟩, True.intro⟩, step328171⟩, True.intro⟩, True.intro⟩, step328172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233240 : Forces 13 101 12 [1,9,7,0,6,8,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152571 : Forces 13 101 11 [1,9,7,0,6,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233237⟩, True.intro⟩, True.intro⟩, step233238⟩, True.intro⟩, step233239⟩, step233240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89682 : Forces 13 101 10 [1,9,7,0,6,8,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152571
  decide +kernel

theorem step89683 : Forces 13 101 10 [1,0,7,9,6,8,0,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step152572 : Forces 13 101 11 [1,0,7,0,6,8,9,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step152573 : Forces 13 101 11 [1,10,7,0,6,8,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step152574 : Forces 13 101 11 [1,0,7,10,6,8,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step152575 : Forces 13 101 11 [1,0,7,0,6,8,9,4,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step152576 : Forces 13 101 11 [1,0,7,0,6,8,9,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step89684 : Forces 13 101 10 [1,0,7,0,6,8,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152573⟩, True.intro⟩, step152574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152575⟩, step152576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152577 : Forces 13 101 11 [1,0,7,0,6,8,0,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step328173 : Forces 13 101 13 [1,10,7,0,6,8,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step328174 : Forces 13 101 13 [1,10,7,12,6,8,0,4,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step442906 : Forces 13 101 16 [1,10,7,0,6,8,12,4,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442907 : Forces 13 101 16 [1,10,7,15,6,8,12,4,9,0,3,2] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step442908 : Forces 13 101 16 [1,10,7,0,6,8,12,4,9,15,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step428090 : Forces 13 101 15 [1,10,7,0,6,8,12,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step442906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393928 : Forces 13 101 14 [1,10,7,0,6,8,12,4,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step428090
  decide +kernel

theorem step328175 : Forces 13 101 13 [1,10,7,0,6,8,12,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393928
  decide +kernel

theorem step328176 : Forces 13 101 13 [1,10,7,0,6,8,0,4,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233241 : Forces 13 101 12 [1,10,7,0,6,8,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328174⟩, True.intro⟩, True.intro⟩, step328175⟩, True.intro⟩, True.intro⟩, step328176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152578 : Forces 13 101 11 [1,10,7,0,6,8,0,4,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step233241
  decide +kernel

theorem step152579 : Forces 13 101 11 [1,0,7,10,6,8,0,4,9,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c52462904c939841ca1ce4162882),(834,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step152580 : Forces 13 101 11 [1,0,7,0,6,8,10,4,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step152581 : Forces 13 101 11 [1,0,7,0,6,8,0,4,9,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step89685 : Forces 13 101 10 [1,0,7,0,6,8,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152578⟩, True.intro⟩, step152579⟩, True.intro⟩, True.intro⟩, step152580⟩, True.intro⟩, True.intro⟩, step152581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89686 : Forces 13 101 10 [1,0,7,0,6,8,0,4,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step43135 : Forces 13 101 9 [1,0,7,0,6,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89682⟩, True.intro⟩, step89683⟩, True.intro⟩, True.intro⟩, step89684⟩, True.intro⟩, step89685⟩, step89686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89687 : Forces 13 101 10 [1,0,7,0,6,0,8,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step233242 : Forces 13 101 12 [1,9,7,0,6,0,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step233243 : Forces 13 101 12 [1,9,7,11,6,0,8,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step233244 : Forces 13 101 12 [1,9,7,0,6,11,8,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step393929 : Forces 13 101 14 [1,9,7,0,6,0,8,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step428091 : Forces 13 101 15 [1,9,7,13,6,0,8,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step428092 : Forces 13 101 15 [1,9,7,13,6,14,8,4,11,0,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step428093 : Forces 13 101 15 [1,9,7,13,6,0,8,4,11,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step393930 : Forces 13 101 14 [1,9,7,13,6,0,8,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step428091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428094 : Forces 13 101 15 [1,9,7,0,6,13,8,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428095 : Forces 13 101 15 [1,9,7,14,6,13,8,4,11,0,3,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step428096 : Forces 13 101 15 [1,9,7,0,6,13,8,4,11,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step393931 : Forces 13 101 14 [1,9,7,0,6,13,8,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step428094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393932 : Forces 13 101 14 [1,9,7,0,6,0,8,4,11,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step328177 : Forces 13 101 13 [1,9,7,0,6,0,8,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393930⟩, True.intro⟩, step393931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233245 : Forces 13 101 12 [1,9,7,0,6,0,8,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step328177
  decide +kernel

theorem step233246 : Forces 13 101 12 [1,9,7,0,6,0,8,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152582 : Forces 13 101 11 [1,9,7,0,6,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233243⟩, True.intro⟩, step233244⟩, True.intro⟩, True.intro⟩, step233245⟩, step233246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89688 : Forces 13 101 10 [1,9,7,0,6,0,8,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152582
  decide +kernel

theorem step152583 : Forces 13 101 11 [1,0,7,9,6,0,8,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step393933 : Forces 13 101 14 [1,10,7,9,6,0,8,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step393934 : Forces 13 101 14 [1,10,7,9,6,13,8,4,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step393935 : Forces 13 101 14 [1,10,7,9,6,0,8,4,13,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step393936 : Forces 13 101 14 [1,10,7,9,6,0,8,4,0,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step328178 : Forces 13 101 13 [1,10,7,9,6,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393934⟩, True.intro⟩, True.intro⟩, step393935⟩, step393936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233247 : Forces 13 101 12 [1,10,7,9,6,0,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step328178
  decide +kernel

theorem step152584 : Forces 13 101 11 [1,10,7,9,6,0,8,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step233247
  decide +kernel

theorem step152585 : Forces 13 101 11 [1,0,7,9,6,10,8,4,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step152586 : Forces 13 101 11 [1,0,7,9,6,0,8,4,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step152587 : Forces 13 101 11 [1,0,7,9,6,0,8,4,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step89689 : Forces 13 101 10 [1,0,7,9,6,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152585⟩, True.intro⟩, True.intro⟩, step152586⟩, step152587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89690 : Forces 13 101 10 [1,0,7,0,6,9,8,4,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0624e25261292911c83162882),(833,p 0x653252812938b10830e1882),(417,p 0x32992940b10830e1882),(416,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step89691 : Forces 13 101 10 [1,0,7,0,6,0,8,4,9,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step89692 : Forces 13 101 10 [1,0,7,0,6,0,8,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step43136 : Forces 13 101 9 [1,0,7,0,6,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89688⟩, True.intro⟩, step89689⟩, True.intro⟩, step89690⟩, True.intro⟩, True.intro⟩, step89691⟩, step89692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89693 : Forces 13 101 10 [1,0,7,0,6,0,0,4,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step233248 : Forces 13 101 12 [1,9,7,0,6,0,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step233249 : Forces 13 101 12 [1,9,7,11,6,0,0,4,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step233250 : Forces 13 101 12 [1,9,7,0,6,11,0,4,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step393937 : Forces 13 101 14 [1,9,7,0,6,0,11,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step428097 : Forces 13 101 15 [1,9,7,13,6,0,11,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step428098 : Forces 13 101 15 [1,9,7,13,6,14,11,4,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step428099 : Forces 13 101 15 [1,9,7,13,6,0,11,4,8,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step393938 : Forces 13 101 14 [1,9,7,13,6,0,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step428097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428100 : Forces 13 101 15 [1,9,7,0,6,13,11,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428101 : Forces 13 101 15 [1,9,7,14,6,13,11,4,8,0,3,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step428102 : Forces 13 101 15 [1,9,7,0,6,13,11,4,8,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step393939 : Forces 13 101 14 [1,9,7,0,6,13,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step428100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393940 : Forces 13 101 14 [1,9,7,0,6,0,11,4,8,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step328179 : Forces 13 101 13 [1,9,7,0,6,0,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393938⟩, True.intro⟩, step393939⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233251 : Forces 13 101 12 [1,9,7,0,6,0,11,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step328179
  decide +kernel

theorem step233252 : Forces 13 101 12 [1,9,7,0,6,0,0,4,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152588 : Forces 13 101 11 [1,9,7,0,6,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step233248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233249⟩, True.intro⟩, step233250⟩, step233251⟩, True.intro⟩, True.intro⟩, step233252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89694 : Forces 13 101 10 [1,9,7,0,6,0,0,4,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152588
  decide +kernel

theorem step89695 : Forces 13 101 10 [1,0,7,9,6,0,0,4,8,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x19314918a4134c9314398818c3162882),(278,p 0x19314918a4134c8314398818c3162882),(277,p 0xc98a48c5209a6418a1cc4162882),(278,p 0xc98a48c5209a2398a18c4162882),(556,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step89696 : Forces 13 101 10 [1,0,7,0,6,9,0,4,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step89697 : Forces 13 101 10 [1,0,7,0,6,0,9,4,8,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step89698 : Forces 13 101 10 [1,0,7,0,6,0,0,4,8,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43137 : Forces 13 101 9 [1,0,7,0,6,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step89693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89694⟩, True.intro⟩, step89695⟩, True.intro⟩, step89696⟩, step89697⟩, True.intro⟩, True.intro⟩, step89698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89699 : Forces 13 101 10 [1,0,7,0,6,0,0,4,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step89700 : Forces 13 101 10 [1,9,7,0,6,0,0,4,0,8,3,2] [] Required := by
  refine priced 10000 [(1667,p 0x2a4a5044d18c5162106),(1666,p 0x99294113463142908),(1667,p 0x1294913463142108)] ?_
  decide +kernel

theorem step89701 : Forces 13 101 10 [1,0,7,9,6,0,0,4,0,8,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xc989413448314318818c3162882),(556,p 0x1118c60a1082),(555,p 0x22318c)] ?_
  decide +kernel

theorem step152589 : Forces 13 101 11 [1,0,7,0,6,9,0,4,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step152590 : Forces 13 101 11 [1,10,7,0,6,9,0,4,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step152591 : Forces 13 101 11 [1,0,7,10,6,9,0,4,0,8,3,2] [] Required := by
  refine priced 20 [(2,p 0x3262504c839841ca1ce4162882),(1,p 0x992941120e60e1882)] ?_
  decide +kernel

theorem step328180 : Forces 13 101 13 [1,0,7,0,6,9,10,4,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step328181 : Forces 13 101 13 [1,12,7,0,6,9,10,4,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step328182 : Forces 13 101 13 [1,0,7,12,6,9,10,4,0,8,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step328183 : Forces 13 101 13 [1,0,7,0,6,9,10,4,12,8,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step233253 : Forces 13 101 12 [1,0,7,0,6,9,10,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step328180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step328181⟩, True.intro⟩, step328182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152592 : Forces 13 101 11 [1,0,7,0,6,9,10,4,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step233253
  decide +kernel

theorem step152593 : Forces 13 101 11 [1,0,7,0,6,9,0,4,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step89702 : Forces 13 101 10 [1,0,7,0,6,9,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step152589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152590⟩, True.intro⟩, step152591⟩, True.intro⟩, True.intro⟩, step152592⟩, True.intro⟩, step152593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89703 : Forces 13 101 10 [1,0,7,0,6,0,9,4,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step89704 : Forces 13 101 10 [1,0,7,0,6,0,0,4,9,8,3,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step43138 : Forces 13 101 9 [1,0,7,0,6,0,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step89699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89700⟩, True.intro⟩, step89701⟩, True.intro⟩, step89702⟩, step89703⟩, True.intro⟩, step89704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19320 : Forces 13 101 8 [1,0,7,0,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43133⟩, True.intro⟩, step43134⟩, True.intro⟩, step43135⟩, step43136⟩, True.intro⟩, step43137⟩, step43138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43139 : Forces 13 101 9 [1,0,0,7,6,0,0,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282699062873105962882),(1,p 0x65925282688e62863104922082),(1,p 0x3299294113c631438e1882)] ?_
  decide +kernel

theorem step152594 : Forces 13 101 11 [1,8,0,7,6,0,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step152595 : Forces 13 101 11 [1,8,10,7,6,0,0,4,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x65931282689062873103186)] ?_
  decide +kernel

theorem step233254 : Forces 13 101 12 [1,8,0,7,6,10,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step233255 : Forces 13 101 12 [1,8,11,7,6,10,0,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step328184 : Forces 13 101 13 [1,8,0,7,6,10,11,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step328185 : Forces 13 101 13 [1,8,12,7,6,10,11,4,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step328186 : Forces 13 101 13 [1,8,0,7,6,10,11,4,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step328187 : Forces 13 101 13 [1,8,0,7,6,10,11,4,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step233256 : Forces 13 101 12 [1,8,0,7,6,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328186⟩, step328187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328188 : Forces 13 101 13 [1,8,0,7,6,10,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step328189 : Forces 13 101 13 [1,8,12,7,6,10,0,4,11,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step328190 : Forces 13 101 13 [1,8,0,7,6,10,12,4,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step328191 : Forces 13 101 13 [1,8,0,7,6,10,0,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233257 : Forces 13 101 12 [1,8,0,7,6,10,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328190⟩, True.intro⟩, True.intro⟩, step328191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233258 : Forces 13 101 12 [1,8,0,7,6,10,0,4,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step152596 : Forces 13 101 11 [1,8,0,7,6,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233256⟩, True.intro⟩, step233257⟩, step233258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233259 : Forces 13 101 12 [1,8,0,7,6,0,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step328192 : Forces 13 101 13 [1,8,11,7,6,0,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step328193 : Forces 13 101 13 [1,8,11,7,6,12,10,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step328194 : Forces 13 101 13 [1,8,11,7,6,0,10,4,12,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step328195 : Forces 13 101 13 [1,8,11,7,6,0,10,4,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step233260 : Forces 13 101 12 [1,8,11,7,6,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328193⟩, True.intro⟩, True.intro⟩, step328194⟩, step328195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328196 : Forces 13 101 13 [1,8,0,7,6,11,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step328197 : Forces 13 101 13 [1,8,12,7,6,11,10,4,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step328198 : Forces 13 101 13 [1,8,0,7,6,11,10,4,12,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520528e34518828c2),(625,p 0x64c524629034518828c2),(313,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step328199 : Forces 13 101 13 [1,8,0,7,6,11,10,4,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233261 : Forces 13 101 12 [1,8,0,7,6,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328198⟩, step328199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328200 : Forces 13 101 13 [1,8,0,7,6,0,10,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step328201 : Forces 13 101 13 [1,8,12,7,6,0,10,4,11,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step328202 : Forces 13 101 13 [1,8,0,7,6,12,10,4,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step328203 : Forces 13 101 13 [1,8,0,7,6,0,10,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233262 : Forces 13 101 12 [1,8,0,7,6,0,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328201⟩, True.intro⟩, True.intro⟩, step328202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233263 : Forces 13 101 12 [1,8,0,7,6,0,10,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152597 : Forces 13 101 11 [1,8,0,7,6,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233260⟩, True.intro⟩, True.intro⟩, step233261⟩, True.intro⟩, True.intro⟩, step233262⟩, step233263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233264 : Forces 13 101 12 [1,8,0,7,6,0,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step233265 : Forces 13 101 12 [1,8,11,7,6,0,0,4,10,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0x32629231482699062883103186),(741,p 0x32629231482689062863103186)] ?_
  decide +kernel

theorem step328204 : Forces 13 101 13 [1,8,0,7,6,11,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step328205 : Forces 13 101 13 [1,8,12,7,6,11,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step328206 : Forces 13 101 13 [1,8,0,7,6,11,12,4,10,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520528e34518828c2),(625,p 0x64c524629034518828c2),(313,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step328207 : Forces 13 101 13 [1,8,0,7,6,11,0,4,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233266 : Forces 13 101 12 [1,8,0,7,6,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328206⟩, True.intro⟩, True.intro⟩, step328207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328208 : Forces 13 101 13 [1,8,0,7,6,0,11,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step328209 : Forces 13 101 13 [1,8,12,7,6,0,11,4,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step328210 : Forces 13 101 13 [1,8,0,7,6,12,11,4,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step328211 : Forces 13 101 13 [1,8,0,7,6,0,11,4,10,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step233267 : Forces 13 101 12 [1,8,0,7,6,0,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328209⟩, True.intro⟩, True.intro⟩, step328210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233268 : Forces 13 101 12 [1,8,0,7,6,0,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152598 : Forces 13 101 11 [1,8,0,7,6,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233265⟩, True.intro⟩, True.intro⟩, step233266⟩, step233267⟩, True.intro⟩, True.intro⟩, step233268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152599 : Forces 13 101 11 [1,8,0,7,6,0,0,4,0,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step89705 : Forces 13 101 10 [1,8,0,7,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152595⟩, True.intro⟩, True.intro⟩, step152596⟩, step152597⟩, True.intro⟩, step152598⟩, step152599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43140 : Forces 13 101 9 [1,8,0,7,6,0,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89705
  decide +kernel

theorem step43141 : Forces 13 101 9 [1,0,8,7,6,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(1000,p 0x32c989413448314398818c3162882),(333,p 0xca64a504cf18c5122082)] ?_
  decide +kernel

theorem step43142 : Forces 13 101 9 [1,0,0,7,6,8,0,4,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882),(1,p 0x294a0a1082)] ?_
  decide +kernel

theorem step89706 : Forces 13 101 10 [1,0,0,7,6,0,8,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step233269 : Forces 13 101 12 [1,9,0,7,6,0,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step428103 : Forces 13 101 15 [1,9,11,7,6,0,8,4,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step428104 : Forces 13 101 15 [1,9,11,7,6,14,8,4,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step428105 : Forces 13 101 15 [1,9,11,7,6,0,8,4,14,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step442909 : Forces 13 101 16 [1,9,11,7,6,0,8,4,0,14,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step442910 : Forces 13 101 16 [1,9,11,7,6,15,8,4,0,14,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step442911 : Forces 13 101 16 [1,9,11,7,6,0,8,4,15,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step428106 : Forces 13 101 15 [1,9,11,7,6,0,8,4,0,14,3,2] [] Required := by
  refine splitGap ?_ step442909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442910⟩, True.intro⟩, True.intro⟩, step442911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393941 : Forces 13 101 14 [1,9,11,7,6,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step428103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428104⟩, True.intro⟩, True.intro⟩, step428105⟩, step428106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328212 : Forces 13 101 13 [1,9,11,7,6,0,8,4,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step393941
  decide +kernel

theorem step233270 : Forces 13 101 12 [1,9,11,7,6,0,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step328212
  decide +kernel

theorem step233271 : Forces 13 101 12 [1,9,0,7,6,11,8,4,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0x32c98940a49c4a4c34518828c2),(1,p 0x1964a4a04a4e34518828c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step233272 : Forces 13 101 12 [1,9,0,7,6,0,8,4,11,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c931441882c518828c2)] ?_
  decide +kernel

theorem step233273 : Forces 13 101 12 [1,9,0,7,6,0,8,4,0,11,3,2] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0624e448314418834518828c2),(1667,p 0x631818c6)] ?_
  decide +kernel

theorem step152600 : Forces 13 101 11 [1,9,0,7,6,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233270⟩, True.intro⟩, True.intro⟩, step233271⟩, True.intro⟩, True.intro⟩, step233272⟩, step233273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89707 : Forces 13 101 10 [1,9,0,7,6,0,8,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152600
  decide +kernel

theorem step89708 : Forces 13 101 10 [1,0,9,7,6,0,8,4,0,0,3,2] [] Required := by
  refine priced 9999 [(1000,p 0x1964c4a04a4e448314398818c3162882),(333,p 0x653252812938f18c5122082)] ?_
  decide +kernel

theorem step89709 : Forces 13 101 10 [1,0,0,7,6,9,8,4,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step89710 : Forces 13 101 10 [1,0,0,7,6,0,8,4,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step89711 : Forces 13 101 10 [1,0,0,7,6,0,8,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step43143 : Forces 13 101 9 [1,0,0,7,6,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89707⟩, step89708⟩, True.intro⟩, True.intro⟩, step89709⟩, True.intro⟩, True.intro⟩, step89710⟩, step89711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43144 : Forces 13 101 9 [1,0,0,7,6,0,0,4,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step43145 : Forces 13 101 9 [1,0,0,7,6,0,0,4,0,8,3,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step19321 : Forces 13 101 8 [1,0,0,7,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43140⟩, step43141⟩, True.intro⟩, True.intro⟩, step43142⟩, step43143⟩, True.intro⟩, step43144⟩, step43145⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
