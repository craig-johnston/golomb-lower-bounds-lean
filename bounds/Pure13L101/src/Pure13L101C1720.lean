import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43377 : Forces 13 101 9 [1,0,7,0,6,0,0,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step153341 : Forces 13 101 11 [1,8,7,0,6,0,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step153342 : Forces 13 101 11 [1,8,7,10,6,0,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step153343 : Forces 13 101 11 [1,8,7,0,6,10,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step234694 : Forces 13 101 12 [1,8,7,0,6,0,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step234695 : Forces 13 101 12 [1,8,7,11,6,0,10,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step330123 : Forces 13 101 13 [1,8,7,0,6,11,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330124 : Forces 13 101 13 [1,8,7,12,6,11,10,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step330125 : Forces 13 101 13 [1,8,7,0,6,11,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step330126 : Forces 13 101 13 [1,8,7,0,6,11,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234696 : Forces 13 101 12 [1,8,7,0,6,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330125⟩, True.intro⟩, step330126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234697 : Forces 13 101 12 [1,8,7,0,6,0,10,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step234698 : Forces 13 101 12 [1,8,7,0,6,0,10,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153344 : Forces 13 101 11 [1,8,7,0,6,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234695⟩, True.intro⟩, step234696⟩, True.intro⟩, step234697⟩, True.intro⟩, step234698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234699 : Forces 13 101 12 [1,8,7,0,6,0,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step330127 : Forces 13 101 13 [1,8,7,11,6,0,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step330128 : Forces 13 101 13 [1,8,7,11,6,12,0,10,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step330129 : Forces 13 101 13 [1,8,7,11,6,0,12,10,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step330130 : Forces 13 101 13 [1,8,7,11,6,0,0,10,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234700 : Forces 13 101 12 [1,8,7,11,6,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330128⟩, step330129⟩, True.intro⟩, True.intro⟩, step330130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330131 : Forces 13 101 13 [1,8,7,0,6,11,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step330132 : Forces 13 101 13 [1,8,7,12,6,11,0,10,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step395099 : Forces 13 101 14 [1,8,7,0,6,11,12,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395100 : Forces 13 101 14 [1,8,7,13,6,11,12,10,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step395101 : Forces 13 101 14 [1,8,7,0,6,11,12,10,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step330133 : Forces 13 101 13 [1,8,7,0,6,11,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330134 : Forces 13 101 13 [1,8,7,0,6,11,0,10,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234701 : Forces 13 101 12 [1,8,7,0,6,11,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330132⟩, True.intro⟩, True.intro⟩, step330133⟩, True.intro⟩, True.intro⟩, step330134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330135 : Forces 13 101 13 [1,8,7,0,6,0,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step330136 : Forces 13 101 13 [1,8,7,12,6,0,11,10,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step395102 : Forces 13 101 14 [1,8,7,0,6,12,11,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395103 : Forces 13 101 14 [1,8,7,13,6,12,11,10,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step395104 : Forces 13 101 14 [1,8,7,0,6,12,11,10,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step330137 : Forces 13 101 13 [1,8,7,0,6,12,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330138 : Forces 13 101 13 [1,8,7,0,6,0,11,10,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234702 : Forces 13 101 12 [1,8,7,0,6,0,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330136⟩, True.intro⟩, step330137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234703 : Forces 13 101 12 [1,8,7,0,6,0,0,10,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153345 : Forces 13 101 11 [1,8,7,0,6,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234700⟩, True.intro⟩, step234701⟩, step234702⟩, True.intro⟩, True.intro⟩, step234703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153346 : Forces 13 101 11 [1,8,7,0,6,0,0,0,4,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step90216 : Forces 13 101 10 [1,8,7,0,6,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153342⟩, True.intro⟩, step153343⟩, step153344⟩, step153345⟩, True.intro⟩, step153346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43378 : Forces 13 101 9 [1,8,7,0,6,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90216
  decide +kernel

theorem step43379 : Forces 13 101 9 [1,0,7,8,6,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x3262926534c8314398818c3162882),(416,p 0x3262925d34c7314398818c3162882),(417,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step90217 : Forces 13 101 10 [1,0,7,0,6,8,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step234704 : Forces 13 101 12 [1,9,7,0,6,8,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step234705 : Forces 13 101 12 [1,9,7,11,6,8,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step330139 : Forces 13 101 13 [1,9,7,0,6,8,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330140 : Forces 13 101 13 [1,9,7,12,6,8,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step330141 : Forces 13 101 13 [1,9,7,0,6,8,11,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step330142 : Forces 13 101 13 [1,9,7,0,6,8,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234706 : Forces 13 101 12 [1,9,7,0,6,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330141⟩, True.intro⟩, step330142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330143 : Forces 13 101 13 [1,9,7,0,6,8,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step330144 : Forces 13 101 13 [1,9,7,12,6,8,0,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730739439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step395105 : Forces 13 101 14 [1,9,7,0,6,8,12,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395106 : Forces 13 101 14 [1,9,7,13,6,8,12,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step395107 : Forces 13 101 14 [1,9,7,0,6,8,12,11,4,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step330145 : Forces 13 101 13 [1,9,7,0,6,8,12,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step395105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330146 : Forces 13 101 13 [1,9,7,0,6,8,0,11,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234707 : Forces 13 101 12 [1,9,7,0,6,8,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330144⟩, True.intro⟩, True.intro⟩, step330145⟩, True.intro⟩, True.intro⟩, step330146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234708 : Forces 13 101 12 [1,9,7,0,6,8,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153347 : Forces 13 101 11 [1,9,7,0,6,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234705⟩, True.intro⟩, True.intro⟩, step234706⟩, step234707⟩, True.intro⟩, step234708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90218 : Forces 13 101 10 [1,9,7,0,6,8,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153347
  decide +kernel

theorem step90219 : Forces 13 101 10 [1,0,7,9,6,8,0,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step153348 : Forces 13 101 11 [1,0,7,0,6,8,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step153349 : Forces 13 101 11 [1,10,7,0,6,8,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step153350 : Forces 13 101 11 [1,0,7,10,6,8,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step153351 : Forces 13 101 11 [1,0,7,0,6,8,9,10,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step153352 : Forces 13 101 11 [1,0,7,0,6,8,9,0,4,10,3,2] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step90220 : Forces 13 101 10 [1,0,7,0,6,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153349⟩, True.intro⟩, step153350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153351⟩, True.intro⟩, step153352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153353 : Forces 13 101 11 [1,0,7,0,6,8,0,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step330147 : Forces 13 101 13 [1,10,7,0,6,8,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step330148 : Forces 13 101 13 [1,10,7,12,6,8,0,9,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step443092 : Forces 13 101 16 [1,10,7,0,6,8,12,9,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443093 : Forces 13 101 16 [1,10,7,15,6,8,12,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step443094 : Forces 13 101 16 [1,10,7,0,6,8,12,9,4,15,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step428681 : Forces 13 101 15 [1,10,7,0,6,8,12,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step443092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395108 : Forces 13 101 14 [1,10,7,0,6,8,12,9,4,0,3,2] [] Required := by
  refine advance 4 6 ?_ step428681
  decide +kernel

theorem step330149 : Forces 13 101 13 [1,10,7,0,6,8,12,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395108
  decide +kernel

theorem step330150 : Forces 13 101 13 [1,10,7,0,6,8,0,9,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234709 : Forces 13 101 12 [1,10,7,0,6,8,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330148⟩, True.intro⟩, True.intro⟩, step330149⟩, True.intro⟩, True.intro⟩, step330150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153354 : Forces 13 101 11 [1,10,7,0,6,8,0,9,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234709
  decide +kernel

theorem step153355 : Forces 13 101 11 [1,0,7,10,6,8,0,9,4,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step153356 : Forces 13 101 11 [1,0,7,0,6,8,10,9,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f1883162882),(527,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step153357 : Forces 13 101 11 [1,0,7,0,6,8,0,9,4,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step90221 : Forces 13 101 10 [1,0,7,0,6,8,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153354⟩, True.intro⟩, step153355⟩, True.intro⟩, True.intro⟩, step153356⟩, True.intro⟩, True.intro⟩, step153357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90222 : Forces 13 101 10 [1,0,7,0,6,8,0,0,4,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step43380 : Forces 13 101 9 [1,0,7,0,6,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90218⟩, True.intro⟩, step90219⟩, True.intro⟩, True.intro⟩, step90220⟩, step90221⟩, True.intro⟩, step90222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90223 : Forces 13 101 10 [1,0,7,0,6,0,8,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step234710 : Forces 13 101 12 [1,9,7,0,6,0,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step234711 : Forces 13 101 12 [1,9,7,11,6,0,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step234712 : Forces 13 101 12 [1,9,7,0,6,11,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step330151 : Forces 13 101 13 [1,9,7,0,6,0,8,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step330152 : Forces 13 101 13 [1,9,7,12,6,0,8,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step395109 : Forces 13 101 14 [1,9,7,0,6,12,8,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395110 : Forces 13 101 14 [1,9,7,13,6,12,8,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step395111 : Forces 13 101 14 [1,9,7,0,6,12,8,11,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step330153 : Forces 13 101 13 [1,9,7,0,6,12,8,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step395109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330154 : Forces 13 101 13 [1,9,7,0,6,0,8,11,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234713 : Forces 13 101 12 [1,9,7,0,6,0,8,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330152⟩, True.intro⟩, step330153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234714 : Forces 13 101 12 [1,9,7,0,6,0,8,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153358 : Forces 13 101 11 [1,9,7,0,6,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234711⟩, True.intro⟩, step234712⟩, True.intro⟩, step234713⟩, True.intro⟩, step234714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90224 : Forces 13 101 10 [1,9,7,0,6,0,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153358
  decide +kernel

theorem step90225 : Forces 13 101 10 [1,0,7,9,6,0,8,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step153359 : Forces 13 101 11 [1,0,7,0,6,9,8,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step153360 : Forces 13 101 11 [1,10,7,0,6,9,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step153361 : Forces 13 101 11 [1,0,7,10,6,9,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step153362 : Forces 13 101 11 [1,0,7,0,6,9,8,10,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f1883162882),(527,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step153363 : Forces 13 101 11 [1,0,7,0,6,9,8,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90226 : Forces 13 101 10 [1,0,7,0,6,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153360⟩, True.intro⟩, step153361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153362⟩, True.intro⟩, step153363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90227 : Forces 13 101 10 [1,0,7,0,6,0,8,9,4,0,3,2] [] Required := by
  refine priced 9999 [(286,p 0x19314918a40c51c99262911c83162882),(285,p 0x19314918a40c51c992628f1883162882),(286,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step90228 : Forces 13 101 10 [1,0,7,0,6,0,8,0,4,9,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step43381 : Forces 13 101 9 [1,0,7,0,6,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90224⟩, True.intro⟩, step90225⟩, True.intro⟩, step90226⟩, True.intro⟩, step90227⟩, True.intro⟩, step90228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90229 : Forces 13 101 10 [1,0,7,0,6,0,0,8,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step234715 : Forces 13 101 12 [1,9,7,0,6,0,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step234716 : Forces 13 101 12 [1,9,7,11,6,0,0,8,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step234717 : Forces 13 101 12 [1,9,7,0,6,11,0,8,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step395112 : Forces 13 101 14 [1,9,7,0,6,0,11,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step395113 : Forces 13 101 14 [1,9,7,13,6,0,11,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step395114 : Forces 13 101 14 [1,9,7,0,6,13,11,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step395115 : Forces 13 101 14 [1,9,7,0,6,0,11,8,4,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step330155 : Forces 13 101 13 [1,9,7,0,6,0,11,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step395112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395113⟩, True.intro⟩, step395114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234718 : Forces 13 101 12 [1,9,7,0,6,0,11,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step330155
  decide +kernel

theorem step234719 : Forces 13 101 12 [1,9,7,0,6,0,0,8,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153364 : Forces 13 101 11 [1,9,7,0,6,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234716⟩, True.intro⟩, step234717⟩, step234718⟩, True.intro⟩, True.intro⟩, step234719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90230 : Forces 13 101 10 [1,9,7,0,6,0,0,8,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153364
  decide +kernel

theorem step90231 : Forces 13 101 10 [1,0,7,9,6,0,0,8,4,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x19314918a4134c9314398818c3162882),(278,p 0x19314918a4134c8314398818c3162882),(277,p 0xc98a48c5209a6418a1cc4162882),(278,p 0xc98a48c5209a2398a18c4162882),(556,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step90232 : Forces 13 101 10 [1,0,7,0,6,9,0,8,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step90233 : Forces 13 101 10 [1,0,7,0,6,0,9,8,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step90234 : Forces 13 101 10 [1,0,7,0,6,0,0,8,4,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43382 : Forces 13 101 9 [1,0,7,0,6,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step90229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90230⟩, True.intro⟩, step90231⟩, True.intro⟩, step90232⟩, step90233⟩, True.intro⟩, True.intro⟩, step90234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43383 : Forces 13 101 9 [1,0,7,0,6,0,0,0,4,8,3,2] [] Required := by
  refine priced 10002 [(417,p 0xcb2890628f1883162882),(1041,p 0x9a278c628b14830e1882),(625,p 0x2689e318a14840e1882)] ?_
  decide +kernel

theorem step19377 : Forces 13 101 8 [1,0,7,0,6,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43378⟩, True.intro⟩, step43379⟩, True.intro⟩, step43380⟩, step43381⟩, step43382⟩, True.intro⟩, step43383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43384 : Forces 13 101 9 [1,0,0,7,6,0,0,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca699062873105962882),(1,p 0x64c5249a688e62863104922082),(1,p 0x62944d13c631438e1882)] ?_
  decide +kernel

theorem step153365 : Forces 13 101 11 [1,8,0,7,6,0,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step153366 : Forces 13 101 11 [1,8,10,7,6,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step234720 : Forces 13 101 12 [1,8,0,7,6,10,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234721 : Forces 13 101 12 [1,8,11,7,6,10,0,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step330156 : Forces 13 101 13 [1,8,0,7,6,10,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330157 : Forces 13 101 13 [1,8,12,7,6,10,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step330158 : Forces 13 101 13 [1,8,0,7,6,10,11,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step330159 : Forces 13 101 13 [1,8,0,7,6,10,11,0,4,12,3,2] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step234722 : Forces 13 101 12 [1,8,0,7,6,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330158⟩, True.intro⟩, step330159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330160 : Forces 13 101 13 [1,8,0,7,6,10,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step330161 : Forces 13 101 13 [1,8,12,7,6,10,0,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730739439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step330162 : Forces 13 101 13 [1,8,0,7,6,10,12,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step330163 : Forces 13 101 13 [1,8,0,7,6,10,0,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234723 : Forces 13 101 12 [1,8,0,7,6,10,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330162⟩, True.intro⟩, True.intro⟩, step330163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234724 : Forces 13 101 12 [1,8,0,7,6,10,0,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step153367 : Forces 13 101 11 [1,8,0,7,6,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234722⟩, step234723⟩, True.intro⟩, step234724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234725 : Forces 13 101 12 [1,8,0,7,6,0,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step234726 : Forces 13 101 12 [1,8,11,7,6,0,10,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629264941c98e62873103186)] ?_
  decide +kernel

theorem step330164 : Forces 13 101 13 [1,8,0,7,6,11,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330165 : Forces 13 101 13 [1,8,12,7,6,11,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step428682 : Forces 13 101 15 [1,8,0,7,6,11,10,12,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428683 : Forces 13 101 15 [1,8,14,7,6,11,10,12,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step428684 : Forces 13 101 15 [1,8,0,7,6,11,10,12,4,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step395116 : Forces 13 101 14 [1,8,0,7,6,11,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step428682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330166 : Forces 13 101 13 [1,8,0,7,6,11,10,12,4,0,3,2] [] Required := by
  refine advance 3 5 ?_ step395116
  decide +kernel

theorem step330167 : Forces 13 101 13 [1,8,0,7,6,11,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234727 : Forces 13 101 12 [1,8,0,7,6,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330166⟩, True.intro⟩, step330167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330168 : Forces 13 101 13 [1,8,0,7,6,0,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step330169 : Forces 13 101 13 [1,8,12,7,6,0,10,11,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step330170 : Forces 13 101 13 [1,8,0,7,6,12,10,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step330171 : Forces 13 101 13 [1,8,0,7,6,0,10,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234728 : Forces 13 101 12 [1,8,0,7,6,0,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330169⟩, True.intro⟩, True.intro⟩, step330170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234729 : Forces 13 101 12 [1,8,0,7,6,0,10,0,4,11,3,2] [] Required := by
  refine priced 10000 [(769,p 0x2a4a0e3c731431882c418820c2),(1539,p 0x4a103c631420c6),(1538,p 0x12840631818c6)] ?_
  decide +kernel

theorem step153368 : Forces 13 101 11 [1,8,0,7,6,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234726⟩, True.intro⟩, True.intro⟩, step234727⟩, True.intro⟩, step234728⟩, True.intro⟩, step234729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234730 : Forces 13 101 12 [1,8,0,7,6,0,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step234731 : Forces 13 101 12 [1,8,11,7,6,0,0,10,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482698e62873103186)] ?_
  decide +kernel

theorem step330172 : Forces 13 101 13 [1,8,0,7,6,11,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step330173 : Forces 13 101 13 [1,8,12,7,6,11,0,10,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730739439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step330174 : Forces 13 101 13 [1,8,0,7,6,11,12,10,4,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step330175 : Forces 13 101 13 [1,8,0,7,6,11,0,10,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234732 : Forces 13 101 12 [1,8,0,7,6,11,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330174⟩, True.intro⟩, True.intro⟩, step330175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330176 : Forces 13 101 13 [1,8,0,7,6,0,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step330177 : Forces 13 101 13 [1,8,12,7,6,0,11,10,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step330178 : Forces 13 101 13 [1,8,0,7,6,12,11,10,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step330179 : Forces 13 101 13 [1,8,0,7,6,0,11,10,4,12,3,2] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step234733 : Forces 13 101 12 [1,8,0,7,6,0,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330177⟩, True.intro⟩, True.intro⟩, step330178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234734 : Forces 13 101 12 [1,8,0,7,6,0,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153369 : Forces 13 101 11 [1,8,0,7,6,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234731⟩, True.intro⟩, True.intro⟩, step234732⟩, step234733⟩, True.intro⟩, True.intro⟩, step234734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153370 : Forces 13 101 11 [1,8,0,7,6,0,0,0,4,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step90235 : Forces 13 101 10 [1,8,0,7,6,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153366⟩, True.intro⟩, True.intro⟩, step153367⟩, step153368⟩, step153369⟩, True.intro⟩, step153370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43385 : Forces 13 101 9 [1,8,0,7,6,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90235
  decide +kernel

theorem step43386 : Forces 13 101 9 [1,0,8,7,6,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x3262926534c8314398818c3162882),(416,p 0x3262925d34c7314398818c3162882),(417,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step90236 : Forces 13 101 10 [1,0,0,7,6,8,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step234735 : Forces 13 101 12 [1,9,0,7,6,8,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234736 : Forces 13 101 12 [1,9,11,7,6,8,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step330180 : Forces 13 101 13 [1,9,0,7,6,8,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330181 : Forces 13 101 13 [1,9,12,7,6,8,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step330182 : Forces 13 101 13 [1,9,0,7,6,8,11,12,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520528e34518828c2),(625,p 0x64c524629034518828c2),(313,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step330183 : Forces 13 101 13 [1,9,0,7,6,8,11,0,4,12,3,2] [] Required := by
  refine collision 3 6 8 12 21 ?_
  decide +kernel

theorem step234737 : Forces 13 101 12 [1,9,0,7,6,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330182⟩, True.intro⟩, step330183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234738 : Forces 13 101 12 [1,9,0,7,6,8,0,11,4,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step234739 : Forces 13 101 12 [1,9,0,7,6,8,0,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step153371 : Forces 13 101 11 [1,9,0,7,6,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234737⟩, step234738⟩, True.intro⟩, step234739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90237 : Forces 13 101 10 [1,9,0,7,6,8,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153371
  decide +kernel

theorem step90238 : Forces 13 101 10 [1,0,9,7,6,8,0,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step153372 : Forces 13 101 11 [1,0,0,7,6,8,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a49925071283084145962882),(1,p 0x64c52499283884184922082),(1,p 0x62944c841c38e1882)] ?_
  decide +kernel

theorem step330184 : Forces 13 101 13 [1,10,0,7,6,8,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330185 : Forces 13 101 13 [1,10,12,7,6,8,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step330186 : Forces 13 101 13 [1,10,0,7,6,8,9,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step330187 : Forces 13 101 13 [1,10,0,7,6,8,9,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234740 : Forces 13 101 12 [1,10,0,7,6,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330186⟩, True.intro⟩, step330187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153373 : Forces 13 101 11 [1,10,0,7,6,8,9,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234740
  decide +kernel

theorem step153374 : Forces 13 101 11 [1,0,10,7,6,8,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step153375 : Forces 13 101 11 [1,0,0,7,6,8,9,10,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step153376 : Forces 13 101 11 [1,0,0,7,6,8,9,0,4,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step90239 : Forces 13 101 10 [1,0,0,7,6,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153373⟩, step153374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153375⟩, True.intro⟩, step153376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90240 : Forces 13 101 10 [1,0,0,7,6,8,0,9,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step90241 : Forces 13 101 10 [1,0,0,7,6,8,0,0,4,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step43387 : Forces 13 101 9 [1,0,0,7,6,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90237⟩, step90238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90239⟩, step90240⟩, True.intro⟩, step90241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90242 : Forces 13 101 10 [1,0,0,7,6,0,8,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step234741 : Forces 13 101 12 [1,9,0,7,6,0,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step330188 : Forces 13 101 13 [1,9,11,7,6,0,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330189 : Forces 13 101 13 [1,9,11,7,6,12,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step330190 : Forces 13 101 13 [1,9,11,7,6,0,8,12,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step330191 : Forces 13 101 13 [1,9,11,7,6,0,8,0,4,12,3,2] [] Required := by
  refine collision 0 3 8 12 21 ?_
  decide +kernel

theorem step234742 : Forces 13 101 12 [1,9,11,7,6,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330189⟩, True.intro⟩, step330190⟩, True.intro⟩, step330191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330192 : Forces 13 101 13 [1,9,0,7,6,11,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330193 : Forces 13 101 13 [1,9,12,7,6,11,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step330194 : Forces 13 101 13 [1,9,0,7,6,11,8,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step330195 : Forces 13 101 13 [1,9,0,7,6,11,8,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234743 : Forces 13 101 12 [1,9,0,7,6,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330194⟩, True.intro⟩, step330195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234744 : Forces 13 101 12 [1,9,0,7,6,0,8,11,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c8314398834518828c2)] ?_
  decide +kernel

theorem step234745 : Forces 13 101 12 [1,9,0,7,6,0,8,0,4,11,3,2] [] Required := by
  refine priced 10001 [(909,p 0x324a0e44731439882c518820c2),(455,p 0x264a0e3c731431882c318818c2),(454,p 0x4a103c631418c6)] ?_
  decide +kernel

theorem step153377 : Forces 13 101 11 [1,9,0,7,6,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234742⟩, True.intro⟩, True.intro⟩, step234743⟩, True.intro⟩, step234744⟩, True.intro⟩, step234745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90243 : Forces 13 101 10 [1,9,0,7,6,0,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153377
  decide +kernel

theorem step90244 : Forces 13 101 10 [1,0,9,7,6,0,8,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step153378 : Forces 13 101 11 [1,0,0,7,6,9,8,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a49925071283084145962882),(1,p 0x64c52499283884184922082),(1,p 0x62944c841c38e1882)] ?_
  decide +kernel

theorem step330196 : Forces 13 101 13 [1,10,0,7,6,9,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330197 : Forces 13 101 13 [1,10,12,7,6,9,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step330198 : Forces 13 101 13 [1,10,0,7,6,9,8,12,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step330199 : Forces 13 101 13 [1,10,0,7,6,9,8,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234746 : Forces 13 101 12 [1,10,0,7,6,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330198⟩, True.intro⟩, step330199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153379 : Forces 13 101 11 [1,10,0,7,6,9,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234746
  decide +kernel

theorem step153380 : Forces 13 101 11 [1,0,10,7,6,9,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step153381 : Forces 13 101 11 [1,0,0,7,6,9,8,10,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 22 ?_
  decide +kernel

theorem step153382 : Forces 13 101 11 [1,0,0,7,6,9,8,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90245 : Forces 13 101 10 [1,0,0,7,6,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153379⟩, step153380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153381⟩, True.intro⟩, step153382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90246 : Forces 13 101 10 [1,0,0,7,6,0,8,9,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step90247 : Forces 13 101 10 [1,0,0,7,6,0,8,0,4,9,3,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step43388 : Forces 13 101 9 [1,0,0,7,6,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90243⟩, step90244⟩, True.intro⟩, True.intro⟩, step90245⟩, True.intro⟩, step90246⟩, True.intro⟩, step90247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43389 : Forces 13 101 9 [1,0,0,7,6,0,0,8,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step43390 : Forces 13 101 9 [1,0,0,7,6,0,0,0,4,8,3,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step19378 : Forces 13 101 8 [1,0,0,7,6,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43385⟩, step43386⟩, True.intro⟩, True.intro⟩, step43387⟩, step43388⟩, step43389⟩, True.intro⟩, step43390⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
