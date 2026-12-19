import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40591 : Forces 13 101 9 [1,0,7,0,5,0,0,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step145220 : Forces 13 101 11 [1,8,7,0,5,0,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step145221 : Forces 13 101 11 [1,8,7,10,5,0,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step145222 : Forces 13 101 11 [1,8,7,0,5,10,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step223937 : Forces 13 101 12 [1,8,7,0,5,0,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223938 : Forces 13 101 12 [1,8,7,11,5,0,10,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step223939 : Forces 13 101 12 [1,8,7,0,5,11,10,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step317355 : Forces 13 101 13 [1,8,7,0,5,0,10,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step317356 : Forces 13 101 13 [1,8,7,12,5,0,10,11,3,0,4,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step386566 : Forces 13 101 14 [1,8,7,0,5,12,10,11,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step386567 : Forces 13 101 14 [1,8,7,13,5,12,10,11,3,0,4,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step386568 : Forces 13 101 14 [1,8,7,0,5,12,10,11,3,13,4,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step317357 : Forces 13 101 13 [1,8,7,0,5,12,10,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step386566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317358 : Forces 13 101 13 [1,8,7,0,5,0,10,11,3,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step223940 : Forces 13 101 12 [1,8,7,0,5,0,10,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317356⟩, True.intro⟩, step317357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223941 : Forces 13 101 12 [1,8,7,0,5,0,10,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step145223 : Forces 13 101 11 [1,8,7,0,5,0,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223938⟩, True.intro⟩, step223939⟩, True.intro⟩, step223940⟩, True.intro⟩, step223941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223942 : Forces 13 101 12 [1,8,7,0,5,0,0,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step223943 : Forces 13 101 12 [1,8,7,11,5,0,0,10,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step223944 : Forces 13 101 12 [1,8,7,0,5,11,0,10,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step317359 : Forces 13 101 13 [1,8,7,0,5,0,11,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step317360 : Forces 13 101 13 [1,8,7,12,5,0,11,10,3,0,4,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step423528 : Forces 13 101 15 [1,8,7,0,5,12,11,10,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423529 : Forces 13 101 15 [1,8,7,14,5,12,11,10,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step423530 : Forces 13 101 15 [1,8,7,0,5,12,11,10,3,14,4,2] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step386569 : Forces 13 101 14 [1,8,7,0,5,12,11,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step423528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317361 : Forces 13 101 13 [1,8,7,0,5,12,11,10,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step386569
  decide +kernel

theorem step317362 : Forces 13 101 13 [1,8,7,0,5,0,11,10,3,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step223945 : Forces 13 101 12 [1,8,7,0,5,0,11,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317360⟩, True.intro⟩, step317361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223946 : Forces 13 101 12 [1,8,7,0,5,0,0,10,3,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step145224 : Forces 13 101 11 [1,8,7,0,5,0,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step223942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223943⟩, True.intro⟩, step223944⟩, step223945⟩, True.intro⟩, True.intro⟩, step223946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145225 : Forces 13 101 11 [1,8,7,0,5,0,0,0,3,10,4,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step84228 : Forces 13 101 10 [1,8,7,0,5,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145221⟩, True.intro⟩, step145222⟩, step145223⟩, step145224⟩, True.intro⟩, step145225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40592 : Forces 13 101 9 [1,8,7,0,5,0,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84228
  decide +kernel

theorem step40593 : Forces 13 101 9 [1,0,7,8,5,0,0,0,3,0,4,2] [] Required := by
  refine priced 50 [(1,p 0x3262926534c8314398818c31a3082),(2,p 0x3262926534c8314398818c3162882),(1,p 0x193149329a6398a1cc4162882),(2,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step84229 : Forces 13 101 10 [1,0,7,0,5,8,0,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step223947 : Forces 13 101 12 [1,9,7,0,5,8,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step223948 : Forces 13 101 12 [1,9,7,11,5,8,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step317363 : Forces 13 101 13 [1,9,7,0,5,8,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317364 : Forces 13 101 13 [1,9,7,12,5,8,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step423531 : Forces 13 101 15 [1,9,7,0,5,8,11,12,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423532 : Forces 13 101 15 [1,9,7,14,5,8,11,12,3,0,4,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step423533 : Forces 13 101 15 [1,9,7,0,5,8,11,12,3,14,4,2] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step386570 : Forces 13 101 14 [1,9,7,0,5,8,11,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step423531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317365 : Forces 13 101 13 [1,9,7,0,5,8,11,12,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step386570
  decide +kernel

theorem step317366 : Forces 13 101 13 [1,9,7,0,5,8,11,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step223949 : Forces 13 101 12 [1,9,7,0,5,8,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317365⟩, True.intro⟩, step317366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317367 : Forces 13 101 13 [1,9,7,0,5,8,0,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step317368 : Forces 13 101 13 [1,9,7,12,5,8,0,11,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step440809 : Forces 13 101 16 [1,9,7,0,5,8,12,11,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440810 : Forces 13 101 16 [1,9,7,15,5,8,12,11,3,0,4,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step440811 : Forces 13 101 16 [1,9,7,0,5,8,12,11,3,15,4,2] [] Required := by
  refine priced 9998 [(769,p 0x68c41852082902),(2308,p 0x2108)] ?_
  decide +kernel

theorem step423534 : Forces 13 101 15 [1,9,7,0,5,8,12,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step440809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386571 : Forces 13 101 14 [1,9,7,0,5,8,12,11,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step423534
  decide +kernel

theorem step317369 : Forces 13 101 13 [1,9,7,0,5,8,12,11,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step386571
  decide +kernel

theorem step317370 : Forces 13 101 13 [1,9,7,0,5,8,0,11,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step223950 : Forces 13 101 12 [1,9,7,0,5,8,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317368⟩, True.intro⟩, True.intro⟩, step317369⟩, True.intro⟩, True.intro⟩, step317370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223951 : Forces 13 101 12 [1,9,7,0,5,8,0,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145226 : Forces 13 101 11 [1,9,7,0,5,8,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223948⟩, True.intro⟩, True.intro⟩, step223949⟩, step223950⟩, True.intro⟩, step223951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84230 : Forces 13 101 10 [1,9,7,0,5,8,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145226
  decide +kernel

theorem step84231 : Forces 13 101 10 [1,0,7,9,5,8,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step145227 : Forces 13 101 11 [1,0,7,0,5,8,9,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145228 : Forces 13 101 11 [1,10,7,0,5,8,9,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step145229 : Forces 13 101 11 [1,0,7,10,5,8,9,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step145230 : Forces 13 101 11 [1,0,7,0,5,8,9,10,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step145231 : Forces 13 101 11 [1,0,7,0,5,8,9,0,3,10,4,2] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step84232 : Forces 13 101 10 [1,0,7,0,5,8,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145228⟩, True.intro⟩, step145229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145230⟩, True.intro⟩, step145231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84233 : Forces 13 101 10 [1,0,7,0,5,8,0,9,3,0,4,2] [] Required := by
  refine priced 28 [(1,p 0x19314918a41524e612728d1883162882),(1,p 0x19314918a41324e612728d1883162882),(1,p 0x19314918a41324e612728d1883122082)] ?_
  decide +kernel

theorem step84234 : Forces 13 101 10 [1,0,7,0,5,8,0,0,3,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step40594 : Forces 13 101 9 [1,0,7,0,5,8,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84230⟩, True.intro⟩, step84231⟩, True.intro⟩, True.intro⟩, step84232⟩, step84233⟩, True.intro⟩, step84234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84235 : Forces 13 101 10 [1,0,7,0,5,0,8,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step223952 : Forces 13 101 12 [1,9,7,0,5,0,8,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223953 : Forces 13 101 12 [1,9,7,11,5,0,8,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step223954 : Forces 13 101 12 [1,9,7,0,5,11,8,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step317371 : Forces 13 101 13 [1,9,7,0,5,0,8,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step317372 : Forces 13 101 13 [1,9,7,12,5,0,8,11,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step317373 : Forces 13 101 13 [1,9,7,0,5,12,8,11,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step317374 : Forces 13 101 13 [1,9,7,0,5,0,8,11,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step223955 : Forces 13 101 12 [1,9,7,0,5,0,8,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317372⟩, True.intro⟩, step317373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223956 : Forces 13 101 12 [1,9,7,0,5,0,8,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145232 : Forces 13 101 11 [1,9,7,0,5,0,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223953⟩, True.intro⟩, step223954⟩, True.intro⟩, step223955⟩, True.intro⟩, step223956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84236 : Forces 13 101 10 [1,9,7,0,5,0,8,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145232
  decide +kernel

theorem step84237 : Forces 13 101 10 [1,0,7,9,5,0,8,0,3,0,4,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step145233 : Forces 13 101 11 [1,0,7,0,5,9,8,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145234 : Forces 13 101 11 [1,10,7,0,5,9,8,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step145235 : Forces 13 101 11 [1,0,7,10,5,9,8,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step145236 : Forces 13 101 11 [1,0,7,0,5,9,8,10,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step145237 : Forces 13 101 11 [1,0,7,0,5,9,8,0,3,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step84238 : Forces 13 101 10 [1,0,7,0,5,9,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145234⟩, True.intro⟩, step145235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145236⟩, True.intro⟩, step145237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84239 : Forces 13 101 10 [1,0,7,0,5,0,8,9,3,0,4,2] [] Required := by
  refine priced 10006 [(313,p 0x19314918a40c51c992628f1883162882),(312,p 0x19314918a40a51c992628f1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step84240 : Forces 13 101 10 [1,0,7,0,5,0,8,0,3,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40595 : Forces 13 101 9 [1,0,7,0,5,0,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84236⟩, True.intro⟩, step84237⟩, True.intro⟩, step84238⟩, True.intro⟩, step84239⟩, True.intro⟩, step84240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40596 : Forces 13 101 9 [1,0,7,0,5,0,0,8,3,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step40597 : Forces 13 101 9 [1,0,7,0,5,0,0,0,3,8,4,2] [] Required := by
  refine priced 10002 [(179,p 0xcaa78e628d1883162882),(357,p 0xaa678e628d18830e1882),(893,p 0xaa678e628b14830e1882),(357,p 0x9a278e628b14830e1882),(178,p 0x2689e318a14840e1882),(357,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step18340 : Forces 13 101 8 [1,0,7,0,5,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40592⟩, True.intro⟩, step40593⟩, True.intro⟩, step40594⟩, step40595⟩, step40596⟩, True.intro⟩, step40597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40598 : Forces 13 101 9 [1,0,0,7,5,0,0,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca699062873105962882),(1,p 0x64c5249a688e62863104922082),(1,p 0x62944d13c631438e1882)] ?_
  decide +kernel

theorem step145238 : Forces 13 101 11 [1,8,0,7,5,0,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step145239 : Forces 13 101 11 [1,8,10,7,5,0,0,0,3,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step223957 : Forces 13 101 12 [1,8,0,7,5,10,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223958 : Forces 13 101 12 [1,8,11,7,5,10,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step386572 : Forces 13 101 14 [1,8,0,7,5,10,11,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386573 : Forces 13 101 14 [1,8,13,7,5,10,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step386574 : Forces 13 101 14 [1,8,0,7,5,10,11,13,3,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c528c34618830c2),(277,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step386575 : Forces 13 101 14 [1,8,0,7,5,10,11,0,3,13,4,2] [] Required := by
  refine collision 3 6 8 12 22 ?_
  decide +kernel

theorem step317375 : Forces 13 101 13 [1,8,0,7,5,10,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386574⟩, True.intro⟩, step386575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223959 : Forces 13 101 12 [1,8,0,7,5,10,11,0,3,0,4,2] [] Required := by
  refine advance 3 5 ?_ step317375
  decide +kernel

theorem step223960 : Forces 13 101 12 [1,8,0,7,5,10,0,11,3,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939439c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step223961 : Forces 13 101 12 [1,8,0,7,5,10,0,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step145240 : Forces 13 101 11 [1,8,0,7,5,10,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223959⟩, step223960⟩, True.intro⟩, step223961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223962 : Forces 13 101 12 [1,8,0,7,5,0,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223963 : Forces 13 101 12 [1,8,11,7,5,0,10,0,3,0,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step386576 : Forces 13 101 14 [1,8,0,7,5,11,10,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386577 : Forces 13 101 14 [1,8,13,7,5,11,10,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step386578 : Forces 13 101 14 [1,8,0,7,5,11,10,13,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step386579 : Forces 13 101 14 [1,8,0,7,5,11,10,0,3,13,4,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step317376 : Forces 13 101 13 [1,8,0,7,5,11,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386578⟩, True.intro⟩, step386579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223964 : Forces 13 101 12 [1,8,0,7,5,11,10,0,3,0,4,2] [] Required := by
  refine advance 3 5 ?_ step317376
  decide +kernel

theorem step223965 : Forces 13 101 12 [1,8,0,7,5,0,10,11,3,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c8314398834518828c2)] ?_
  decide +kernel

theorem step223966 : Forces 13 101 12 [1,8,0,7,5,0,10,0,3,11,4,2] [] Required := by
  refine priced 33 [(1,p 0x324a0e3c731439882c518828c2),(1,p 0x2a4a0e3c731439882c518828c2),(1,p 0x2a4a0e3c731431882c418820c2),(8,p 0x4a1034631418c6)] ?_
  decide +kernel

theorem step145241 : Forces 13 101 11 [1,8,0,7,5,0,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223963⟩, True.intro⟩, True.intro⟩, step223964⟩, True.intro⟩, step223965⟩, True.intro⟩, step223966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145242 : Forces 13 101 11 [1,8,0,7,5,0,0,10,3,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c9314398834518828c2),(527,p 0x19314918a4134c831431882c518828c2)] ?_
  decide +kernel

theorem step145243 : Forces 13 101 11 [1,8,0,7,5,0,0,0,3,10,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x6533c731439882c418820c2),(1428,p 0x1e318c)] ?_
  decide +kernel

theorem step84241 : Forces 13 101 10 [1,8,0,7,5,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145239⟩, True.intro⟩, True.intro⟩, step145240⟩, step145241⟩, step145242⟩, True.intro⟩, step145243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40599 : Forces 13 101 9 [1,8,0,7,5,0,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84241
  decide +kernel

theorem step40600 : Forces 13 101 9 [1,0,8,7,5,0,0,0,3,0,4,2] [] Required := by
  refine priced 50 [(1,p 0x3262926534c8314398818c31a3082),(2,p 0x3262926534c8314398818c3162882),(1,p 0x193149329a6398a1cc4162882),(2,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step40601 : Forces 13 101 9 [1,0,0,7,5,8,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(161,p 0x32629265524e61272873906962882),(645,p 0x32629265324e61072873906962882),(377,p 0x3262924d31ce60e728739058e1882),(54,p 0x1931492678e730739438a1082)] ?_
  decide +kernel

theorem step84242 : Forces 13 101 10 [1,0,0,7,5,0,8,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step223967 : Forces 13 101 12 [1,9,0,7,5,0,8,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223968 : Forces 13 101 12 [1,9,11,7,5,0,8,0,3,0,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step386580 : Forces 13 101 14 [1,9,0,7,5,11,8,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386581 : Forces 13 101 14 [1,9,13,7,5,11,8,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step386582 : Forces 13 101 14 [1,9,0,7,5,11,8,13,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step386583 : Forces 13 101 14 [1,9,0,7,5,11,8,0,3,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step317377 : Forces 13 101 13 [1,9,0,7,5,11,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386582⟩, True.intro⟩, step386583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223969 : Forces 13 101 12 [1,9,0,7,5,11,8,0,3,0,4,2] [] Required := by
  refine advance 3 5 ?_ step317377
  decide +kernel

theorem step223970 : Forces 13 101 12 [1,9,0,7,5,0,8,11,3,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step223971 : Forces 13 101 12 [1,9,0,7,5,0,8,0,3,11,4,2] [] Required := by
  refine priced 33 [(1,p 0x324a0e3c731439882c518828c2),(1,p 0x2a4a0e3c731439882c518828c2),(1,p 0x2a4a0e3c731431882c418820c2),(8,p 0x4a1034631418c6)] ?_
  decide +kernel

theorem step145244 : Forces 13 101 11 [1,9,0,7,5,0,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223968⟩, True.intro⟩, True.intro⟩, step223969⟩, True.intro⟩, step223970⟩, True.intro⟩, step223971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84243 : Forces 13 101 10 [1,9,0,7,5,0,8,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145244
  decide +kernel

theorem step84244 : Forces 13 101 10 [1,0,9,7,5,0,8,0,3,0,4,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step84245 : Forces 13 101 10 [1,0,0,7,5,9,8,0,3,0,4,2] [] Required := by
  refine priced 10001 [(345,p 0x19314932620e290612828941079a3082),(766,p 0x64c52499283884185922082),(153,p 0xc98a48942038a1082)] ?_
  decide +kernel

theorem step84246 : Forces 13 101 10 [1,0,0,7,5,0,8,9,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 12 ?_
  decide +kernel

theorem step84247 : Forces 13 101 10 [1,0,0,7,5,0,8,0,3,9,4,2] [] Required := by
  refine collision 3 5 8 10 12 ?_
  decide +kernel

theorem step40602 : Forces 13 101 9 [1,0,0,7,5,0,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84243⟩, step84244⟩, True.intro⟩, True.intro⟩, step84245⟩, True.intro⟩, step84246⟩, True.intro⟩, step84247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40603 : Forces 13 101 9 [1,0,0,7,5,0,0,8,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step40604 : Forces 13 101 9 [1,0,0,7,5,0,0,0,3,8,4,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step18341 : Forces 13 101 8 [1,0,0,7,5,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40599⟩, step40600⟩, True.intro⟩, True.intro⟩, step40601⟩, step40602⟩, step40603⟩, True.intro⟩, step40604⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
