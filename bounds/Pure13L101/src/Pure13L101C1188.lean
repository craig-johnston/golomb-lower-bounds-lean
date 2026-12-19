import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36535 : Forces 13 101 9 [1,0,7,0,3,0,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step137437 : Forces 13 101 11 [1,8,7,0,3,0,0,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step137438 : Forces 13 101 11 [1,8,7,10,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 9998 [(435,p 0x6592d282689062873103186),(435,p 0x32c9694134483143188),(434,p 0x32c9494134483143188)] ?_
  decide +kernel

theorem step214154 : Forces 13 101 12 [1,8,7,0,3,10,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step214155 : Forces 13 101 12 [1,8,7,11,3,10,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step214156 : Forces 13 101 12 [1,8,7,0,3,10,11,5,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step214157 : Forces 13 101 12 [1,8,7,0,3,10,0,5,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step214158 : Forces 13 101 12 [1,8,7,0,3,10,0,5,0,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step137439 : Forces 13 101 11 [1,8,7,0,3,10,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step214154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214155⟩, True.intro⟩, True.intro⟩, step214156⟩, True.intro⟩, step214157⟩, step214158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137440 : Forces 13 101 11 [1,8,7,0,3,0,10,5,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step137441 : Forces 13 101 11 [1,8,7,0,3,0,0,5,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step137442 : Forces 13 101 11 [1,8,7,0,3,0,0,5,0,10,4,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step77252 : Forces 13 101 10 [1,8,7,0,3,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step137437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137438⟩, True.intro⟩, step137439⟩, step137440⟩, True.intro⟩, step137441⟩, step137442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36536 : Forces 13 101 9 [1,8,7,0,3,0,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step77252
  decide +kernel

theorem step36537 : Forces 13 101 9 [1,0,7,8,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 10002 [(213,p 0x32c9894174c9314418820c31a3082),(638,p 0x32c989415448314398818c3162882),(426,p 0xca64a5044d18c50e1882)] ?_
  decide +kernel

theorem step77253 : Forces 13 101 10 [1,0,7,0,3,8,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step306681 : Forces 13 101 13 [1,9,7,0,3,8,0,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step306682 : Forces 13 101 13 [1,9,7,12,3,8,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step306683 : Forces 13 101 13 [1,9,7,0,3,8,12,5,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step306684 : Forces 13 101 13 [1,9,7,0,3,8,0,5,12,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step306685 : Forces 13 101 13 [1,9,7,0,3,8,0,5,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step214159 : Forces 13 101 12 [1,9,7,0,3,8,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step306681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306682⟩, True.intro⟩, True.intro⟩, step306683⟩, True.intro⟩, step306684⟩, step306685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137443 : Forces 13 101 11 [1,9,7,0,3,8,0,5,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step214159
  decide +kernel

theorem step77254 : Forces 13 101 10 [1,9,7,0,3,8,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137443
  decide +kernel

theorem step77255 : Forces 13 101 10 [1,0,7,9,3,8,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step77256 : Forces 13 101 10 [1,0,7,0,3,8,9,5,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x655252812938d14830e1882),(1,p 0x655252812938b10830e1882)] ?_
  decide +kernel

theorem step77257 : Forces 13 101 10 [1,0,7,0,3,8,0,5,9,0,4,2] [] Required := by
  refine priced 5000 [(86,p 0x19314918a41524e612728d1883162882),(345,p 0x19314918a41324e612728d1883162882),(86,p 0x19314918a41324e612728d1883122082),(259,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step137444 : Forces 13 101 11 [1,0,7,0,3,8,0,5,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step137445 : Forces 13 101 11 [1,10,7,0,3,8,0,5,0,9,4,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step137446 : Forces 13 101 11 [1,0,7,10,3,8,0,5,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step137447 : Forces 13 101 11 [1,0,7,0,3,8,10,5,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step137448 : Forces 13 101 11 [1,0,7,0,3,8,0,5,10,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step77258 : Forces 13 101 10 [1,0,7,0,3,8,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step137444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137445⟩, True.intro⟩, step137446⟩, True.intro⟩, True.intro⟩, step137447⟩, True.intro⟩, step137448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36538 : Forces 13 101 9 [1,0,7,0,3,8,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step77253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77254⟩, True.intro⟩, step77255⟩, True.intro⟩, True.intro⟩, step77256⟩, True.intro⟩, step77257⟩, step77258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77259 : Forces 13 101 10 [1,0,7,0,3,0,8,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step214160 : Forces 13 101 12 [1,9,7,0,3,0,8,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step214161 : Forces 13 101 12 [1,9,7,11,3,0,8,5,0,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x1964a4a04a4e4483143188)] ?_
  decide +kernel

theorem step306686 : Forces 13 101 13 [1,9,7,0,3,11,8,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step306687 : Forces 13 101 13 [1,9,7,12,3,11,8,5,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step306688 : Forces 13 101 13 [1,9,7,0,3,11,8,5,12,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step306689 : Forces 13 101 13 [1,9,7,0,3,11,8,5,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step214162 : Forces 13 101 12 [1,9,7,0,3,11,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step306686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306688⟩, step306689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214163 : Forces 13 101 12 [1,9,7,0,3,0,8,5,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step214164 : Forces 13 101 12 [1,9,7,0,3,0,8,5,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step137449 : Forces 13 101 11 [1,9,7,0,3,0,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step214160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214161⟩, True.intro⟩, step214162⟩, True.intro⟩, True.intro⟩, step214163⟩, step214164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77260 : Forces 13 101 10 [1,9,7,0,3,0,8,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137449
  decide +kernel

theorem step77261 : Forces 13 101 10 [1,0,7,9,3,0,8,5,0,0,4,2] [] Required := by
  refine priced 10002 [(313,p 0x1964c4a05a4e44831439881cc3162882),(187,p 0x1964a4a04a4e44831439881cc3162882),(313,p 0x1964a4a04a4e448314398818c3162882),(437,p 0xcb2525025271e398a18c4162882)] ?_
  decide +kernel

theorem step77262 : Forces 13 101 10 [1,0,7,0,3,9,8,5,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x655252812938d14830e1882),(1,p 0x655252812938b10830e1882)] ?_
  decide +kernel

theorem step77263 : Forces 13 101 10 [1,0,7,0,3,0,8,5,9,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step77264 : Forces 13 101 10 [1,0,7,0,3,0,8,5,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step36539 : Forces 13 101 9 [1,0,7,0,3,0,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step77259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77260⟩, True.intro⟩, step77261⟩, True.intro⟩, step77262⟩, True.intro⟩, True.intro⟩, step77263⟩, step77264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36540 : Forces 13 101 9 [1,0,7,0,3,0,0,5,8,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step77265 : Forces 13 101 10 [1,0,7,0,3,0,0,5,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step77266 : Forces 13 101 10 [1,9,7,0,3,0,0,5,0,8,4,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step77267 : Forces 13 101 10 [1,0,7,9,3,0,0,5,0,8,4,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step77268 : Forces 13 101 10 [1,0,7,0,3,9,0,5,0,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step77269 : Forces 13 101 10 [1,0,7,0,3,0,9,5,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step77270 : Forces 13 101 10 [1,0,7,0,3,0,0,5,9,8,4,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step36541 : Forces 13 101 9 [1,0,7,0,3,0,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step77265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77266⟩, True.intro⟩, step77267⟩, True.intro⟩, step77268⟩, step77269⟩, True.intro⟩, step77270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16390 : Forces 13 101 8 [1,0,7,0,3,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step36535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36536⟩, True.intro⟩, step36537⟩, True.intro⟩, step36538⟩, step36539⟩, True.intro⟩, step36540⟩, step36541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16391 : Forces 13 101 8 [1,0,0,7,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 9999 [(112,p 0x65931283299262883106962882),(113,p 0x65931283289062883106962882),(674,p 0x65931282689062883106962882),(112,p 0x65931282689062863105962882),(225,p 0x52941ce70a1082)] ?_
  decide +kernel

theorem step36542 : Forces 13 101 9 [1,0,0,0,3,7,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step214165 : Forces 13 101 12 [1,8,0,0,3,7,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step306690 : Forces 13 101 13 [1,8,11,0,3,7,0,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step306691 : Forces 13 101 13 [1,8,11,12,3,7,0,5,0,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step306692 : Forces 13 101 13 [1,8,11,0,3,7,12,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step379299 : Forces 13 101 14 [1,8,11,0,3,7,0,5,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379300 : Forces 13 101 14 [1,8,11,13,3,7,0,5,12,0,4,2] [] Required := by
  refine priced 97 [(1,p 0x32629231482649cc20e510720738c39c4),(8,p 0xc98a48c520992730839439c8),(1,p 0x64c524990730839439c8),(1,p 0x32629244839839ca)] ?_
  decide +kernel

theorem step379301 : Forces 13 101 14 [1,8,11,0,3,7,13,5,12,0,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step379302 : Forces 13 101 14 [1,8,11,0,3,7,0,5,12,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step306693 : Forces 13 101 13 [1,8,11,0,3,7,0,5,12,0,4,2] [] Required := by
  refine splitGap ?_ step379299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379300⟩, True.intro⟩, True.intro⟩, step379301⟩, True.intro⟩, True.intro⟩, step379302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379303 : Forces 13 101 14 [1,8,11,0,3,7,0,5,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step379304 : Forces 13 101 14 [1,8,11,13,3,7,0,5,0,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step379305 : Forces 13 101 14 [1,8,11,0,3,7,13,5,0,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step379306 : Forces 13 101 14 [1,8,11,0,3,7,0,5,13,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step306694 : Forces 13 101 13 [1,8,11,0,3,7,0,5,0,12,4,2] [] Required := by
  refine splitGap ?_ step379303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379304⟩, True.intro⟩, True.intro⟩, step379305⟩, True.intro⟩, step379306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214166 : Forces 13 101 12 [1,8,11,0,3,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step306690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306691⟩, True.intro⟩, True.intro⟩, step306692⟩, True.intro⟩, step306693⟩, step306694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214167 : Forces 13 101 12 [1,8,0,11,3,7,0,5,0,0,4,2] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step306695 : Forces 13 101 13 [1,8,0,0,3,7,11,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step306696 : Forces 13 101 13 [1,8,12,0,3,7,11,5,0,0,4,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step306697 : Forces 13 101 13 [1,8,0,12,3,7,11,5,0,0,4,2] [] Required := by
  refine priced 9999 [(588,p 0x65931281693894984a4a34518828c2),(1177,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step379307 : Forces 13 101 14 [1,8,0,0,3,7,11,5,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step379308 : Forces 13 101 14 [1,8,13,0,3,7,11,5,12,0,4,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step379309 : Forces 13 101 14 [1,8,0,13,3,7,11,5,12,0,4,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step379310 : Forces 13 101 14 [1,8,0,0,3,7,11,5,12,13,4,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step306698 : Forces 13 101 13 [1,8,0,0,3,7,11,5,12,0,4,2] [] Required := by
  refine splitGap ?_ step379307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379308⟩, step379309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306699 : Forces 13 101 13 [1,8,0,0,3,7,11,5,0,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step214168 : Forces 13 101 12 [1,8,0,0,3,7,11,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step306695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306696⟩, step306697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306698⟩, step306699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306700 : Forces 13 101 13 [1,8,0,0,3,7,0,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step379311 : Forces 13 101 14 [1,8,12,0,3,7,0,5,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379312 : Forces 13 101 14 [1,8,12,13,3,7,0,5,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step379313 : Forces 13 101 14 [1,8,12,0,3,7,13,5,11,0,4,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step419604 : Forces 13 101 15 [1,8,12,0,3,7,0,5,11,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419605 : Forces 13 101 15 [1,8,12,14,3,7,0,5,11,13,4,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step419606 : Forces 13 101 15 [1,8,12,0,3,7,14,5,11,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step379314 : Forces 13 101 14 [1,8,12,0,3,7,0,5,11,13,4,2] [] Required := by
  refine splitGap ?_ step419604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419605⟩, True.intro⟩, True.intro⟩, step419606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306701 : Forces 13 101 13 [1,8,12,0,3,7,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step379311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379312⟩, True.intro⟩, True.intro⟩, step379313⟩, True.intro⟩, True.intro⟩, step379314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306702 : Forces 13 101 13 [1,8,0,12,3,7,0,5,11,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step379315 : Forces 13 101 14 [1,8,0,0,3,7,12,5,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step379316 : Forces 13 101 14 [1,8,13,0,3,7,12,5,11,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step379317 : Forces 13 101 14 [1,8,0,13,3,7,12,5,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step379318 : Forces 13 101 14 [1,8,0,0,3,7,12,5,11,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step306703 : Forces 13 101 13 [1,8,0,0,3,7,12,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step379315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379316⟩, step379317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306704 : Forces 13 101 13 [1,8,0,0,3,7,0,5,11,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step214169 : Forces 13 101 12 [1,8,0,0,3,7,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step306700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306701⟩, step306702⟩, True.intro⟩, True.intro⟩, step306703⟩, True.intro⟩, True.intro⟩, step306704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306705 : Forces 13 101 13 [1,8,0,0,3,7,0,5,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step379319 : Forces 13 101 14 [1,8,12,0,3,7,0,5,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step419607 : Forces 13 101 15 [1,8,12,13,3,7,0,5,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step419608 : Forces 13 101 15 [1,8,12,13,3,7,14,5,0,11,4,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step419609 : Forces 13 101 15 [1,8,12,13,3,7,0,5,14,11,4,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step379320 : Forces 13 101 14 [1,8,12,13,3,7,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step419607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419608⟩, True.intro⟩, step419609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379321 : Forces 13 101 14 [1,8,12,0,3,7,13,5,0,11,4,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step419610 : Forces 13 101 15 [1,8,12,0,3,7,0,5,13,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419611 : Forces 13 101 15 [1,8,12,14,3,7,0,5,13,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step419612 : Forces 13 101 15 [1,8,12,0,3,7,14,5,13,11,4,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step379322 : Forces 13 101 14 [1,8,12,0,3,7,0,5,13,11,4,2] [] Required := by
  refine splitGap ?_ step419610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419611⟩, True.intro⟩, True.intro⟩, step419612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306706 : Forces 13 101 13 [1,8,12,0,3,7,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step379319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379320⟩, True.intro⟩, True.intro⟩, step379321⟩, True.intro⟩, step379322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306707 : Forces 13 101 13 [1,8,0,12,3,7,0,5,0,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step306708 : Forces 13 101 13 [1,8,0,0,3,7,12,5,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step306709 : Forces 13 101 13 [1,8,0,0,3,7,0,5,12,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step214170 : Forces 13 101 12 [1,8,0,0,3,7,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step306705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306706⟩, step306707⟩, True.intro⟩, True.intro⟩, step306708⟩, True.intro⟩, step306709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137450 : Forces 13 101 11 [1,8,0,0,3,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step214165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214166⟩, step214167⟩, True.intro⟩, True.intro⟩, step214168⟩, True.intro⟩, step214169⟩, step214170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77271 : Forces 13 101 10 [1,8,0,0,3,7,0,5,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step137450
  decide +kernel

theorem step36543 : Forces 13 101 9 [1,8,0,0,3,7,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step77271
  decide +kernel

theorem step77272 : Forces 13 101 10 [1,0,8,0,3,7,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step77273 : Forces 13 101 10 [1,9,8,0,3,7,0,5,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step77274 : Forces 13 101 10 [1,0,8,9,3,7,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step77275 : Forces 13 101 10 [1,0,8,0,3,7,9,5,0,0,4,2] [] Required := by
  refine priced 10009 [(48,p 0x1964c4a0624e31261892952483224082),(240,p 0x1964c4a0624e31261892932483224082),(49,p 0x1964c4a0624e31261892931c831a3082),(1298,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step77276 : Forces 13 101 10 [1,0,8,0,3,7,0,5,9,0,4,2] [] Required := by
  refine priced 10001 [(684,p 0x19314918a41324e612728f1883162882),(85,p 0x19314918a41324e612728d18830e1882),(257,p 0x19314918a41320e610728d18830e1882),(85,p 0x19314918a41320e610728d14830e1882),(684,p 0xa1082)] ?_
  decide +kernel

theorem step214171 : Forces 13 101 12 [1,0,8,0,3,7,0,5,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step419613 : Forces 13 101 15 [1,11,8,0,3,7,0,5,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step419614 : Forces 13 101 15 [1,11,8,14,3,7,0,5,0,9,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step419615 : Forces 13 101 15 [1,11,8,0,3,7,14,5,0,9,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step419616 : Forces 13 101 15 [1,11,8,0,3,7,0,5,14,9,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step379323 : Forces 13 101 14 [1,11,8,0,3,7,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step419613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419614⟩, True.intro⟩, True.intro⟩, step419615⟩, True.intro⟩, step419616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306710 : Forces 13 101 13 [1,11,8,0,3,7,0,5,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step379323
  decide +kernel

theorem step214172 : Forces 13 101 12 [1,11,8,0,3,7,0,5,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step306710
  decide +kernel

theorem step214173 : Forces 13 101 12 [1,0,8,11,3,7,0,5,0,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step214174 : Forces 13 101 12 [1,0,8,0,3,7,11,5,0,9,4,2] [] Required := by
  refine priced 10001 [(938,p 0xc94940d14830e1882),(937,p 0xb92940d14830e1882),(625,p 0x4a5210840e1882)] ?_
  decide +kernel

theorem step214175 : Forces 13 101 12 [1,0,8,0,3,7,0,5,11,9,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step137451 : Forces 13 101 11 [1,0,8,0,3,7,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step214171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step214172⟩, True.intro⟩, step214173⟩, True.intro⟩, True.intro⟩, step214174⟩, True.intro⟩, step214175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77277 : Forces 13 101 10 [1,0,8,0,3,7,0,5,0,9,4,2] [] Required := by
  refine advance 4 6 ?_ step137451
  decide +kernel

theorem step36544 : Forces 13 101 9 [1,0,8,0,3,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step77272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77273⟩, True.intro⟩, step77274⟩, True.intro⟩, True.intro⟩, step77275⟩, True.intro⟩, step77276⟩, step77277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36545 : Forces 13 101 9 [1,0,0,8,3,7,0,5,0,0,4,2] [] Required := by
  refine priced 10004 [(192,p 0x32c98941524e610728839069a3082),(577,p 0x32c98941524e61072883906962882),(193,p 0x32c96941120e61072883906962882)] ?_
  decide +kernel

theorem step36546 : Forces 13 101 9 [1,0,0,0,3,7,8,5,0,0,4,2] [] Required := by
  refine priced 100 [(3,p 0x32c98940c49c624c31252a9a24082),(1,p 0xca64a5025271a38e1882),(13,p 0x65325281638e1882),(1,p 0x55325281638a1082)] ?_
  decide +kernel

theorem step36547 : Forces 13 101 9 [1,0,0,0,3,7,0,5,8,0,4,2] [] Required := by
  refine priced 10001 [(38,p 0x32629231482a49cc24e5226962882),(840,p 0x32629231482649cc24e51a6962882),(229,p 0x32629231482649cc20e51a58e1882),(76,p 0x839c38a1082)] ?_
  decide +kernel

theorem step77278 : Forces 13 101 10 [1,0,0,0,3,7,0,5,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step77279 : Forces 13 101 10 [1,9,0,0,3,7,0,5,0,8,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step214176 : Forces 13 101 12 [1,0,9,0,3,7,0,5,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step214177 : Forces 13 101 12 [1,11,9,0,3,7,0,5,0,8,4,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step214178 : Forces 13 101 12 [1,0,9,11,3,7,0,5,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step214179 : Forces 13 101 12 [1,0,9,0,3,7,11,5,0,8,4,2] [] Required := by
  refine priced 10001 [(938,p 0xc94940d14830e1882),(937,p 0xb92940d14830e1882),(625,p 0x4a5210840e1882)] ?_
  decide +kernel

theorem step214180 : Forces 13 101 12 [1,0,9,0,3,7,0,5,11,8,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step137452 : Forces 13 101 11 [1,0,9,0,3,7,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step214176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step214177⟩, True.intro⟩, step214178⟩, True.intro⟩, True.intro⟩, step214179⟩, True.intro⟩, step214180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77280 : Forces 13 101 10 [1,0,9,0,3,7,0,5,0,8,4,2] [] Required := by
  refine advance 4 6 ?_ step137452
  decide +kernel

theorem step77281 : Forces 13 101 10 [1,0,0,9,3,7,0,5,0,8,4,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step77282 : Forces 13 101 10 [1,0,0,0,3,7,9,5,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step77283 : Forces 13 101 10 [1,0,0,0,3,7,0,5,9,8,4,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step36548 : Forces 13 101 9 [1,0,0,0,3,7,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step77278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77279⟩, step77280⟩, step77281⟩, True.intro⟩, True.intro⟩, step77282⟩, True.intro⟩, step77283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16392 : Forces 13 101 8 [1,0,0,0,3,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step36542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36543⟩, step36544⟩, step36545⟩, True.intro⟩, True.intro⟩, step36546⟩, True.intro⟩, step36547⟩, step36548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36549 : Forces 13 101 9 [1,0,0,0,3,0,7,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step137453 : Forces 13 101 11 [1,8,0,0,3,0,7,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step214181 : Forces 13 101 12 [1,8,10,0,3,0,7,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step379324 : Forces 13 101 14 [1,8,10,11,3,0,7,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step379325 : Forces 13 101 14 [1,8,10,11,3,13,7,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step379326 : Forces 13 101 14 [1,8,10,11,3,0,7,5,13,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step379327 : Forces 13 101 14 [1,8,10,11,3,0,7,5,0,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step306711 : Forces 13 101 13 [1,8,10,11,3,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step379324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379325⟩, True.intro⟩, True.intro⟩, step379326⟩, step379327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214182 : Forces 13 101 12 [1,8,10,11,3,0,7,5,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step306711
  decide +kernel

theorem step214183 : Forces 13 101 12 [1,8,10,0,3,11,7,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step214184 : Forces 13 101 12 [1,8,10,0,3,0,7,5,11,0,4,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931488c41852082902)] ?_
  decide +kernel

theorem step379328 : Forces 13 101 14 [1,8,10,0,3,0,7,5,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step419617 : Forces 13 101 15 [1,8,10,13,3,0,7,5,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step419618 : Forces 13 101 15 [1,8,10,13,3,14,7,5,0,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step419619 : Forces 13 101 15 [1,8,10,13,3,0,7,5,14,11,4,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step379329 : Forces 13 101 14 [1,8,10,13,3,0,7,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step419617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419618⟩, True.intro⟩, True.intro⟩, step419619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379330 : Forces 13 101 14 [1,8,10,0,3,13,7,5,0,11,4,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step379331 : Forces 13 101 14 [1,8,10,0,3,0,7,5,13,11,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step306712 : Forces 13 101 13 [1,8,10,0,3,0,7,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step379328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379329⟩, True.intro⟩, step379330⟩, True.intro⟩, True.intro⟩, step379331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214185 : Forces 13 101 12 [1,8,10,0,3,0,7,5,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step306712
  decide +kernel

theorem step137454 : Forces 13 101 11 [1,8,10,0,3,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step214181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214182⟩, True.intro⟩, step214183⟩, True.intro⟩, True.intro⟩, step214184⟩, step214185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214186 : Forces 13 101 12 [1,8,0,10,3,0,7,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step419620 : Forces 13 101 15 [1,8,11,10,3,0,7,5,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step419621 : Forces 13 101 15 [1,8,11,10,3,14,7,5,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step419622 : Forces 13 101 15 [1,8,11,10,3,0,7,5,14,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step419623 : Forces 13 101 15 [1,8,11,10,3,0,7,5,0,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step379332 : Forces 13 101 14 [1,8,11,10,3,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step419620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419621⟩, True.intro⟩, True.intro⟩, step419622⟩, step419623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306713 : Forces 13 101 13 [1,8,11,10,3,0,7,5,0,0,4,2] [] Required := by
  refine advance 3 5 ?_ step379332
  decide +kernel

theorem step214187 : Forces 13 101 12 [1,8,11,10,3,0,7,5,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step306713
  decide +kernel

theorem step214188 : Forces 13 101 12 [1,8,0,10,3,11,7,5,0,0,4,2] [] Required := by
  refine priced 10004 [(541,p 0x65931281893894984a4a3c618830c2),(270,p 0x1964a4a04a4e2c518828c2),(540,p 0x6494a418c6)] ?_
  decide +kernel

theorem step214189 : Forces 13 101 12 [1,8,0,10,3,0,7,5,11,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c9314398834518828c2)] ?_
  decide +kernel

theorem step419624 : Forces 13 101 15 [1,8,0,10,3,0,7,5,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step447019 : Forces 13 101 17 [1,8,14,10,3,0,7,5,0,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447020 : Forces 13 101 17 [1,8,14,10,3,16,7,5,0,11,4,2] [] Required := by
  refine collision 0 3 5 7 23 ?_
  decide +kernel

theorem step447021 : Forces 13 101 17 [1,8,14,10,3,0,7,5,16,11,4,2] [] Required := by
  refine collision 0 4 8 12 33 ?_
  decide +kernel

theorem step439113 : Forces 13 101 16 [1,8,14,10,3,0,7,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step447019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447020⟩, True.intro⟩, True.intro⟩, step447021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419625 : Forces 13 101 15 [1,8,14,10,3,0,7,5,0,11,4,2] [] Required := by
  refine advance 9 11 ?_ step439113
  decide +kernel

theorem step419626 : Forces 13 101 15 [1,8,0,10,3,14,7,5,0,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step419627 : Forces 13 101 15 [1,8,0,10,3,0,7,5,14,11,4,2] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x34631418c6)] ?_
  decide +kernel

theorem step379333 : Forces 13 101 14 [1,8,0,10,3,0,7,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step419624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419625⟩, True.intro⟩, True.intro⟩, step419626⟩, True.intro⟩, True.intro⟩, step419627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306714 : Forces 13 101 13 [1,8,0,10,3,0,7,5,0,11,4,2] [] Required := by
  refine advance 3 5 ?_ step379333
  decide +kernel

theorem step214190 : Forces 13 101 12 [1,8,0,10,3,0,7,5,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step306714
  decide +kernel

theorem step137455 : Forces 13 101 11 [1,8,0,10,3,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step214186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214187⟩, True.intro⟩, True.intro⟩, step214188⟩, True.intro⟩, True.intro⟩, step214189⟩, step214190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137456 : Forces 13 101 11 [1,8,0,0,3,10,7,5,0,0,4,2] [] Required := by
  refine priced 9999 [(476,p 0x1964c4a0624e252612929134518828c2),(476,p 0x653252812938d2c318818c2),(953,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step137457 : Forces 13 101 11 [1,8,0,0,3,0,7,5,10,0,4,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step214191 : Forces 13 101 12 [1,8,0,0,3,0,7,5,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step379334 : Forces 13 101 14 [1,8,11,0,3,0,7,5,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step379335 : Forces 13 101 14 [1,8,11,13,3,0,7,5,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step379336 : Forces 13 101 14 [1,8,11,0,3,13,7,5,0,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step379337 : Forces 13 101 14 [1,8,11,0,3,0,7,5,13,10,4,2] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step306715 : Forces 13 101 13 [1,8,11,0,3,0,7,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step379334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379335⟩, True.intro⟩, step379336⟩, True.intro⟩, True.intro⟩, step379337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214192 : Forces 13 101 12 [1,8,11,0,3,0,7,5,0,10,4,2] [] Required := by
  refine advance 6 8 ?_ step306715
  decide +kernel

theorem step214193 : Forces 13 101 12 [1,8,0,11,3,0,7,5,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step214194 : Forces 13 101 12 [1,8,0,0,3,11,7,5,0,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step214195 : Forces 13 101 12 [1,8,0,0,3,0,7,5,11,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step137458 : Forces 13 101 11 [1,8,0,0,3,0,7,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step214191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214192⟩, step214193⟩, True.intro⟩, step214194⟩, True.intro⟩, True.intro⟩, step214195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77284 : Forces 13 101 10 [1,8,0,0,3,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step137453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137454⟩, step137455⟩, True.intro⟩, step137456⟩, True.intro⟩, True.intro⟩, step137457⟩, step137458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36550 : Forces 13 101 9 [1,8,0,0,3,0,7,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step77284
  decide +kernel

theorem step77285 : Forces 13 101 10 [1,0,8,0,3,0,7,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step214196 : Forces 13 101 12 [1,9,8,0,3,0,7,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step379338 : Forces 13 101 14 [1,9,8,11,3,0,7,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step379339 : Forces 13 101 14 [1,9,8,11,3,13,7,5,0,0,4,2] [] Required := by
  refine collision 1 4 4 8 28 ?_
  decide +kernel

theorem step379340 : Forces 13 101 14 [1,9,8,11,3,0,7,5,13,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step379341 : Forces 13 101 14 [1,9,8,11,3,0,7,5,0,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step306716 : Forces 13 101 13 [1,9,8,11,3,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step379338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379339⟩, True.intro⟩, True.intro⟩, step379340⟩, step379341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214197 : Forces 13 101 12 [1,9,8,11,3,0,7,5,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step306716
  decide +kernel

theorem step214198 : Forces 13 101 12 [1,9,8,0,3,11,7,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step214199 : Forces 13 101 12 [1,9,8,0,3,0,7,5,11,0,4,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931488c41852082902)] ?_
  decide +kernel

theorem step214200 : Forces 13 101 12 [1,9,8,0,3,0,7,5,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step137459 : Forces 13 101 11 [1,9,8,0,3,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step214196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214197⟩, True.intro⟩, step214198⟩, True.intro⟩, True.intro⟩, step214199⟩, step214200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77286 : Forces 13 101 10 [1,9,8,0,3,0,7,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137459
  decide +kernel

theorem step77287 : Forces 13 101 10 [1,0,8,9,3,0,7,5,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step77288 : Forces 13 101 10 [1,0,8,0,3,9,7,5,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step77289 : Forces 13 101 10 [1,0,8,0,3,0,7,5,9,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step137460 : Forces 13 101 11 [1,0,8,0,3,0,7,5,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step419628 : Forces 13 101 15 [1,10,8,0,3,0,7,5,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step447022 : Forces 13 101 17 [1,10,8,14,3,0,7,5,0,9,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447023 : Forces 13 101 17 [1,10,8,14,3,16,7,5,0,9,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step447024 : Forces 13 101 17 [1,10,8,14,3,0,7,5,16,9,4,2] [] Required := by
  refine collision 2 5 8 10 25 ?_
  decide +kernel

theorem step439114 : Forces 13 101 16 [1,10,8,14,3,0,7,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step447022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447023⟩, True.intro⟩, True.intro⟩, step447024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419629 : Forces 13 101 15 [1,10,8,14,3,0,7,5,0,9,4,2] [] Required := by
  refine advance 9 12 ?_ step439114
  decide +kernel

theorem step447025 : Forces 13 101 17 [1,10,8,0,3,14,7,5,0,9,4,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step447026 : Forces 13 101 17 [1,10,8,16,3,14,7,5,0,9,4,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step447027 : Forces 13 101 17 [1,10,8,0,3,14,7,5,16,9,4,2] [] Required := by
  refine collision 4 8 8 11 29 ?_
  decide +kernel

theorem step439115 : Forces 13 101 16 [1,10,8,0,3,14,7,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step447025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419630 : Forces 13 101 15 [1,10,8,0,3,14,7,5,0,9,4,2] [] Required := by
  refine advance 9 12 ?_ step439115
  decide +kernel

theorem step419631 : Forces 13 101 15 [1,10,8,0,3,0,7,5,14,9,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step379342 : Forces 13 101 14 [1,10,8,0,3,0,7,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step419628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419629⟩, True.intro⟩, step419630⟩, True.intro⟩, True.intro⟩, step419631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306717 : Forces 13 101 13 [1,10,8,0,3,0,7,5,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step379342
  decide +kernel

theorem step214201 : Forces 13 101 12 [1,10,8,0,3,0,7,5,0,9,4,2] [] Required := by
  refine advance 6 8 ?_ step306717
  decide +kernel

theorem step137461 : Forces 13 101 11 [1,10,8,0,3,0,7,5,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step214201
  decide +kernel

theorem step137462 : Forces 13 101 11 [1,0,8,10,3,0,7,5,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step137463 : Forces 13 101 11 [1,0,8,0,3,10,7,5,0,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step137464 : Forces 13 101 11 [1,0,8,0,3,0,7,5,10,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step77290 : Forces 13 101 10 [1,0,8,0,3,0,7,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step137460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137461⟩, True.intro⟩, step137462⟩, True.intro⟩, step137463⟩, True.intro⟩, True.intro⟩, step137464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36551 : Forces 13 101 9 [1,0,8,0,3,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step77285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77286⟩, True.intro⟩, step77287⟩, True.intro⟩, step77288⟩, True.intro⟩, True.intro⟩, step77289⟩, step77290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36552 : Forces 13 101 9 [1,0,0,8,3,0,7,5,0,0,4,2] [] Required := by
  refine priced 21 [(1,p 0x32c98940b49c89062883107962882),(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step36553 : Forces 13 101 9 [1,0,0,0,3,8,7,5,0,0,4,2] [] Required := by
  refine priced 100 [(3,p 0x32c98940c49c624c31252a9a24082),(1,p 0xca64a5025271a38e1882),(13,p 0x65325281638e1882),(1,p 0x55325281638a1082)] ?_
  decide +kernel

theorem step36554 : Forces 13 101 9 [1,0,0,0,3,0,7,5,8,0,4,2] [] Required := by
  refine priced 9997 [(625,p 0x326292314818a39324c5227962882),(208,p 0x326292314818a39324c51a5962882),(1250,p 0x38a1082)] ?_
  decide +kernel

theorem step36555 : Forces 13 101 9 [1,0,0,0,3,0,7,5,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step16393 : Forces 13 101 8 [1,0,0,0,3,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step36549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36550⟩, step36551⟩, step36552⟩, True.intro⟩, step36553⟩, True.intro⟩, True.intro⟩, step36554⟩, step36555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16394 : Forces 13 101 8 [1,0,0,0,3,0,0,5,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629055324c51a6962882)] ?_
  decide +kernel

end Pure13L101
