import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34501 : Forces 13 101 9 [1,0,3,0,5,0,0,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step133062 : Forces 13 101 11 [1,8,3,0,5,0,0,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step133063 : Forces 13 101 11 [1,8,3,10,5,0,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step376240 : Forces 13 101 14 [1,8,3,0,5,10,0,7,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step376241 : Forces 13 101 14 [1,8,3,13,5,10,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step417598 : Forces 13 101 15 [1,8,3,0,5,10,13,7,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step417599 : Forces 13 101 15 [1,8,3,14,5,10,13,7,0,0,4,2] [] Required := by
  refine collision 1 5 5 8 30 ?_
  decide +kernel

theorem step446496 : Forces 13 101 17 [1,8,3,0,5,10,13,7,14,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446497 : Forces 13 101 17 [1,8,3,16,5,10,13,7,14,0,4,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step446498 : Forces 13 101 17 [1,8,3,0,5,10,13,7,14,16,4,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step438266 : Forces 13 101 16 [1,8,3,0,5,10,13,7,14,0,4,2] [] Required := by
  refine splitGap ?_ step446496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417600 : Forces 13 101 15 [1,8,3,0,5,10,13,7,14,0,4,2] [] Required := by
  refine advance 4 6 ?_ step438266
  decide +kernel

theorem step417601 : Forces 13 101 15 [1,8,3,0,5,10,13,7,0,14,4,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step376242 : Forces 13 101 14 [1,8,3,0,5,10,13,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step417598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417600⟩, step417601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417602 : Forces 13 101 15 [1,8,3,0,5,10,0,7,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417603 : Forces 13 101 15 [1,8,3,14,5,10,0,7,13,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446499 : Forces 13 101 17 [1,8,3,0,5,10,14,7,13,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446500 : Forces 13 101 17 [1,8,3,16,5,10,14,7,13,0,4,2] [] Required := by
  refine collision 2 6 6 9 34 ?_
  decide +kernel

theorem step446501 : Forces 13 101 17 [1,8,3,0,5,10,14,7,13,16,4,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step438267 : Forces 13 101 16 [1,8,3,0,5,10,14,7,13,0,4,2] [] Required := by
  refine splitGap ?_ step446499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417604 : Forces 13 101 15 [1,8,3,0,5,10,14,7,13,0,4,2] [] Required := by
  refine advance 4 6 ?_ step438267
  decide +kernel

theorem step417605 : Forces 13 101 15 [1,8,3,0,5,10,0,7,13,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step376243 : Forces 13 101 14 [1,8,3,0,5,10,0,7,13,0,4,2] [] Required := by
  refine splitGap ?_ step417602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417603⟩, True.intro⟩, True.intro⟩, step417604⟩, True.intro⟩, True.intro⟩, step417605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376244 : Forces 13 101 14 [1,8,3,0,5,10,0,7,0,13,4,2] [] Required := by
  refine priced 2 [(1,p 0x4a521ce7122106),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step301577 : Forces 13 101 13 [1,8,3,0,5,10,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step376240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376241⟩, True.intro⟩, True.intro⟩, step376242⟩, True.intro⟩, step376243⟩, step376244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209331 : Forces 13 101 12 [1,8,3,0,5,10,0,7,0,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301577
  decide +kernel

theorem step133064 : Forces 13 101 11 [1,8,3,0,5,10,0,7,0,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209331
  decide +kernel

theorem step376245 : Forces 13 101 14 [1,8,3,0,5,0,10,7,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step376246 : Forces 13 101 14 [1,8,3,13,5,0,10,7,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step417606 : Forces 13 101 15 [1,8,3,0,5,13,10,7,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step417607 : Forces 13 101 15 [1,8,3,14,5,13,10,7,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step438268 : Forces 13 101 16 [1,8,3,0,5,13,10,7,14,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438269 : Forces 13 101 16 [1,8,3,15,5,13,10,7,14,0,4,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step438270 : Forces 13 101 16 [1,8,3,0,5,13,10,7,14,15,4,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step417608 : Forces 13 101 15 [1,8,3,0,5,13,10,7,14,0,4,2] [] Required := by
  refine splitGap ?_ step438268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417609 : Forces 13 101 15 [1,8,3,0,5,13,10,7,0,14,4,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step376247 : Forces 13 101 14 [1,8,3,0,5,13,10,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step417606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417608⟩, step417609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417610 : Forces 13 101 15 [1,8,3,0,5,0,10,7,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417611 : Forces 13 101 15 [1,8,3,14,5,0,10,7,13,0,4,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step438271 : Forces 13 101 16 [1,8,3,0,5,14,10,7,13,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438272 : Forces 13 101 16 [1,8,3,15,5,14,10,7,13,0,4,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step438273 : Forces 13 101 16 [1,8,3,0,5,14,10,7,13,15,4,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step417612 : Forces 13 101 15 [1,8,3,0,5,14,10,7,13,0,4,2] [] Required := by
  refine splitGap ?_ step438271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417613 : Forces 13 101 15 [1,8,3,0,5,0,10,7,13,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step376248 : Forces 13 101 14 [1,8,3,0,5,0,10,7,13,0,4,2] [] Required := by
  refine splitGap ?_ step417610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417611⟩, True.intro⟩, step417612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376249 : Forces 13 101 14 [1,8,3,0,5,0,10,7,0,13,4,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step301578 : Forces 13 101 13 [1,8,3,0,5,0,10,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step376245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376246⟩, True.intro⟩, step376247⟩, True.intro⟩, True.intro⟩, step376248⟩, step376249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209332 : Forces 13 101 12 [1,8,3,0,5,0,10,7,0,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301578
  decide +kernel

theorem step133065 : Forces 13 101 11 [1,8,3,0,5,0,10,7,0,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209332
  decide +kernel

theorem step376250 : Forces 13 101 14 [1,8,3,0,5,0,0,7,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step376251 : Forces 13 101 14 [1,8,3,13,5,0,0,7,10,0,4,2] [] Required := by
  refine priced 10003 [(556,p 0x32629231482699062863103186),(555,p 0x64c5249a2398a),(556,p 0xc52889e398a)] ?_
  decide +kernel

theorem step417614 : Forces 13 101 15 [1,8,3,0,5,13,0,7,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417615 : Forces 13 101 15 [1,8,3,14,5,13,0,7,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step438274 : Forces 13 101 16 [1,8,3,0,5,13,14,7,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438275 : Forces 13 101 16 [1,8,3,15,5,13,14,7,10,0,4,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step438276 : Forces 13 101 16 [1,8,3,0,5,13,14,7,10,15,4,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step417616 : Forces 13 101 15 [1,8,3,0,5,13,14,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step438274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417617 : Forces 13 101 15 [1,8,3,0,5,13,0,7,10,14,4,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step376252 : Forces 13 101 14 [1,8,3,0,5,13,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step417614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417615⟩, True.intro⟩, True.intro⟩, step417616⟩, True.intro⟩, True.intro⟩, step417617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417618 : Forces 13 101 15 [1,8,3,0,5,0,13,7,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417619 : Forces 13 101 15 [1,8,3,14,5,0,13,7,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step438277 : Forces 13 101 16 [1,8,3,0,5,14,13,7,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438278 : Forces 13 101 16 [1,8,3,15,5,14,13,7,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step438279 : Forces 13 101 16 [1,8,3,0,5,14,13,7,10,15,4,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step417620 : Forces 13 101 15 [1,8,3,0,5,14,13,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step438277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417621 : Forces 13 101 15 [1,8,3,0,5,0,13,7,10,14,4,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step376253 : Forces 13 101 14 [1,8,3,0,5,0,13,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step417618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417619⟩, True.intro⟩, step417620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376254 : Forces 13 101 14 [1,8,3,0,5,0,0,7,10,13,4,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step301579 : Forces 13 101 13 [1,8,3,0,5,0,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step376250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376251⟩, True.intro⟩, step376252⟩, step376253⟩, True.intro⟩, True.intro⟩, step376254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209333 : Forces 13 101 12 [1,8,3,0,5,0,0,7,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301579
  decide +kernel

theorem step133066 : Forces 13 101 11 [1,8,3,0,5,0,0,7,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209333
  decide +kernel

theorem step133067 : Forces 13 101 11 [1,8,3,0,5,0,0,7,0,10,4,2] [] Required := by
  refine priced 11 [(1,p 0xc98941344831468a41852082902),(2,p 0x1294913463142108)] ?_
  decide +kernel

theorem step73617 : Forces 13 101 10 [1,8,3,0,5,0,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step133062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133063⟩, True.intro⟩, step133064⟩, step133065⟩, True.intro⟩, step133066⟩, step133067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34502 : Forces 13 101 9 [1,8,3,0,5,0,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step73617
  decide +kernel

theorem step34503 : Forces 13 101 9 [1,0,3,8,5,0,0,7,0,0,4,2] [] Required := by
  refine priced 10002 [(175,p 0x32c989413448314398818c3162882),(878,p 0x32c989413448314318818c3162882),(175,p 0x329929413448314318818c3162882)] ?_
  decide +kernel

theorem step73618 : Forces 13 101 10 [1,0,3,0,5,8,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step73619 : Forces 13 101 10 [1,9,3,0,5,8,0,7,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step73620 : Forces 13 101 10 [1,0,3,9,5,8,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step133068 : Forces 13 101 11 [1,0,3,0,5,8,9,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step133069 : Forces 13 101 11 [1,10,3,0,5,8,9,7,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step133070 : Forces 13 101 11 [1,0,3,10,5,8,9,7,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step133071 : Forces 13 101 11 [1,0,3,0,5,8,9,7,10,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step133072 : Forces 13 101 11 [1,0,3,0,5,8,9,7,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step73621 : Forces 13 101 10 [1,0,3,0,5,8,9,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step133068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133069⟩, True.intro⟩, step133070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133071⟩, step133072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133073 : Forces 13 101 11 [1,0,3,0,5,8,0,7,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step133074 : Forces 13 101 11 [1,10,3,0,5,8,0,7,9,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step133075 : Forces 13 101 11 [1,0,3,10,5,8,0,7,9,0,4,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step209334 : Forces 13 101 12 [1,0,3,0,5,8,10,7,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step450929 : Forces 13 101 20 [1,11,3,0,5,8,10,7,9,0,4,2] [19] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450930 : Forces 13 101 20 [1,11,3,19,5,8,10,7,9,0,4,2] [] Required := by
  refine collision 0 4 5 9 34 ?_
  decide +kernel

theorem step450931 : Forces 13 101 20 [1,11,3,0,5,8,10,7,9,19,4,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step450654 : Forces 13 101 19 [1,11,3,0,5,8,10,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step450929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449834 : Forces 13 101 18 [1,11,3,0,5,8,10,7,9,0,4,2] [] Required := by
  refine advance 5 7 ?_ step450654
  decide +kernel

theorem step446502 : Forces 13 101 17 [1,11,3,0,5,8,10,7,9,0,4,2] [] Required := by
  refine advance 6 8 ?_ step449834
  decide +kernel

theorem step438280 : Forces 13 101 16 [1,11,3,0,5,8,10,7,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step446502
  decide +kernel

theorem step417622 : Forces 13 101 15 [1,11,3,0,5,8,10,7,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step438280
  decide +kernel

theorem step376255 : Forces 13 101 14 [1,11,3,0,5,8,10,7,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step417622
  decide +kernel

theorem step301580 : Forces 13 101 13 [1,11,3,0,5,8,10,7,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step376255
  decide +kernel

theorem step209335 : Forces 13 101 12 [1,11,3,0,5,8,10,7,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step301580
  decide +kernel

theorem step209336 : Forces 13 101 12 [1,0,3,11,5,8,10,7,9,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step209337 : Forces 13 101 12 [1,0,3,0,5,8,10,7,9,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step133076 : Forces 13 101 11 [1,0,3,0,5,8,10,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step209334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209335⟩, True.intro⟩, step209336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133077 : Forces 13 101 11 [1,0,3,0,5,8,0,7,9,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step73622 : Forces 13 101 10 [1,0,3,0,5,8,0,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step133073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133074⟩, True.intro⟩, step133075⟩, True.intro⟩, True.intro⟩, step133076⟩, True.intro⟩, True.intro⟩, step133077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73623 : Forces 13 101 10 [1,0,3,0,5,8,0,7,0,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step34504 : Forces 13 101 9 [1,0,3,0,5,8,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step73618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73619⟩, True.intro⟩, step73620⟩, True.intro⟩, True.intro⟩, step73621⟩, True.intro⟩, step73622⟩, step73623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73624 : Forces 13 101 10 [1,0,3,0,5,0,8,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step209338 : Forces 13 101 12 [1,9,3,0,5,0,8,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step209339 : Forces 13 101 12 [1,9,3,11,5,0,8,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step417623 : Forces 13 101 15 [1,9,3,0,5,11,8,7,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step417624 : Forces 13 101 15 [1,9,3,14,5,11,8,7,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step449835 : Forces 13 101 18 [1,9,3,0,5,11,8,7,14,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449836 : Forces 13 101 18 [1,9,3,17,5,11,8,7,14,0,4,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step449837 : Forces 13 101 18 [1,9,3,0,5,11,8,7,14,17,4,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step446503 : Forces 13 101 17 [1,9,3,0,5,11,8,7,14,0,4,2] [] Required := by
  refine splitGap ?_ step449835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438281 : Forces 13 101 16 [1,9,3,0,5,11,8,7,14,0,4,2] [] Required := by
  refine advance 4 6 ?_ step446503
  decide +kernel

theorem step417625 : Forces 13 101 15 [1,9,3,0,5,11,8,7,14,0,4,2] [] Required := by
  refine advance 6 8 ?_ step438281
  decide +kernel

theorem step417626 : Forces 13 101 15 [1,9,3,0,5,11,8,7,0,14,4,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step376256 : Forces 13 101 14 [1,9,3,0,5,11,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step417623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417625⟩, step417626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301581 : Forces 13 101 13 [1,9,3,0,5,11,8,7,0,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376256
  decide +kernel

theorem step209340 : Forces 13 101 12 [1,9,3,0,5,11,8,7,0,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301581
  decide +kernel

theorem step417627 : Forces 13 101 15 [1,9,3,0,5,0,8,7,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417628 : Forces 13 101 15 [1,9,3,14,5,0,8,7,11,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step446504 : Forces 13 101 17 [1,9,3,0,5,14,8,7,11,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446505 : Forces 13 101 17 [1,9,3,16,5,14,8,7,11,0,4,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step446506 : Forces 13 101 17 [1,9,3,0,5,14,8,7,11,16,4,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step438282 : Forces 13 101 16 [1,9,3,0,5,14,8,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step446504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417629 : Forces 13 101 15 [1,9,3,0,5,14,8,7,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step438282
  decide +kernel

theorem step417630 : Forces 13 101 15 [1,9,3,0,5,0,8,7,11,14,4,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step376257 : Forces 13 101 14 [1,9,3,0,5,0,8,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step417627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417628⟩, True.intro⟩, step417629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301582 : Forces 13 101 13 [1,9,3,0,5,0,8,7,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376257
  decide +kernel

theorem step209341 : Forces 13 101 12 [1,9,3,0,5,0,8,7,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301582
  decide +kernel

theorem step209342 : Forces 13 101 12 [1,9,3,0,5,0,8,7,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step133078 : Forces 13 101 11 [1,9,3,0,5,0,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step209338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209339⟩, True.intro⟩, step209340⟩, True.intro⟩, True.intro⟩, step209341⟩, step209342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73625 : Forces 13 101 10 [1,9,3,0,5,0,8,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133078
  decide +kernel

theorem step73626 : Forces 13 101 10 [1,0,3,9,5,0,8,7,0,0,4,2] [] Required := by
  refine priced 10003 [(391,p 0x1964c4a0624e44831439881cc3162882),(625,p 0x1964a4a04a4e448314398818c3162882),(234,p 0xca64a5018c60e1882),(234,p 0xaa64a5018c60e1882)] ?_
  decide +kernel

theorem step133079 : Forces 13 101 11 [1,0,3,0,5,9,8,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step133080 : Forces 13 101 11 [1,10,3,0,5,9,8,7,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step133081 : Forces 13 101 11 [1,0,3,10,5,9,8,7,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step133082 : Forces 13 101 11 [1,0,3,0,5,9,8,7,10,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step133083 : Forces 13 101 11 [1,0,3,0,5,9,8,7,0,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step73627 : Forces 13 101 10 [1,0,3,0,5,9,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step133079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133080⟩, True.intro⟩, step133081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133082⟩, step133083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133084 : Forces 13 101 11 [1,0,3,0,5,0,8,7,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step301583 : Forces 13 101 13 [1,10,3,0,5,0,8,7,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step301584 : Forces 13 101 13 [1,10,3,12,5,0,8,7,9,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step450655 : Forces 13 101 19 [1,10,3,0,5,12,8,7,9,0,4,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450656 : Forces 13 101 19 [1,10,3,18,5,12,8,7,9,0,4,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step450657 : Forces 13 101 19 [1,10,3,0,5,12,8,7,9,18,4,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step449838 : Forces 13 101 18 [1,10,3,0,5,12,8,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step450655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446507 : Forces 13 101 17 [1,10,3,0,5,12,8,7,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step449838
  decide +kernel

theorem step438283 : Forces 13 101 16 [1,10,3,0,5,12,8,7,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step446507
  decide +kernel

theorem step417631 : Forces 13 101 15 [1,10,3,0,5,12,8,7,9,0,4,2] [] Required := by
  refine advance 6 8 ?_ step438283
  decide +kernel

theorem step376258 : Forces 13 101 14 [1,10,3,0,5,12,8,7,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step417631
  decide +kernel

theorem step301585 : Forces 13 101 13 [1,10,3,0,5,12,8,7,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step376258
  decide +kernel

theorem step301586 : Forces 13 101 13 [1,10,3,0,5,0,8,7,9,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step209343 : Forces 13 101 12 [1,10,3,0,5,0,8,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step301583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301584⟩, True.intro⟩, step301585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133085 : Forces 13 101 11 [1,10,3,0,5,0,8,7,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209343
  decide +kernel

theorem step133086 : Forces 13 101 11 [1,0,3,10,5,0,8,7,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step133087 : Forces 13 101 11 [1,0,3,0,5,10,8,7,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step133088 : Forces 13 101 11 [1,0,3,0,5,0,8,7,9,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step73628 : Forces 13 101 10 [1,0,3,0,5,0,8,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step133084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133085⟩, True.intro⟩, step133086⟩, True.intro⟩, step133087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73629 : Forces 13 101 10 [1,0,3,0,5,0,8,7,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step34505 : Forces 13 101 9 [1,0,3,0,5,0,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step73624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73625⟩, True.intro⟩, step73626⟩, True.intro⟩, step73627⟩, True.intro⟩, True.intro⟩, step73628⟩, step73629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73630 : Forces 13 101 10 [1,0,3,0,5,0,0,7,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step209344 : Forces 13 101 12 [1,9,3,0,5,0,0,7,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step209345 : Forces 13 101 12 [1,9,3,11,5,0,0,7,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step417632 : Forces 13 101 15 [1,9,3,0,5,11,0,7,8,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417633 : Forces 13 101 15 [1,9,3,14,5,11,0,7,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step449839 : Forces 13 101 18 [1,9,3,0,5,11,14,7,8,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449840 : Forces 13 101 18 [1,9,3,17,5,11,14,7,8,0,4,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step449841 : Forces 13 101 18 [1,9,3,0,5,11,14,7,8,17,4,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step446508 : Forces 13 101 17 [1,9,3,0,5,11,14,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step449839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438284 : Forces 13 101 16 [1,9,3,0,5,11,14,7,8,0,4,2] [] Required := by
  refine advance 4 6 ?_ step446508
  decide +kernel

theorem step417634 : Forces 13 101 15 [1,9,3,0,5,11,14,7,8,0,4,2] [] Required := by
  refine advance 7 9 ?_ step438284
  decide +kernel

theorem step417635 : Forces 13 101 15 [1,9,3,0,5,11,0,7,8,14,4,2] [] Required := by
  refine priced 10 [(1,p 0x992730839468c41852082902),(2,p 0x39ce)] ?_
  decide +kernel

theorem step376259 : Forces 13 101 14 [1,9,3,0,5,11,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step417632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417633⟩, True.intro⟩, True.intro⟩, step417634⟩, True.intro⟩, True.intro⟩, step417635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301587 : Forces 13 101 13 [1,9,3,0,5,11,0,7,8,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376259
  decide +kernel

theorem step209346 : Forces 13 101 12 [1,9,3,0,5,11,0,7,8,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301587
  decide +kernel

theorem step417636 : Forces 13 101 15 [1,9,3,0,5,0,11,7,8,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417637 : Forces 13 101 15 [1,9,3,14,5,0,11,7,8,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step446509 : Forces 13 101 17 [1,9,3,0,5,14,11,7,8,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446510 : Forces 13 101 17 [1,9,3,16,5,14,11,7,8,0,4,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step446511 : Forces 13 101 17 [1,9,3,0,5,14,11,7,8,16,4,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step438285 : Forces 13 101 16 [1,9,3,0,5,14,11,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step446509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417638 : Forces 13 101 15 [1,9,3,0,5,14,11,7,8,0,4,2] [] Required := by
  refine advance 7 9 ?_ step438285
  decide +kernel

theorem step417639 : Forces 13 101 15 [1,9,3,0,5,0,11,7,8,14,4,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step376260 : Forces 13 101 14 [1,9,3,0,5,0,11,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step417636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417637⟩, True.intro⟩, step417638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301588 : Forces 13 101 13 [1,9,3,0,5,0,11,7,8,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376260
  decide +kernel

theorem step209347 : Forces 13 101 12 [1,9,3,0,5,0,11,7,8,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301588
  decide +kernel

theorem step209348 : Forces 13 101 12 [1,9,3,0,5,0,0,7,8,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step133089 : Forces 13 101 11 [1,9,3,0,5,0,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step209344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209345⟩, True.intro⟩, step209346⟩, step209347⟩, True.intro⟩, True.intro⟩, step209348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73631 : Forces 13 101 10 [1,9,3,0,5,0,0,7,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133089
  decide +kernel

theorem step73632 : Forces 13 101 10 [1,0,3,9,5,0,0,7,8,0,4,2] [] Required := by
  refine priced 10001 [(164,p 0x19314918a4134c8314398818c31a3082),(869,p 0xc98a48c5209a6418a1cc4162882),(70,p 0x64c52452904cf18c5162882),(212,p 0x529420e70e1882)] ?_
  decide +kernel

theorem step133090 : Forces 13 101 11 [1,0,3,0,5,9,0,7,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step133091 : Forces 13 101 11 [1,10,3,0,5,9,0,7,8,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step133092 : Forces 13 101 11 [1,0,3,10,5,9,0,7,8,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step209349 : Forces 13 101 12 [1,0,3,0,5,9,10,7,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209350 : Forces 13 101 12 [1,11,3,0,5,9,10,7,8,0,4,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step209351 : Forces 13 101 12 [1,0,3,11,5,9,10,7,8,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step209352 : Forces 13 101 12 [1,0,3,0,5,9,10,7,8,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step133093 : Forces 13 101 11 [1,0,3,0,5,9,10,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step209349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209350⟩, True.intro⟩, step209351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133094 : Forces 13 101 11 [1,0,3,0,5,9,0,7,8,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step73633 : Forces 13 101 10 [1,0,3,0,5,9,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step133090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133091⟩, True.intro⟩, step133092⟩, True.intro⟩, True.intro⟩, step133093⟩, True.intro⟩, True.intro⟩, step133094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133095 : Forces 13 101 11 [1,0,3,0,5,0,9,7,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step301589 : Forces 13 101 13 [1,10,3,0,5,0,9,7,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step301590 : Forces 13 101 13 [1,10,3,12,5,0,9,7,8,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step450658 : Forces 13 101 19 [1,10,3,0,5,12,9,7,8,0,4,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450659 : Forces 13 101 19 [1,10,3,18,5,12,9,7,8,0,4,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step450660 : Forces 13 101 19 [1,10,3,0,5,12,9,7,8,18,4,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step449842 : Forces 13 101 18 [1,10,3,0,5,12,9,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step450658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446512 : Forces 13 101 17 [1,10,3,0,5,12,9,7,8,0,4,2] [] Required := by
  refine advance 4 6 ?_ step449842
  decide +kernel

theorem step438286 : Forces 13 101 16 [1,10,3,0,5,12,9,7,8,0,4,2] [] Required := by
  refine advance 6 8 ?_ step446512
  decide +kernel

theorem step417640 : Forces 13 101 15 [1,10,3,0,5,12,9,7,8,0,4,2] [] Required := by
  refine advance 7 9 ?_ step438286
  decide +kernel

theorem step376261 : Forces 13 101 14 [1,10,3,0,5,12,9,7,8,0,4,2] [] Required := by
  refine advance 0 3 ?_ step417640
  decide +kernel

theorem step301591 : Forces 13 101 13 [1,10,3,0,5,12,9,7,8,0,4,2] [] Required := by
  refine advance 1 3 ?_ step376261
  decide +kernel

theorem step301592 : Forces 13 101 13 [1,10,3,0,5,0,9,7,8,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step209353 : Forces 13 101 12 [1,10,3,0,5,0,9,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step301589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301590⟩, True.intro⟩, step301591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133096 : Forces 13 101 11 [1,10,3,0,5,0,9,7,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209353
  decide +kernel

theorem step133097 : Forces 13 101 11 [1,0,3,10,5,0,9,7,8,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step133098 : Forces 13 101 11 [1,0,3,0,5,10,9,7,8,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step133099 : Forces 13 101 11 [1,0,3,0,5,0,9,7,8,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step73634 : Forces 13 101 10 [1,0,3,0,5,0,9,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step133095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133096⟩, True.intro⟩, step133097⟩, True.intro⟩, step133098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73635 : Forces 13 101 10 [1,0,3,0,5,0,0,7,8,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step34506 : Forces 13 101 9 [1,0,3,0,5,0,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step73630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73631⟩, True.intro⟩, step73632⟩, True.intro⟩, step73633⟩, step73634⟩, True.intro⟩, True.intro⟩, step73635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73636 : Forces 13 101 10 [1,0,3,0,5,0,0,7,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step73637 : Forces 13 101 10 [1,9,3,0,5,0,0,7,0,8,4,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step73638 : Forces 13 101 10 [1,0,3,9,5,0,0,7,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step73639 : Forces 13 101 10 [1,0,3,0,5,9,0,7,0,8,4,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step133100 : Forces 13 101 11 [1,0,3,0,5,0,9,7,0,8,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step133101 : Forces 13 101 11 [1,10,3,0,5,0,9,7,0,8,4,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step133102 : Forces 13 101 11 [1,0,3,10,5,0,9,7,0,8,4,2] [] Required := by
  refine priced 10000 [(48,p 0x64c4a05a4e549314418820c31a3082),(104,p 0x64c4a05a4e54931439881cc31a3082),(48,p 0x64c4a05a4e54831439881cc31a3082),(19,p 0x64c4a05a4e44831439881cc3162882),(200,p 0x64c4a05a4e448314318818c3162882),(200,p 0x64c4a0524e448314318818c3162882),(19,p 0x64b4a0524e448314318818c3162882),(19,p 0x192d2822398a18c4162882),(57,p 0xc9694111cc5122082),(38,p 0xc9494111cc5122082),(19,p 0xa94941118c5122082),(915,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step209354 : Forces 13 101 12 [1,0,3,0,5,10,9,7,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step209355 : Forces 13 101 12 [1,11,3,0,5,10,9,7,0,8,4,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step209356 : Forces 13 101 12 [1,0,3,11,5,10,9,7,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step209357 : Forces 13 101 12 [1,0,3,0,5,10,9,7,11,8,4,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step133103 : Forces 13 101 11 [1,0,3,0,5,10,9,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step209354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209355⟩, True.intro⟩, step209356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133104 : Forces 13 101 11 [1,0,3,0,5,0,9,7,10,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step73640 : Forces 13 101 10 [1,0,3,0,5,0,9,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step133100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133101⟩, True.intro⟩, step133102⟩, True.intro⟩, step133103⟩, True.intro⟩, True.intro⟩, step133104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73641 : Forces 13 101 10 [1,0,3,0,5,0,0,7,9,8,4,2] [] Required := by
  refine priced 10000 [(48,p 0x2ea92629120831a3082),(104,p 0x2ea92628f1c831a3082),(48,p 0x2ea90628f1c831a3082),(19,p 0x2e890628f1c83162882),(200,p 0x2e890628d1883162882),(219,p 0x2a890628d1883162882),(19,p 0x2288e628d1483162882),(95,p 0x2288e628b1483122082),(19,p 0x2288c628b1483122082),(915,p 0x2278c628910830e1882)] ?_
  decide +kernel

theorem step34507 : Forces 13 101 9 [1,0,3,0,5,0,0,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step73636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73637⟩, True.intro⟩, step73638⟩, True.intro⟩, step73639⟩, step73640⟩, True.intro⟩, step73641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15425 : Forces 13 101 8 [1,0,3,0,5,0,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step34501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34502⟩, True.intro⟩, step34503⟩, True.intro⟩, step34504⟩, step34505⟩, True.intro⟩, step34506⟩, step34507⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
