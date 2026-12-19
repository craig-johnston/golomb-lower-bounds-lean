import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34606 : Forces 13 101 9 [1,0,3,0,7,0,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step133382 : Forces 13 101 11 [1,8,3,0,7,0,0,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step133383 : Forces 13 101 11 [1,8,3,10,7,0,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step376325 : Forces 13 101 14 [1,8,3,0,7,10,0,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step376326 : Forces 13 101 14 [1,8,3,13,7,10,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step417760 : Forces 13 101 15 [1,8,3,0,7,10,13,5,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step417761 : Forces 13 101 15 [1,8,3,14,7,10,13,5,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step438372 : Forces 13 101 16 [1,8,3,0,7,10,13,5,14,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438373 : Forces 13 101 16 [1,8,3,15,7,10,13,5,14,0,4,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step438374 : Forces 13 101 16 [1,8,3,0,7,10,13,5,14,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step417762 : Forces 13 101 15 [1,8,3,0,7,10,13,5,14,0,4,2] [] Required := by
  refine splitGap ?_ step438372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417763 : Forces 13 101 15 [1,8,3,0,7,10,13,5,0,14,4,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step376327 : Forces 13 101 14 [1,8,3,0,7,10,13,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step417760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417762⟩, step417763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417764 : Forces 13 101 15 [1,8,3,0,7,10,0,5,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417765 : Forces 13 101 15 [1,8,3,14,7,10,0,5,13,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step438375 : Forces 13 101 16 [1,8,3,0,7,10,14,5,13,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438376 : Forces 13 101 16 [1,8,3,15,7,10,14,5,13,0,4,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step438377 : Forces 13 101 16 [1,8,3,0,7,10,14,5,13,15,4,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step417766 : Forces 13 101 15 [1,8,3,0,7,10,14,5,13,0,4,2] [] Required := by
  refine splitGap ?_ step438375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417767 : Forces 13 101 15 [1,8,3,0,7,10,0,5,13,14,4,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step376328 : Forces 13 101 14 [1,8,3,0,7,10,0,5,13,0,4,2] [] Required := by
  refine splitGap ?_ step417764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417765⟩, True.intro⟩, True.intro⟩, step417766⟩, True.intro⟩, True.intro⟩, step417767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376329 : Forces 13 101 14 [1,8,3,0,7,10,0,5,0,13,4,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step301636 : Forces 13 101 13 [1,8,3,0,7,10,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step376325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376326⟩, True.intro⟩, True.intro⟩, step376327⟩, True.intro⟩, step376328⟩, step376329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209469 : Forces 13 101 12 [1,8,3,0,7,10,0,5,0,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301636
  decide +kernel

theorem step133384 : Forces 13 101 11 [1,8,3,0,7,10,0,5,0,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209469
  decide +kernel

theorem step376330 : Forces 13 101 14 [1,8,3,0,7,0,10,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step376331 : Forces 13 101 14 [1,8,3,13,7,0,10,5,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step417768 : Forces 13 101 15 [1,8,3,0,7,13,10,5,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step417769 : Forces 13 101 15 [1,8,3,14,7,13,10,5,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a04a4e),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step446566 : Forces 13 101 17 [1,8,3,0,7,13,10,5,14,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446567 : Forces 13 101 17 [1,8,3,16,7,13,10,5,14,0,4,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step446568 : Forces 13 101 17 [1,8,3,0,7,13,10,5,14,16,4,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step438378 : Forces 13 101 16 [1,8,3,0,7,13,10,5,14,0,4,2] [] Required := by
  refine splitGap ?_ step446566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417770 : Forces 13 101 15 [1,8,3,0,7,13,10,5,14,0,4,2] [] Required := by
  refine advance 6 8 ?_ step438378
  decide +kernel

theorem step417771 : Forces 13 101 15 [1,8,3,0,7,13,10,5,0,14,4,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step376332 : Forces 13 101 14 [1,8,3,0,7,13,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step417768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417770⟩, step417771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417772 : Forces 13 101 15 [1,8,3,0,7,0,10,5,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417773 : Forces 13 101 15 [1,8,3,14,7,0,10,5,13,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step446569 : Forces 13 101 17 [1,8,3,0,7,14,10,5,13,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446570 : Forces 13 101 17 [1,8,3,16,7,14,10,5,13,0,4,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step446571 : Forces 13 101 17 [1,8,3,0,7,14,10,5,13,16,4,2] [] Required := by
  refine collision 5 8 8 10 29 ?_
  decide +kernel

theorem step438379 : Forces 13 101 16 [1,8,3,0,7,14,10,5,13,0,4,2] [] Required := by
  refine splitGap ?_ step446569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417774 : Forces 13 101 15 [1,8,3,0,7,14,10,5,13,0,4,2] [] Required := by
  refine advance 6 8 ?_ step438379
  decide +kernel

theorem step417775 : Forces 13 101 15 [1,8,3,0,7,0,10,5,13,14,4,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step376333 : Forces 13 101 14 [1,8,3,0,7,0,10,5,13,0,4,2] [] Required := by
  refine splitGap ?_ step417772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417773⟩, True.intro⟩, step417774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376334 : Forces 13 101 14 [1,8,3,0,7,0,10,5,0,13,4,2] [] Required := by
  refine priced 2 [(1,p 0x992940d18c5122106)] ?_
  decide +kernel

theorem step301637 : Forces 13 101 13 [1,8,3,0,7,0,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step376330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376331⟩, True.intro⟩, step376332⟩, True.intro⟩, True.intro⟩, step376333⟩, step376334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209470 : Forces 13 101 12 [1,8,3,0,7,0,10,5,0,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301637
  decide +kernel

theorem step133385 : Forces 13 101 11 [1,8,3,0,7,0,10,5,0,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209470
  decide +kernel

theorem step376335 : Forces 13 101 14 [1,8,3,0,7,0,0,5,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step376336 : Forces 13 101 14 [1,8,3,13,7,0,0,5,10,0,4,2] [] Required := by
  refine priced 3 [(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step417776 : Forces 13 101 15 [1,8,3,0,7,13,0,5,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417777 : Forces 13 101 15 [1,8,3,14,7,13,0,5,10,0,4,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step446572 : Forces 13 101 17 [1,8,3,0,7,13,14,5,10,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446573 : Forces 13 101 17 [1,8,3,16,7,13,14,5,10,0,4,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step446574 : Forces 13 101 17 [1,8,3,0,7,13,14,5,10,16,4,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step438380 : Forces 13 101 16 [1,8,3,0,7,13,14,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step446572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417778 : Forces 13 101 15 [1,8,3,0,7,13,14,5,10,0,4,2] [] Required := by
  refine advance 7 9 ?_ step438380
  decide +kernel

theorem step417779 : Forces 13 101 15 [1,8,3,0,7,13,0,5,10,14,4,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step376337 : Forces 13 101 14 [1,8,3,0,7,13,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step417776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417777⟩, True.intro⟩, True.intro⟩, step417778⟩, True.intro⟩, True.intro⟩, step417779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417780 : Forces 13 101 15 [1,8,3,0,7,0,13,5,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417781 : Forces 13 101 15 [1,8,3,14,7,0,13,5,10,0,4,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step446575 : Forces 13 101 17 [1,8,3,0,7,14,13,5,10,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446576 : Forces 13 101 17 [1,8,3,16,7,14,13,5,10,0,4,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step446577 : Forces 13 101 17 [1,8,3,0,7,14,13,5,10,16,4,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step438381 : Forces 13 101 16 [1,8,3,0,7,14,13,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step446575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417782 : Forces 13 101 15 [1,8,3,0,7,14,13,5,10,0,4,2] [] Required := by
  refine advance 7 9 ?_ step438381
  decide +kernel

theorem step417783 : Forces 13 101 15 [1,8,3,0,7,0,13,5,10,14,4,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step376338 : Forces 13 101 14 [1,8,3,0,7,0,13,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step417780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417781⟩, True.intro⟩, step417782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376339 : Forces 13 101 14 [1,8,3,0,7,0,0,5,10,13,4,2] [] Required := by
  refine priced 10 [(1,p 0x1344831468c41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step301638 : Forces 13 101 13 [1,8,3,0,7,0,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step376335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376336⟩, True.intro⟩, step376337⟩, step376338⟩, True.intro⟩, True.intro⟩, step376339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209471 : Forces 13 101 12 [1,8,3,0,7,0,0,5,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301638
  decide +kernel

theorem step133386 : Forces 13 101 11 [1,8,3,0,7,0,0,5,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209471
  decide +kernel

theorem step133387 : Forces 13 101 11 [1,8,3,0,7,0,0,5,0,10,4,2] [] Required := by
  refine priced 11 [(1,p 0xc98941344831468a41852082902),(2,p 0x1294913463142108)] ?_
  decide +kernel

theorem step73874 : Forces 13 101 10 [1,8,3,0,7,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step133382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133383⟩, True.intro⟩, step133384⟩, step133385⟩, True.intro⟩, step133386⟩, step133387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34607 : Forces 13 101 9 [1,8,3,0,7,0,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step73874
  decide +kernel

theorem step34608 : Forces 13 101 9 [1,0,3,8,7,0,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(385,p 0x32c9894154c8314418820c3162882),(384,p 0x32c989413447314318818c3162882),(385,p 0xcaa4a504cf18c5122082),(384,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step73875 : Forces 13 101 10 [1,0,3,0,7,8,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step209472 : Forces 13 101 12 [1,9,3,0,7,8,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step209473 : Forces 13 101 12 [1,9,3,11,7,8,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step417784 : Forces 13 101 15 [1,9,3,0,7,8,11,5,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step417785 : Forces 13 101 15 [1,9,3,14,7,8,11,5,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 24 ?_
  decide +kernel

theorem step417786 : Forces 13 101 15 [1,9,3,0,7,8,11,5,14,0,4,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step417787 : Forces 13 101 15 [1,9,3,0,7,8,11,5,0,14,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x132528122106),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step376340 : Forces 13 101 14 [1,9,3,0,7,8,11,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step417784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417786⟩, step417787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301639 : Forces 13 101 13 [1,9,3,0,7,8,11,5,0,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376340
  decide +kernel

theorem step209474 : Forces 13 101 12 [1,9,3,0,7,8,11,5,0,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301639
  decide +kernel

theorem step417788 : Forces 13 101 15 [1,9,3,0,7,8,0,5,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417789 : Forces 13 101 15 [1,9,3,14,7,8,0,5,11,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step449878 : Forces 13 101 18 [1,9,3,0,7,8,14,5,11,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449879 : Forces 13 101 18 [1,9,3,17,7,8,14,5,11,0,4,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step449880 : Forces 13 101 18 [1,9,3,0,7,8,14,5,11,17,4,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step446578 : Forces 13 101 17 [1,9,3,0,7,8,14,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step449878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438382 : Forces 13 101 16 [1,9,3,0,7,8,14,5,11,0,4,2] [] Required := by
  refine advance 7 9 ?_ step446578
  decide +kernel

theorem step417790 : Forces 13 101 15 [1,9,3,0,7,8,14,5,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step438382
  decide +kernel

theorem step449881 : Forces 13 101 18 [1,9,3,0,7,8,0,5,11,14,4,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449882 : Forces 13 101 18 [1,9,3,17,7,8,0,5,11,14,4,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step449883 : Forces 13 101 18 [1,9,3,0,7,8,17,5,11,14,4,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step446579 : Forces 13 101 17 [1,9,3,0,7,8,0,5,11,14,4,2] [] Required := by
  refine splitGap ?_ step449881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449882⟩, True.intro⟩, True.intro⟩, step449883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438383 : Forces 13 101 16 [1,9,3,0,7,8,0,5,11,14,4,2] [] Required := by
  refine advance 7 9 ?_ step446579
  decide +kernel

theorem step417791 : Forces 13 101 15 [1,9,3,0,7,8,0,5,11,14,4,2] [] Required := by
  refine advance 4 6 ?_ step438383
  decide +kernel

theorem step376341 : Forces 13 101 14 [1,9,3,0,7,8,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step417788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417789⟩, True.intro⟩, True.intro⟩, step417790⟩, True.intro⟩, True.intro⟩, step417791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301640 : Forces 13 101 13 [1,9,3,0,7,8,0,5,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376341
  decide +kernel

theorem step209475 : Forces 13 101 12 [1,9,3,0,7,8,0,5,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301640
  decide +kernel

theorem step209476 : Forces 13 101 12 [1,9,3,0,7,8,0,5,0,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step133388 : Forces 13 101 11 [1,9,3,0,7,8,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step209472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209473⟩, True.intro⟩, True.intro⟩, step209474⟩, True.intro⟩, step209475⟩, step209476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73876 : Forces 13 101 10 [1,9,3,0,7,8,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133388
  decide +kernel

theorem step73877 : Forces 13 101 10 [1,0,3,9,7,8,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step133389 : Forces 13 101 11 [1,0,3,0,7,8,9,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step133390 : Forces 13 101 11 [1,10,3,0,7,8,9,5,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step133391 : Forces 13 101 11 [1,0,3,10,7,8,9,5,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step133392 : Forces 13 101 11 [1,0,3,0,7,8,9,5,10,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step133393 : Forces 13 101 11 [1,0,3,0,7,8,9,5,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step73878 : Forces 13 101 10 [1,0,3,0,7,8,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step133389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133390⟩, True.intro⟩, step133391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133392⟩, step133393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133394 : Forces 13 101 11 [1,0,3,0,7,8,0,5,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step133395 : Forces 13 101 11 [1,10,3,0,7,8,0,5,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step133396 : Forces 13 101 11 [1,0,3,10,7,8,0,5,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step133397 : Forces 13 101 11 [1,0,3,0,7,8,10,5,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step133398 : Forces 13 101 11 [1,0,3,0,7,8,0,5,9,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step73879 : Forces 13 101 10 [1,0,3,0,7,8,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step133394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133395⟩, True.intro⟩, step133396⟩, True.intro⟩, True.intro⟩, step133397⟩, True.intro⟩, True.intro⟩, step133398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73880 : Forces 13 101 10 [1,0,3,0,7,8,0,5,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step34609 : Forces 13 101 9 [1,0,3,0,7,8,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step73875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73876⟩, True.intro⟩, step73877⟩, True.intro⟩, True.intro⟩, step73878⟩, True.intro⟩, step73879⟩, step73880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73881 : Forces 13 101 10 [1,0,3,0,7,0,8,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step73882 : Forces 13 101 10 [1,9,3,0,7,0,8,5,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step73883 : Forces 13 101 10 [1,0,3,9,7,0,8,5,0,0,4,2] [] Required := by
  refine priced 10003 [(391,p 0x1964c4a0624e44831439881cc3162882),(625,p 0x1964a4a04a4e448314398818c3162882),(234,p 0xca64a5018c60e1882),(234,p 0xaa64a5018c60e1882)] ?_
  decide +kernel

theorem step133399 : Forces 13 101 11 [1,0,3,0,7,9,8,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step133400 : Forces 13 101 11 [1,10,3,0,7,9,8,5,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step133401 : Forces 13 101 11 [1,0,3,10,7,9,8,5,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step133402 : Forces 13 101 11 [1,0,3,0,7,9,8,5,10,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x326292314814a38f1883162882),(1,p 0x18a50b10830e1882),(1,p 0x18a50910830e1882)] ?_
  decide +kernel

theorem step133403 : Forces 13 101 11 [1,0,3,0,7,9,8,5,0,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step73884 : Forces 13 101 10 [1,0,3,0,7,9,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step133399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133400⟩, True.intro⟩, step133401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133402⟩, step133403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133404 : Forces 13 101 11 [1,0,3,0,7,0,8,5,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step133405 : Forces 13 101 11 [1,10,3,0,7,0,8,5,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step133406 : Forces 13 101 11 [1,0,3,10,7,0,8,5,9,0,4,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step133407 : Forces 13 101 11 [1,0,3,0,7,10,8,5,9,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a38f1c83162882),(834,p 0xe1882)] ?_
  decide +kernel

theorem step133408 : Forces 13 101 11 [1,0,3,0,7,0,8,5,9,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step73885 : Forces 13 101 10 [1,0,3,0,7,0,8,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step133404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133405⟩, True.intro⟩, step133406⟩, True.intro⟩, step133407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73886 : Forces 13 101 10 [1,0,3,0,7,0,8,5,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step34610 : Forces 13 101 9 [1,0,3,0,7,0,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step73881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73882⟩, True.intro⟩, step73883⟩, True.intro⟩, step73884⟩, True.intro⟩, True.intro⟩, step73885⟩, step73886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73887 : Forces 13 101 10 [1,0,3,0,7,0,0,5,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step73888 : Forces 13 101 10 [1,9,3,0,7,0,0,5,8,0,4,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step73889 : Forces 13 101 10 [1,0,3,9,7,0,0,5,8,0,4,2] [] Required := by
  refine priced 10001 [(164,p 0x19314918a4134c8314398818c31a3082),(869,p 0xc98a48c5209a6418a1cc4162882),(70,p 0x64c52452904cf18c5162882),(212,p 0x529420e70e1882)] ?_
  decide +kernel

theorem step133409 : Forces 13 101 11 [1,0,3,0,7,9,0,5,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step133410 : Forces 13 101 11 [1,10,3,0,7,9,0,5,8,0,4,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step133411 : Forces 13 101 11 [1,0,3,10,7,9,0,5,8,0,4,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step133412 : Forces 13 101 11 [1,0,3,0,7,9,10,5,8,0,4,2] [] Required := by
  refine priced 10003 [(789,p 0x19314918a40d1883162882),(264,p 0x19314918a40d1883122082),(526,p 0x294a0e1882)] ?_
  decide +kernel

theorem step133413 : Forces 13 101 11 [1,0,3,0,7,9,0,5,8,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step73890 : Forces 13 101 10 [1,0,3,0,7,9,0,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step133409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133410⟩, True.intro⟩, step133411⟩, True.intro⟩, True.intro⟩, step133412⟩, True.intro⟩, True.intro⟩, step133413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73891 : Forces 13 101 10 [1,0,3,0,7,0,9,5,8,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628d1883162882),(1,p 0x19314918a40a51c990628d1883162882),(1,p 0x18c60e1882)] ?_
  decide +kernel

theorem step73892 : Forces 13 101 10 [1,0,3,0,7,0,0,5,8,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step34611 : Forces 13 101 9 [1,0,3,0,7,0,0,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step73887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73888⟩, True.intro⟩, step73889⟩, True.intro⟩, step73890⟩, step73891⟩, True.intro⟩, True.intro⟩, step73892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73893 : Forces 13 101 10 [1,0,3,0,7,0,0,5,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step73894 : Forces 13 101 10 [1,9,3,0,7,0,0,5,0,8,4,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step73895 : Forces 13 101 10 [1,0,3,9,7,0,0,5,0,8,4,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step133414 : Forces 13 101 11 [1,0,3,0,7,9,0,5,0,8,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step133415 : Forces 13 101 11 [1,10,3,0,7,9,0,5,0,8,4,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step133416 : Forces 13 101 11 [1,0,3,10,7,9,0,5,0,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step209477 : Forces 13 101 12 [1,0,3,0,7,9,10,5,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step209478 : Forces 13 101 12 [1,11,3,0,7,9,10,5,0,8,4,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step209479 : Forces 13 101 12 [1,0,3,11,7,9,10,5,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step209480 : Forces 13 101 12 [1,0,3,0,7,9,10,5,11,8,4,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step133417 : Forces 13 101 11 [1,0,3,0,7,9,10,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step209477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209478⟩, True.intro⟩, step209479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133418 : Forces 13 101 11 [1,0,3,0,7,9,0,5,10,8,4,2] [] Required := by
  refine priced 10000 [(366,p 0x1324e610728d1883122082),(975,p 0x111ce60e728d14830e1882),(732,p 0x111ce60e728b10830e1882),(244,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73896 : Forces 13 101 10 [1,0,3,0,7,9,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step133414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133415⟩, True.intro⟩, step133416⟩, True.intro⟩, True.intro⟩, step133417⟩, True.intro⟩, step133418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73897 : Forces 13 101 10 [1,0,3,0,7,0,9,5,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step73898 : Forces 13 101 10 [1,0,3,0,7,0,0,5,9,8,4,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step34612 : Forces 13 101 9 [1,0,3,0,7,0,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step73893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73894⟩, True.intro⟩, step73895⟩, True.intro⟩, step73896⟩, step73897⟩, True.intro⟩, step73898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15447 : Forces 13 101 8 [1,0,3,0,7,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step34606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34607⟩, True.intro⟩, step34608⟩, True.intro⟩, step34609⟩, step34610⟩, True.intro⟩, step34611⟩, step34612⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
