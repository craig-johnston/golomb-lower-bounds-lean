import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38145 : Forces 13 101 9 [1,5,7,0,4,0,3,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step38146 : Forces 13 101 9 [1,5,7,8,4,0,3,0,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step38147 : Forces 13 101 9 [1,5,7,0,4,8,3,0,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step80001 : Forces 13 101 10 [1,5,7,0,4,0,3,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step80002 : Forces 13 101 10 [1,5,7,9,4,0,3,8,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step80003 : Forces 13 101 10 [1,5,7,0,4,9,3,8,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step80004 : Forces 13 101 10 [1,5,7,0,4,0,3,8,9,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48a520528e4c931478a41852082902),(2,p 0x325294)] ?_
  decide +kernel

theorem step140596 : Forces 13 101 11 [1,5,7,0,4,0,3,8,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step140597 : Forces 13 101 11 [1,5,7,10,4,0,3,8,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step140598 : Forces 13 101 11 [1,5,7,0,4,10,3,8,0,9,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step140599 : Forces 13 101 11 [1,5,7,0,4,0,3,8,10,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a862d244731458a41842082102),(1,p 0xc98b5111cc5162906)] ?_
  decide +kernel

theorem step140600 : Forces 13 101 11 [1,5,7,0,4,0,3,8,0,9,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step80005 : Forces 13 101 10 [1,5,7,0,4,0,3,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step140596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140597⟩, True.intro⟩, step140598⟩, True.intro⟩, True.intro⟩, step140599⟩, True.intro⟩, step140600⟩, True.intro⟩
  decide +kernel

theorem step80006 : Forces 13 101 10 [1,5,7,0,4,0,3,8,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38148 : Forces 13 101 9 [1,5,7,0,4,0,3,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step80001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80002⟩, True.intro⟩, step80003⟩, True.intro⟩, True.intro⟩, step80004⟩, step80005⟩, step80006⟩, True.intro⟩
  decide +kernel

theorem step80007 : Forces 13 101 10 [1,5,7,0,4,0,3,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step80008 : Forces 13 101 10 [1,5,7,9,4,0,3,0,8,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step80009 : Forces 13 101 10 [1,5,7,0,4,9,3,0,8,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step80010 : Forces 13 101 10 [1,5,7,0,4,0,3,9,8,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step140601 : Forces 13 101 11 [1,5,7,0,4,0,3,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step140602 : Forces 13 101 11 [1,5,7,10,4,0,3,0,8,9,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step140603 : Forces 13 101 11 [1,5,7,0,4,10,3,0,8,9,0,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step140604 : Forces 13 101 11 [1,5,7,0,4,0,3,10,8,9,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step140605 : Forces 13 101 11 [1,5,7,0,4,0,3,0,8,9,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step80011 : Forces 13 101 10 [1,5,7,0,4,0,3,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step140601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140602⟩, True.intro⟩, step140603⟩, True.intro⟩, step140604⟩, True.intro⟩, True.intro⟩, step140605⟩, True.intro⟩
  decide +kernel

theorem step140606 : Forces 13 101 11 [1,5,7,0,4,0,3,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step140607 : Forces 13 101 11 [1,5,7,10,4,0,3,0,8,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step140608 : Forces 13 101 11 [1,5,7,0,4,10,3,0,8,0,9,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step140609 : Forces 13 101 11 [1,5,7,0,4,0,3,10,8,0,9,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step421386 : Forces 13 101 15 [1,5,7,0,4,0,3,0,8,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step421387 : Forces 13 101 15 [1,5,7,14,4,0,3,0,8,10,9,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step421388 : Forces 13 101 15 [1,5,7,0,4,14,3,0,8,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step439857 : Forces 13 101 16 [1,5,7,0,4,0,3,14,8,10,9,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step439858 : Forces 13 101 16 [1,5,7,15,4,0,3,14,8,10,9,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step439859 : Forces 13 101 16 [1,5,7,0,4,15,3,14,8,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step421389 : Forces 13 101 15 [1,5,7,0,4,0,3,14,8,10,9,2] [] Required := by
  refine splitGap ?_ step439857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439858⟩, True.intro⟩, step439859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382739 : Forces 13 101 14 [1,5,7,0,4,0,3,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step421386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421387⟩, True.intro⟩, step421388⟩, True.intro⟩, step421389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311426 : Forces 13 101 13 [1,5,7,0,4,0,3,0,8,10,9,2] [] Required := by
  refine advance 0 3 ?_ step382739
  decide +kernel

theorem step218277 : Forces 13 101 12 [1,5,7,0,4,0,3,0,8,10,9,2] [] Required := by
  refine advance 1 3 ?_ step311426
  decide +kernel

theorem step140610 : Forces 13 101 11 [1,5,7,0,4,0,3,0,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step218277
  decide +kernel

theorem step80012 : Forces 13 101 10 [1,5,7,0,4,0,3,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step140606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140607⟩, True.intro⟩, step140608⟩, True.intro⟩, step140609⟩, True.intro⟩, step140610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38149 : Forces 13 101 9 [1,5,7,0,4,0,3,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step80007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80008⟩, True.intro⟩, step80009⟩, True.intro⟩, step80010⟩, True.intro⟩, step80011⟩, step80012⟩, True.intro⟩
  decide +kernel

theorem step80013 : Forces 13 101 10 [1,5,7,0,4,0,3,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step80014 : Forces 13 101 10 [1,5,7,9,4,0,3,0,0,8,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step80015 : Forces 13 101 10 [1,5,7,0,4,9,3,0,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step80016 : Forces 13 101 10 [1,5,7,0,4,0,3,9,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step140611 : Forces 13 101 11 [1,5,7,0,4,0,3,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step140612 : Forces 13 101 11 [1,5,7,10,4,0,3,0,9,8,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step140613 : Forces 13 101 11 [1,5,7,0,4,10,3,0,9,8,0,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step140614 : Forces 13 101 11 [1,5,7,0,4,0,3,10,9,8,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step140615 : Forces 13 101 11 [1,5,7,0,4,0,3,0,9,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step80017 : Forces 13 101 10 [1,5,7,0,4,0,3,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step140611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140612⟩, True.intro⟩, step140613⟩, True.intro⟩, step140614⟩, True.intro⟩, True.intro⟩, step140615⟩, True.intro⟩
  decide +kernel

theorem step140616 : Forces 13 101 11 [1,5,7,0,4,0,3,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step140617 : Forces 13 101 11 [1,5,7,10,4,0,3,0,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step140618 : Forces 13 101 11 [1,5,7,0,4,10,3,0,0,8,9,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step140619 : Forces 13 101 11 [1,5,7,0,4,0,3,10,0,8,9,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step421390 : Forces 13 101 15 [1,5,7,0,4,0,3,0,10,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step421391 : Forces 13 101 15 [1,5,7,14,4,0,3,0,10,8,9,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step421392 : Forces 13 101 15 [1,5,7,0,4,14,3,0,10,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step421393 : Forces 13 101 15 [1,5,7,0,4,0,3,14,10,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step382740 : Forces 13 101 14 [1,5,7,0,4,0,3,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step421390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421391⟩, True.intro⟩, step421392⟩, True.intro⟩, step421393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311427 : Forces 13 101 13 [1,5,7,0,4,0,3,0,10,8,9,2] [] Required := by
  refine advance 0 3 ?_ step382740
  decide +kernel

theorem step218278 : Forces 13 101 12 [1,5,7,0,4,0,3,0,10,8,9,2] [] Required := by
  refine advance 1 3 ?_ step311427
  decide +kernel

theorem step140620 : Forces 13 101 11 [1,5,7,0,4,0,3,0,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step218278
  decide +kernel

theorem step80018 : Forces 13 101 10 [1,5,7,0,4,0,3,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step140616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140617⟩, True.intro⟩, step140618⟩, True.intro⟩, step140619⟩, step140620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38150 : Forces 13 101 9 [1,5,7,0,4,0,3,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step80013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80014⟩, True.intro⟩, step80015⟩, True.intro⟩, step80016⟩, step80017⟩, True.intro⟩, step80018⟩, True.intro⟩
  decide +kernel

theorem step80019 : Forces 13 101 10 [1,5,7,0,4,0,3,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step80020 : Forces 13 101 10 [1,5,7,9,4,0,3,0,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step80021 : Forces 13 101 10 [1,5,7,0,4,9,3,0,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step80022 : Forces 13 101 10 [1,5,7,0,4,0,3,9,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step218279 : Forces 13 101 12 [1,5,7,0,4,0,3,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218280 : Forces 13 101 12 [1,5,7,11,4,0,3,0,9,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step218281 : Forces 13 101 12 [1,5,7,0,4,11,3,0,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step439860 : Forces 13 101 16 [1,5,7,0,4,0,3,11,9,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step447419 : Forces 13 101 17 [1,5,7,15,4,0,3,11,9,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step447420 : Forces 13 101 17 [1,5,7,15,4,16,3,11,9,0,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step447421 : Forces 13 101 17 [1,5,7,15,4,0,3,11,9,16,8,2] [] Required := by
  refine collision 2 5 9 12 26 ?_
  decide +kernel

theorem step439861 : Forces 13 101 16 [1,5,7,15,4,0,3,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step447419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447422 : Forces 13 101 17 [1,5,7,0,4,15,3,11,9,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447423 : Forces 13 101 17 [1,5,7,16,4,15,3,11,9,0,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step447424 : Forces 13 101 17 [1,5,7,0,4,15,3,11,9,16,8,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step439862 : Forces 13 101 16 [1,5,7,0,4,15,3,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step447422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439863 : Forces 13 101 16 [1,5,7,0,4,0,3,11,9,15,8,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step421394 : Forces 13 101 15 [1,5,7,0,4,0,3,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step439860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439861⟩, True.intro⟩, step439862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382741 : Forces 13 101 14 [1,5,7,0,4,0,3,11,9,0,8,2] [] Required := by
  refine advance 6 8 ?_ step421394
  decide +kernel

theorem step311428 : Forces 13 101 13 [1,5,7,0,4,0,3,11,9,0,8,2] [] Required := by
  refine advance 0 3 ?_ step382741
  decide +kernel

theorem step218282 : Forces 13 101 12 [1,5,7,0,4,0,3,11,9,0,8,2] [] Required := by
  refine advance 1 3 ?_ step311428
  decide +kernel

theorem step421395 : Forces 13 101 15 [1,5,7,0,4,0,3,0,9,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step421396 : Forces 13 101 15 [1,5,7,14,4,0,3,0,9,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step421397 : Forces 13 101 15 [1,5,7,0,4,14,3,0,9,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step439864 : Forces 13 101 16 [1,5,7,0,4,0,3,14,9,11,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step439865 : Forces 13 101 16 [1,5,7,15,4,0,3,14,9,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step439866 : Forces 13 101 16 [1,5,7,0,4,15,3,14,9,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step421398 : Forces 13 101 15 [1,5,7,0,4,0,3,14,9,11,8,2] [] Required := by
  refine splitGap ?_ step439864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439865⟩, True.intro⟩, step439866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382742 : Forces 13 101 14 [1,5,7,0,4,0,3,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step421395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421396⟩, True.intro⟩, step421397⟩, True.intro⟩, step421398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311429 : Forces 13 101 13 [1,5,7,0,4,0,3,0,9,11,8,2] [] Required := by
  refine advance 0 3 ?_ step382742
  decide +kernel

theorem step218283 : Forces 13 101 12 [1,5,7,0,4,0,3,0,9,11,8,2] [] Required := by
  refine advance 1 3 ?_ step311429
  decide +kernel

theorem step140621 : Forces 13 101 11 [1,5,7,0,4,0,3,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step218279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218280⟩, True.intro⟩, step218281⟩, True.intro⟩, step218282⟩, True.intro⟩, step218283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80023 : Forces 13 101 10 [1,5,7,0,4,0,3,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step140621
  decide +kernel

theorem step218284 : Forces 13 101 12 [1,5,7,0,4,0,3,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step218285 : Forces 13 101 12 [1,5,7,11,4,0,3,0,0,9,8,2] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step218286 : Forces 13 101 12 [1,5,7,0,4,11,3,0,0,9,8,2] [] Required := by
  refine priced 2 [(1,p 0x5512107122106)] ?_
  decide +kernel

theorem step439867 : Forces 13 101 16 [1,5,7,0,4,0,3,11,0,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step439868 : Forces 13 101 16 [1,5,7,15,4,0,3,11,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step439869 : Forces 13 101 16 [1,5,7,0,4,15,3,11,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step447425 : Forces 13 101 17 [1,5,7,0,4,0,3,11,15,9,8,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447426 : Forces 13 101 17 [1,5,7,16,4,0,3,11,15,9,8,2] [] Required := by
  refine collision 1 5 8 11 32 ?_
  decide +kernel

theorem step447427 : Forces 13 101 17 [1,5,7,0,4,16,3,11,15,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step439870 : Forces 13 101 16 [1,5,7,0,4,0,3,11,15,9,8,2] [] Required := by
  refine splitGap ?_ step447425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447426⟩, True.intro⟩, step447427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421399 : Forces 13 101 15 [1,5,7,0,4,0,3,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step439867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439868⟩, True.intro⟩, step439869⟩, True.intro⟩, True.intro⟩, step439870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382743 : Forces 13 101 14 [1,5,7,0,4,0,3,11,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step421399
  decide +kernel

theorem step311430 : Forces 13 101 13 [1,5,7,0,4,0,3,11,0,9,8,2] [] Required := by
  refine advance 0 3 ?_ step382743
  decide +kernel

theorem step218287 : Forces 13 101 12 [1,5,7,0,4,0,3,11,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step311430
  decide +kernel

theorem step421400 : Forces 13 101 15 [1,5,7,0,4,0,3,0,11,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step421401 : Forces 13 101 15 [1,5,7,14,4,0,3,0,11,9,8,2] [] Required := by
  refine collision 1 5 8 12 30 ?_
  decide +kernel

theorem step421402 : Forces 13 101 15 [1,5,7,0,4,14,3,0,11,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step421403 : Forces 13 101 15 [1,5,7,0,4,0,3,14,11,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step382744 : Forces 13 101 14 [1,5,7,0,4,0,3,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step421400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421401⟩, True.intro⟩, step421402⟩, True.intro⟩, step421403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311431 : Forces 13 101 13 [1,5,7,0,4,0,3,0,11,9,8,2] [] Required := by
  refine advance 0 3 ?_ step382744
  decide +kernel

theorem step218288 : Forces 13 101 12 [1,5,7,0,4,0,3,0,11,9,8,2] [] Required := by
  refine advance 1 3 ?_ step311431
  decide +kernel

theorem step140622 : Forces 13 101 11 [1,5,7,0,4,0,3,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step218284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218285⟩, True.intro⟩, step218286⟩, True.intro⟩, step218287⟩, step218288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80024 : Forces 13 101 10 [1,5,7,0,4,0,3,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step140622
  decide +kernel

theorem step38151 : Forces 13 101 9 [1,5,7,0,4,0,3,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step80019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80020⟩, True.intro⟩, step80021⟩, True.intro⟩, step80022⟩, step80023⟩, step80024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17114 : Forces 13 101 8 [1,5,7,0,4,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step38145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38146⟩, True.intro⟩, step38147⟩, True.intro⟩, step38148⟩, step38149⟩, step38150⟩, step38151⟩, True.intro⟩
  decide +kernel

theorem step38152 : Forces 13 101 9 [1,5,0,7,4,0,3,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831439882c518828c2),(1,p 0xcb2ca64a0e447314318824418820c2),(1,p 0x6594d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step38153 : Forces 13 101 9 [1,5,8,7,4,0,3,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step38154 : Forces 13 101 9 [1,5,0,7,4,8,3,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 11 ?_
  decide +kernel

theorem step38155 : Forces 13 101 9 [1,5,0,7,4,0,3,8,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step38156 : Forces 13 101 9 [1,5,0,7,4,0,3,0,8,0,0,2] [] Required := by
  refine priced 10002 [(65,p 0x659314932620e54a31449883c718838c2),(226,p 0x659314932620e4c931441882c518828c2),(777,p 0x65931492a4a0e44831439882c518828c2),(938,p 0x325294)] ?_
  decide +kernel

theorem step38157 : Forces 13 101 9 [1,5,0,7,4,0,3,0,0,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a8caa520e44831441882c518828c2),(1,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step80025 : Forces 13 101 10 [1,5,0,7,4,0,3,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step80026 : Forces 13 101 10 [1,5,9,7,4,0,3,0,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step80027 : Forces 13 101 10 [1,5,0,7,4,9,3,0,0,0,8,2] [] Required := by
  refine priced 10003 [(1429,p 0xcb29928388418420a2c418820c2),(714,p 0x2a9a2420e),(714,p 0x2a4a52)] ?_
  decide +kernel

theorem step80028 : Forces 13 101 10 [1,5,0,7,4,0,3,9,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x1964a4a0524e44831441882c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step80029 : Forces 13 101 10 [1,5,0,7,4,0,3,0,9,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831439882c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step311432 : Forces 13 101 13 [1,5,0,7,4,0,3,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311433 : Forces 13 101 13 [1,5,12,7,4,0,3,0,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step311434 : Forces 13 101 13 [1,5,0,7,4,12,3,0,0,9,8,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step311435 : Forces 13 101 13 [1,5,0,7,4,0,3,12,0,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x64a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step382745 : Forces 13 101 14 [1,5,0,7,4,0,3,0,12,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step382746 : Forces 13 101 14 [1,5,13,7,4,0,3,0,12,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382747 : Forces 13 101 14 [1,5,0,7,4,13,3,0,12,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step382748 : Forces 13 101 14 [1,5,0,7,4,0,3,13,12,9,8,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step311436 : Forces 13 101 13 [1,5,0,7,4,0,3,0,12,9,8,2] [] Required := by
  refine splitGap ?_ step382745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382746⟩, True.intro⟩, True.intro⟩, step382747⟩, True.intro⟩, step382748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218289 : Forces 13 101 12 [1,5,0,7,4,0,3,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step311432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311433⟩, True.intro⟩, True.intro⟩, step311434⟩, True.intro⟩, step311435⟩, step311436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140623 : Forces 13 101 11 [1,5,0,7,4,0,3,0,0,9,8,2] [] Required := by
  refine advance 3 5 ?_ step218289
  decide +kernel

theorem step80030 : Forces 13 101 10 [1,5,0,7,4,0,3,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step140623
  decide +kernel

theorem step38158 : Forces 13 101 9 [1,5,0,7,4,0,3,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step80025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80026⟩, True.intro⟩, True.intro⟩, step80027⟩, True.intro⟩, step80028⟩, step80029⟩, step80030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17115 : Forces 13 101 8 [1,5,0,7,4,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step38152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38153⟩, True.intro⟩, True.intro⟩, step38154⟩, True.intro⟩, step38155⟩, step38156⟩, step38157⟩, step38158⟩, True.intro⟩
  decide +kernel

theorem step17116 : Forces 13 101 8 [1,5,0,0,4,7,3,0,0,0,0,2] [] Required := by
  refine priced 10000 [(500,p 0xcb2cb2620e29061482913c718838c2),(667,p 0x32caa890838b1c318818c2),(166,p 0xcaaa9084091c318818c2)] ?_
  decide +kernel

theorem step38159 : Forces 13 101 9 [1,5,0,0,4,0,3,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step80031 : Forces 13 101 10 [1,5,8,0,4,0,3,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step80032 : Forces 13 101 10 [1,5,8,9,4,0,3,7,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step80033 : Forces 13 101 10 [1,5,8,0,4,9,3,7,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step80034 : Forces 13 101 10 [1,5,8,0,4,0,3,7,9,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48a520528e4c931478a41852082902),(2,p 0x325294)] ?_
  decide +kernel

theorem step218290 : Forces 13 101 12 [1,5,8,0,4,0,3,7,0,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step218291 : Forces 13 101 12 [1,5,8,11,4,0,3,7,0,9,0,2] [] Required := by
  refine priced 10001 [(714,p 0x19316a325250292722418a),(715,p 0x19316a2a4a50252722398a),(714,p 0x18b5894a4398c),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step218292 : Forces 13 101 12 [1,5,8,0,4,11,3,7,0,9,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step218293 : Forces 13 101 12 [1,5,8,0,4,0,3,7,11,9,0,2] [] Required := by
  refine priced 25 [(1,p 0x64c5a862d24c931468a41852082902),(2,p 0x64c5a862d24c831458a41852082902),(1,p 0xc5ac398c)] ?_
  decide +kernel

theorem step218294 : Forces 13 101 12 [1,5,8,0,4,0,3,7,0,9,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step140624 : Forces 13 101 11 [1,5,8,0,4,0,3,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step218290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218291⟩, True.intro⟩, step218292⟩, True.intro⟩, True.intro⟩, step218293⟩, True.intro⟩, step218294⟩, True.intro⟩
  decide +kernel

theorem step80035 : Forces 13 101 10 [1,5,8,0,4,0,3,7,0,9,0,2] [] Required := by
  refine advance 6 8 ?_ step140624
  decide +kernel

theorem step311437 : Forces 13 101 13 [1,5,8,0,4,0,3,7,0,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step311438 : Forces 13 101 13 [1,5,8,12,4,0,3,7,0,0,9,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step311439 : Forces 13 101 13 [1,5,8,0,4,12,3,7,0,0,9,2] [] Required := by
  refine priced 10003 [(345,p 0xcb25a50252712930949488e41862083102),(2414,p 0x194c94a02908)] ?_
  decide +kernel

theorem step439871 : Forces 13 101 16 [1,5,8,0,4,0,3,7,12,0,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step439872 : Forces 13 101 16 [1,5,8,15,4,0,3,7,12,0,9,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step439873 : Forces 13 101 16 [1,5,8,0,4,15,3,7,12,0,9,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step447428 : Forces 13 101 17 [1,5,8,0,4,0,3,7,12,15,9,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447429 : Forces 13 101 17 [1,5,8,16,4,0,3,7,12,15,9,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step447430 : Forces 13 101 17 [1,5,8,0,4,16,3,7,12,15,9,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step439874 : Forces 13 101 16 [1,5,8,0,4,0,3,7,12,15,9,2] [] Required := by
  refine splitGap ?_ step447428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447429⟩, True.intro⟩, step447430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421404 : Forces 13 101 15 [1,5,8,0,4,0,3,7,12,0,9,2] [] Required := by
  refine splitGap ?_ step439871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439872⟩, True.intro⟩, step439873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382749 : Forces 13 101 14 [1,5,8,0,4,0,3,7,12,0,9,2] [] Required := by
  refine advance 0 3 ?_ step421404
  decide +kernel

theorem step311440 : Forces 13 101 13 [1,5,8,0,4,0,3,7,12,0,9,2] [] Required := by
  refine advance 1 3 ?_ step382749
  decide +kernel

theorem step439875 : Forces 13 101 16 [1,5,8,0,4,0,3,7,0,12,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step439876 : Forces 13 101 16 [1,5,8,15,4,0,3,7,0,12,9,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step447431 : Forces 13 101 17 [1,5,8,0,4,15,3,7,0,12,9,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step447432 : Forces 13 101 17 [1,5,8,16,4,15,3,7,0,12,9,2] [] Required := by
  refine collision 1 4 4 8 29 ?_
  decide +kernel

theorem step447433 : Forces 13 101 17 [1,5,8,0,4,15,3,7,16,12,9,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step439877 : Forces 13 101 16 [1,5,8,0,4,15,3,7,0,12,9,2] [] Required := by
  refine splitGap ?_ step447431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447434 : Forces 13 101 17 [1,5,8,0,4,0,3,7,15,12,9,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447435 : Forces 13 101 17 [1,5,8,16,4,0,3,7,15,12,9,2] [] Required := by
  refine collision 0 5 7 10 34 ?_
  decide +kernel

theorem step447436 : Forces 13 101 17 [1,5,8,0,4,16,3,7,15,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step439878 : Forces 13 101 16 [1,5,8,0,4,0,3,7,15,12,9,2] [] Required := by
  refine splitGap ?_ step447434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447435⟩, True.intro⟩, step447436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421405 : Forces 13 101 15 [1,5,8,0,4,0,3,7,0,12,9,2] [] Required := by
  refine splitGap ?_ step439875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439876⟩, True.intro⟩, step439877⟩, True.intro⟩, True.intro⟩, step439878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382750 : Forces 13 101 14 [1,5,8,0,4,0,3,7,0,12,9,2] [] Required := by
  refine advance 0 3 ?_ step421405
  decide +kernel

theorem step311441 : Forces 13 101 13 [1,5,8,0,4,0,3,7,0,12,9,2] [] Required := by
  refine advance 1 3 ?_ step382750
  decide +kernel

theorem step218295 : Forces 13 101 12 [1,5,8,0,4,0,3,7,0,0,9,2] [] Required := by
  refine splitGap ?_ step311437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311438⟩, True.intro⟩, step311439⟩, True.intro⟩, True.intro⟩, step311440⟩, step311441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140625 : Forces 13 101 11 [1,5,8,0,4,0,3,7,0,0,9,2] [] Required := by
  refine advance 10 12 ?_ step218295
  decide +kernel

theorem step80036 : Forces 13 101 10 [1,5,8,0,4,0,3,7,0,0,9,2] [] Required := by
  refine advance 6 8 ?_ step140625
  decide +kernel

theorem step38160 : Forces 13 101 9 [1,5,8,0,4,0,3,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step80031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80032⟩, True.intro⟩, step80033⟩, True.intro⟩, True.intro⟩, step80034⟩, step80035⟩, step80036⟩, True.intro⟩
  decide +kernel

theorem step38161 : Forces 13 101 9 [1,5,0,8,4,0,3,7,0,0,0,2] [] Required := by
  refine priced 10000 [(278,p 0x65964c4a05a4e4c831441882c518828c2),(555,p 0x65964a4a0524e44831441882c518828c2),(278,p 0x65964a4a0524e44831439882c518828c2),(278,p 0x325294),(1944,p 0x5ad6)] ?_
  decide +kernel

theorem step38162 : Forces 13 101 9 [1,5,0,0,4,8,3,7,0,0,0,2] [] Required := by
  refine priced 9999 [(1333,p 0x32cae5250252712930f24418820c2),(667,p 0x32c9294891c318818c2)] ?_
  decide +kernel

theorem step38163 : Forces 13 101 9 [1,5,0,0,4,0,3,7,8,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x659314918a40c51c992628f2c518828c2),(1,p 0x659314914a40a51c992628f2c518828c2),(2,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step80037 : Forces 13 101 10 [1,5,0,0,4,0,3,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step218296 : Forces 13 101 12 [1,5,9,0,4,0,3,7,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step218297 : Forces 13 101 12 [1,5,9,11,4,0,3,7,0,8,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step218298 : Forces 13 101 12 [1,5,9,0,4,11,3,7,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step218299 : Forces 13 101 12 [1,5,9,0,4,0,3,7,11,8,0,2] [] Required := by
  refine priced 20 [(1,p 0x19316a18b48c5a062ce54931478a41852082902),(1,p 0xc98b50c5a462d04c831478a41852082902)] ?_
  decide +kernel

theorem step311442 : Forces 13 101 13 [1,5,9,0,4,0,3,7,0,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step311443 : Forces 13 101 13 [1,5,9,12,4,0,3,7,0,8,11,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step311444 : Forces 13 101 13 [1,5,9,0,4,12,3,7,0,8,11,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step311445 : Forces 13 101 13 [1,5,9,0,4,0,3,7,12,8,11,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step218300 : Forces 13 101 12 [1,5,9,0,4,0,3,7,0,8,11,2] [] Required := by
  refine splitGap ?_ step311442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311443⟩, True.intro⟩, step311444⟩, True.intro⟩, True.intro⟩, step311445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140626 : Forces 13 101 11 [1,5,9,0,4,0,3,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step218296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218297⟩, True.intro⟩, step218298⟩, True.intro⟩, True.intro⟩, step218299⟩, True.intro⟩, step218300⟩, True.intro⟩
  decide +kernel

theorem step80038 : Forces 13 101 10 [1,5,9,0,4,0,3,7,0,8,0,2] [] Required := by
  refine advance 6 8 ?_ step140626
  decide +kernel

theorem step80039 : Forces 13 101 10 [1,5,0,9,4,0,3,7,0,8,0,2] [] Required := by
  refine priced 10001 [(652,p 0x3262d464c4a05a4e4c831441882c518828c2),(435,p 0x3262d454a4a04a4e44831439882c518828c2),(109,p 0xc5ac20c6),(543,p 0x5ad6)] ?_
  decide +kernel

theorem step80040 : Forces 13 101 10 [1,5,0,0,4,9,3,7,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0624e31261492913c718838c2),(238,p 0x64c5a8c94940f24318818c2),(238,p 0x19316a14948f24318818c2),(238,p 0x19316a14948d24318818c2),(596,p 0x19316a1494891c318818c2)] ?_
  decide +kernel

theorem step80041 : Forces 13 101 10 [1,5,0,0,4,0,3,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step311446 : Forces 13 101 13 [1,5,0,0,4,0,3,7,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step311447 : Forces 13 101 13 [1,5,12,0,4,0,3,7,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382751 : Forces 13 101 14 [1,5,0,12,4,0,3,7,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382752 : Forces 13 101 14 [1,5,13,12,4,0,3,7,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382753 : Forces 13 101 14 [1,5,0,12,4,13,3,7,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step382754 : Forces 13 101 14 [1,5,0,12,4,0,3,7,13,8,9,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step311448 : Forces 13 101 13 [1,5,0,12,4,0,3,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step382751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382752⟩, True.intro⟩, True.intro⟩, step382753⟩, True.intro⟩, True.intro⟩, step382754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311449 : Forces 13 101 13 [1,5,0,0,4,12,3,7,0,8,9,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step311450 : Forces 13 101 13 [1,5,0,0,4,0,3,7,12,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step218301 : Forces 13 101 12 [1,5,0,0,4,0,3,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step311446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311447⟩, step311448⟩, True.intro⟩, step311449⟩, True.intro⟩, True.intro⟩, step311450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140627 : Forces 13 101 11 [1,5,0,0,4,0,3,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step218301
  decide +kernel

theorem step80042 : Forces 13 101 10 [1,5,0,0,4,0,3,7,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step140627
  decide +kernel

theorem step38164 : Forces 13 101 9 [1,5,0,0,4,0,3,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step80037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80038⟩, step80039⟩, True.intro⟩, step80040⟩, True.intro⟩, True.intro⟩, step80041⟩, True.intro⟩, step80042⟩, True.intro⟩
  decide +kernel

theorem step38165 : Forces 13 101 9 [1,5,0,0,4,0,3,7,0,0,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17117 : Forces 13 101 8 [1,5,0,0,4,0,3,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step38159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38160⟩, step38161⟩, True.intro⟩, step38162⟩, True.intro⟩, True.intro⟩, step38163⟩, step38164⟩, step38165⟩, True.intro⟩
  decide +kernel

end Pure13L101
