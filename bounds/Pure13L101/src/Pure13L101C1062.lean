import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34613 : Forces 13 101 9 [1,0,3,0,0,7,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step133419 : Forces 13 101 11 [1,8,3,0,0,7,0,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step133420 : Forces 13 101 11 [1,8,3,10,0,7,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(392,p 0x1964c4a0a92731118a40c51862883142),(981,p 0x32a92941120e61a2948),(196,p 0xaa64a50447398314a),(1960,p 0xa92948739c294a)] ?_
  decide +kernel

theorem step376342 : Forces 13 101 14 [1,8,3,0,10,7,0,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step376343 : Forces 13 101 14 [1,8,3,13,10,7,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0xcb262504c939841ca),(834,p 0x65325282241cc)] ?_
  decide +kernel

theorem step376344 : Forces 13 101 14 [1,8,3,0,10,7,13,5,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x6532528122106),(1,p 0x5532528122106)] ?_
  decide +kernel

theorem step417792 : Forces 13 101 15 [1,8,3,0,10,7,0,5,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417793 : Forces 13 101 15 [1,8,3,14,10,7,0,5,13,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step438384 : Forces 13 101 16 [1,8,3,0,10,7,14,5,13,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438385 : Forces 13 101 16 [1,8,3,15,10,7,14,5,13,0,4,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step438386 : Forces 13 101 16 [1,8,3,0,10,7,14,5,13,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step417794 : Forces 13 101 15 [1,8,3,0,10,7,14,5,13,0,4,2] [] Required := by
  refine splitGap ?_ step438384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417795 : Forces 13 101 15 [1,8,3,0,10,7,0,5,13,14,4,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step376345 : Forces 13 101 14 [1,8,3,0,10,7,0,5,13,0,4,2] [] Required := by
  refine splitGap ?_ step417792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417793⟩, True.intro⟩, True.intro⟩, step417794⟩, True.intro⟩, True.intro⟩, step417795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376346 : Forces 13 101 14 [1,8,3,0,10,7,0,5,0,13,4,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step301641 : Forces 13 101 13 [1,8,3,0,10,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step376342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376343⟩, True.intro⟩, True.intro⟩, step376344⟩, True.intro⟩, step376345⟩, step376346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209481 : Forces 13 101 12 [1,8,3,0,10,7,0,5,0,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301641
  decide +kernel

theorem step133421 : Forces 13 101 11 [1,8,3,0,10,7,0,5,0,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209481
  decide +kernel

theorem step133422 : Forces 13 101 11 [1,8,3,0,0,7,10,5,0,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x152529162108)] ?_
  decide +kernel

theorem step376347 : Forces 13 101 14 [1,8,3,0,0,7,0,5,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step376348 : Forces 13 101 14 [1,8,3,13,0,7,0,5,10,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step417796 : Forces 13 101 15 [1,8,3,0,13,7,0,5,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417797 : Forces 13 101 15 [1,8,3,14,13,7,0,5,10,0,4,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step446580 : Forces 13 101 17 [1,8,3,0,13,7,14,5,10,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446581 : Forces 13 101 17 [1,8,3,16,13,7,14,5,10,0,4,2] [] Required := by
  refine collision 3 5 6 9 29 ?_
  decide +kernel

theorem step446582 : Forces 13 101 17 [1,8,3,0,13,7,14,5,10,16,4,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step438387 : Forces 13 101 16 [1,8,3,0,13,7,14,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step446580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417798 : Forces 13 101 15 [1,8,3,0,13,7,14,5,10,0,4,2] [] Required := by
  refine advance 7 9 ?_ step438387
  decide +kernel

theorem step417799 : Forces 13 101 15 [1,8,3,0,13,7,0,5,10,14,4,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step376349 : Forces 13 101 14 [1,8,3,0,13,7,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step417796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417797⟩, True.intro⟩, True.intro⟩, step417798⟩, True.intro⟩, True.intro⟩, step417799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376350 : Forces 13 101 14 [1,8,3,0,0,7,13,5,10,0,4,2] [] Required := by
  refine priced 10000 [(3333,p 0xc5286922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step376351 : Forces 13 101 14 [1,8,3,0,0,7,0,5,10,13,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x4473986922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step301642 : Forces 13 101 13 [1,8,3,0,0,7,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step376347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376348⟩, step376349⟩, True.intro⟩, step376350⟩, True.intro⟩, True.intro⟩, step376351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209482 : Forces 13 101 12 [1,8,3,0,0,7,0,5,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301642
  decide +kernel

theorem step133423 : Forces 13 101 11 [1,8,3,0,0,7,0,5,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209482
  decide +kernel

theorem step133424 : Forces 13 101 11 [1,8,3,0,0,7,0,5,0,10,4,2] [] Required := by
  refine priced 11 [(1,p 0xa9294111ce61a58841842082102),(2,p 0x2a4a504473986922106),(2,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step73899 : Forces 13 101 10 [1,8,3,0,0,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step133419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133420⟩, step133421⟩, True.intro⟩, step133422⟩, True.intro⟩, step133423⟩, step133424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34614 : Forces 13 101 9 [1,8,3,0,0,7,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step73899
  decide +kernel

theorem step73900 : Forces 13 101 10 [1,0,3,8,0,7,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step73901 : Forces 13 101 10 [1,9,3,8,0,7,0,5,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step73902 : Forces 13 101 10 [1,0,3,8,9,7,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step133425 : Forces 13 101 11 [1,0,3,8,0,7,9,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step133426 : Forces 13 101 11 [1,10,3,8,0,7,9,5,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step133427 : Forces 13 101 11 [1,0,3,8,10,7,9,5,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 21 ?_
  decide +kernel

theorem step133428 : Forces 13 101 11 [1,0,3,8,0,7,9,5,10,0,4,2] [] Required := by
  refine priced 10002 [(1111,p 0x32629229481e314818a3122082),(556,p 0x1929491a294814a3122082)] ?_
  decide +kernel

theorem step133429 : Forces 13 101 11 [1,0,3,8,0,7,9,5,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step73903 : Forces 13 101 10 [1,0,3,8,0,7,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step133425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133426⟩, True.intro⟩, True.intro⟩, step133427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133428⟩, step133429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73904 : Forces 13 101 10 [1,0,3,8,0,7,0,5,9,0,4,2] [] Required := by
  refine priced 10002 [(556,p 0x19314918a41324e622314818a3162882),(555,p 0x19314916a41324e61e314818a3122082),(556,p 0x294a2239cc14a50e1882)] ?_
  decide +kernel

theorem step133430 : Forces 13 101 11 [1,0,3,8,0,7,0,5,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step133431 : Forces 13 101 11 [1,10,3,8,0,7,0,5,0,9,4,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step133432 : Forces 13 101 11 [1,0,3,8,10,7,0,5,0,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step133433 : Forces 13 101 11 [1,0,3,8,0,7,10,5,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step133434 : Forces 13 101 11 [1,0,3,8,0,7,0,5,10,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step73905 : Forces 13 101 10 [1,0,3,8,0,7,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step133430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133431⟩, True.intro⟩, True.intro⟩, step133432⟩, True.intro⟩, step133433⟩, True.intro⟩, step133434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34615 : Forces 13 101 9 [1,0,3,8,0,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step73900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73901⟩, True.intro⟩, True.intro⟩, step73902⟩, True.intro⟩, step73903⟩, True.intro⟩, step73904⟩, step73905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73906 : Forces 13 101 10 [1,0,3,0,8,7,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step209483 : Forces 13 101 12 [1,9,3,0,8,7,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step209484 : Forces 13 101 12 [1,9,3,11,8,7,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step209485 : Forces 13 101 12 [1,9,3,0,8,7,11,5,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x6532528122106),(1,p 0x5532528122106)] ?_
  decide +kernel

theorem step417800 : Forces 13 101 15 [1,9,3,0,8,7,0,5,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417801 : Forces 13 101 15 [1,9,3,14,8,7,0,5,11,0,4,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step449884 : Forces 13 101 18 [1,9,3,0,8,7,14,5,11,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449885 : Forces 13 101 18 [1,9,3,17,8,7,14,5,11,0,4,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step449886 : Forces 13 101 18 [1,9,3,0,8,7,14,5,11,17,4,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step446583 : Forces 13 101 17 [1,9,3,0,8,7,14,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step449884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438388 : Forces 13 101 16 [1,9,3,0,8,7,14,5,11,0,4,2] [] Required := by
  refine advance 7 9 ?_ step446583
  decide +kernel

theorem step417802 : Forces 13 101 15 [1,9,3,0,8,7,14,5,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step438388
  decide +kernel

theorem step449887 : Forces 13 101 18 [1,9,3,0,8,7,0,5,11,14,4,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449888 : Forces 13 101 18 [1,9,3,17,8,7,0,5,11,14,4,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step449889 : Forces 13 101 18 [1,9,3,0,8,7,17,5,11,14,4,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step446584 : Forces 13 101 17 [1,9,3,0,8,7,0,5,11,14,4,2] [] Required := by
  refine splitGap ?_ step449887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449888⟩, True.intro⟩, True.intro⟩, step449889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438389 : Forces 13 101 16 [1,9,3,0,8,7,0,5,11,14,4,2] [] Required := by
  refine advance 7 9 ?_ step446584
  decide +kernel

theorem step417803 : Forces 13 101 15 [1,9,3,0,8,7,0,5,11,14,4,2] [] Required := by
  refine advance 4 6 ?_ step438389
  decide +kernel

theorem step376352 : Forces 13 101 14 [1,9,3,0,8,7,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step417800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417801⟩, True.intro⟩, True.intro⟩, step417802⟩, True.intro⟩, True.intro⟩, step417803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301643 : Forces 13 101 13 [1,9,3,0,8,7,0,5,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376352
  decide +kernel

theorem step209486 : Forces 13 101 12 [1,9,3,0,8,7,0,5,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301643
  decide +kernel

theorem step209487 : Forces 13 101 12 [1,9,3,0,8,7,0,5,0,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step133435 : Forces 13 101 11 [1,9,3,0,8,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step209483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209484⟩, True.intro⟩, True.intro⟩, step209485⟩, True.intro⟩, step209486⟩, step209487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73907 : Forces 13 101 10 [1,9,3,0,8,7,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133435
  decide +kernel

theorem step73908 : Forces 13 101 10 [1,0,3,9,8,7,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step133436 : Forces 13 101 11 [1,0,3,0,8,7,9,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step133437 : Forces 13 101 11 [1,10,3,0,8,7,9,5,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step133438 : Forces 13 101 11 [1,0,3,10,8,7,9,5,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 21 ?_
  decide +kernel

theorem step133439 : Forces 13 101 11 [1,0,3,0,8,7,9,5,10,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step133440 : Forces 13 101 11 [1,0,3,0,8,7,9,5,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step73909 : Forces 13 101 10 [1,0,3,0,8,7,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step133436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133437⟩, True.intro⟩, step133438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133439⟩, step133440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133441 : Forces 13 101 11 [1,0,3,0,8,7,0,5,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step133442 : Forces 13 101 11 [1,10,3,0,8,7,0,5,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step133443 : Forces 13 101 11 [1,0,3,10,8,7,0,5,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step133444 : Forces 13 101 11 [1,0,3,0,8,7,10,5,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step133445 : Forces 13 101 11 [1,0,3,0,8,7,0,5,9,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step73910 : Forces 13 101 10 [1,0,3,0,8,7,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step133441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133442⟩, True.intro⟩, step133443⟩, True.intro⟩, True.intro⟩, step133444⟩, True.intro⟩, True.intro⟩, step133445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73911 : Forces 13 101 10 [1,0,3,0,8,7,0,5,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step34616 : Forces 13 101 9 [1,0,3,0,8,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step73906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73907⟩, True.intro⟩, step73908⟩, True.intro⟩, True.intro⟩, step73909⟩, True.intro⟩, step73910⟩, step73911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73912 : Forces 13 101 10 [1,0,3,0,0,7,8,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step73913 : Forces 13 101 10 [1,9,3,0,0,7,8,5,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step133446 : Forces 13 101 11 [1,0,3,9,0,7,8,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step133447 : Forces 13 101 11 [1,10,3,9,0,7,8,5,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step133448 : Forces 13 101 11 [1,0,3,9,10,7,8,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step133449 : Forces 13 101 11 [1,0,3,9,0,7,8,5,10,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step133450 : Forces 13 101 11 [1,0,3,9,0,7,8,5,0,10,4,2] [] Required := by
  refine priced 9998 [(517,p 0x64c4a0624e312626414820a31a3082),(1207,p 0x4a5214a50e1882)] ?_
  decide +kernel

theorem step73914 : Forces 13 101 10 [1,0,3,9,0,7,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step133446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133447⟩, True.intro⟩, True.intro⟩, step133448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133449⟩, step133450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73915 : Forces 13 101 10 [1,0,3,0,9,7,8,5,0,0,4,2] [] Required := by
  refine priced 10006 [(455,p 0x1964c4a0624e292612929120831a3082),(1363,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step73916 : Forces 13 101 10 [1,0,3,0,0,7,8,5,9,0,4,2] [] Required := by
  refine priced 10000 [(357,p 0x19314918a40c51c628c4d120831a3082),(357,p 0x64c52452903cb1483122082),(1072,p 0x5a9434910830e1882)] ?_
  decide +kernel

theorem step73917 : Forces 13 101 10 [1,0,3,0,0,7,8,5,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step34617 : Forces 13 101 9 [1,0,3,0,0,7,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step73912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73913⟩, True.intro⟩, step73914⟩, step73915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73916⟩, step73917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73918 : Forces 13 101 10 [1,0,3,0,0,7,0,5,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step73919 : Forces 13 101 10 [1,9,3,0,0,7,0,5,8,0,4,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step73920 : Forces 13 101 10 [1,0,3,9,0,7,0,5,8,0,4,2] [] Required := by
  refine priced 10002 [(556,p 0x19314918a41324e622314818a3162882),(555,p 0x19314916a41324e61e314818a3122082),(556,p 0x294a2239cc14a50e1882)] ?_
  decide +kernel

theorem step133451 : Forces 13 101 11 [1,0,3,0,9,7,0,5,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step133452 : Forces 13 101 11 [1,10,3,0,9,7,0,5,8,0,4,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step133453 : Forces 13 101 11 [1,0,3,10,9,7,0,5,8,0,4,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step133454 : Forces 13 101 11 [1,0,3,0,9,7,10,5,8,0,4,2] [] Required := by
  refine priced 10003 [(789,p 0x19314918a40d1883162882),(264,p 0x19314918a40d1883122082),(526,p 0x294a0e1882)] ?_
  decide +kernel

theorem step133455 : Forces 13 101 11 [1,0,3,0,9,7,0,5,8,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step73921 : Forces 13 101 10 [1,0,3,0,9,7,0,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step133451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133452⟩, True.intro⟩, step133453⟩, True.intro⟩, True.intro⟩, step133454⟩, True.intro⟩, True.intro⟩, step133455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73922 : Forces 13 101 10 [1,0,3,0,0,7,9,5,8,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629044d1883122082),(1,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step73923 : Forces 13 101 10 [1,0,3,0,0,7,0,5,8,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step34618 : Forces 13 101 9 [1,0,3,0,0,7,0,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step73918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73919⟩, True.intro⟩, step73920⟩, step73921⟩, True.intro⟩, step73922⟩, True.intro⟩, True.intro⟩, step73923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73924 : Forces 13 101 10 [1,0,3,0,0,7,0,5,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step73925 : Forces 13 101 10 [1,9,3,0,0,7,0,5,0,8,4,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step73926 : Forces 13 101 10 [1,0,3,9,0,7,0,5,0,8,4,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step133456 : Forces 13 101 11 [1,0,3,0,9,7,0,5,0,8,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step133457 : Forces 13 101 11 [1,10,3,0,9,7,0,5,0,8,4,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step133458 : Forces 13 101 11 [1,0,3,10,9,7,0,5,0,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step209488 : Forces 13 101 12 [1,0,3,0,9,7,10,5,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step209489 : Forces 13 101 12 [1,11,3,0,9,7,10,5,0,8,4,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step209490 : Forces 13 101 12 [1,0,3,11,9,7,10,5,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step209491 : Forces 13 101 12 [1,0,3,0,9,7,10,5,11,8,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step133459 : Forces 13 101 11 [1,0,3,0,9,7,10,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step209488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209489⟩, True.intro⟩, step209490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133460 : Forces 13 101 11 [1,0,3,0,9,7,0,5,10,8,4,2] [] Required := by
  refine priced 10000 [(366,p 0x1324e610728d1883122082),(975,p 0x111ce60e728d14830e1882),(732,p 0x111ce60e728b10830e1882),(244,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73927 : Forces 13 101 10 [1,0,3,0,9,7,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step133456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133457⟩, True.intro⟩, step133458⟩, True.intro⟩, True.intro⟩, step133459⟩, True.intro⟩, step133460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73928 : Forces 13 101 10 [1,0,3,0,0,7,9,5,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step73929 : Forces 13 101 10 [1,0,3,0,0,7,0,5,9,8,4,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step34619 : Forces 13 101 9 [1,0,3,0,0,7,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step73924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73925⟩, True.intro⟩, step73926⟩, step73927⟩, True.intro⟩, step73928⟩, True.intro⟩, step73929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15448 : Forces 13 101 8 [1,0,3,0,0,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step34613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34614⟩, True.intro⟩, step34615⟩, step34616⟩, True.intro⟩, step34617⟩, True.intro⟩, step34618⟩, step34619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34620 : Forces 13 101 9 [1,0,3,0,0,0,7,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step34621 : Forces 13 101 9 [1,8,3,0,0,0,7,5,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step73930 : Forces 13 101 10 [1,0,3,8,0,0,7,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step73931 : Forces 13 101 10 [1,9,3,8,0,0,7,5,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step73932 : Forces 13 101 10 [1,0,3,8,9,0,7,5,0,0,4,2] [] Required := by
  refine priced 9999 [(446,p 0x1964c4a0524e4c831441881cc3162882),(313,p 0xcb26250292722398a18c4162882),(357,p 0x653252812939118c5122082),(446,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step73933 : Forces 13 101 10 [1,0,3,8,0,9,7,5,0,0,4,2] [] Required := by
  refine priced 10000 [(476,p 0x1964c4a0624e252622414820a3162882),(714,p 0xcaa4a5025271a294814a3122082),(477,p 0xca64a5014a50e1882)] ?_
  decide +kernel

theorem step73934 : Forces 13 101 10 [1,0,3,8,0,0,7,5,9,0,4,2] [] Required := by
  refine priced 10003 [(667,p 0x19314918a40c51c9a239481ca3162882),(333,p 0x64b52489a294814a3122082),(333,p 0x14a50f14a50e1882),(334,p 0xf14a50e1882)] ?_
  decide +kernel

theorem step73935 : Forces 13 101 10 [1,0,3,8,0,0,7,5,0,9,4,2] [] Required := by
  refine priced 10004 [(556,p 0xc98940c49c9a241481ca3162882),(138,p 0xc94940949c89a294814a3122082),(417,p 0x5494a089a294814a3122082),(556,p 0x12948f14a50e1882)] ?_
  decide +kernel

theorem step34622 : Forces 13 101 9 [1,0,3,8,0,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step73930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73931⟩, True.intro⟩, True.intro⟩, step73932⟩, step73933⟩, True.intro⟩, True.intro⟩, step73934⟩, step73935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73936 : Forces 13 101 10 [1,0,3,0,8,0,7,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step73937 : Forces 13 101 10 [1,9,3,0,8,0,7,5,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step73938 : Forces 13 101 10 [1,0,3,9,8,0,7,5,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step73939 : Forces 13 101 10 [1,0,3,0,8,9,7,5,0,0,4,2] [] Required := by
  refine priced 10006 [(455,p 0x1964c4a0624e292612929120831a3082),(454,p 0x653252812938910830e1882),(909,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step133461 : Forces 13 101 11 [1,0,3,0,8,0,7,5,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step133462 : Forces 13 101 11 [1,10,3,0,8,0,7,5,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step133463 : Forces 13 101 11 [1,0,3,10,8,0,7,5,9,0,4,2] [] Required := by
  refine collision 2 5 6 9 21 ?_
  decide +kernel

theorem step133464 : Forces 13 101 11 [1,0,3,0,8,10,7,5,9,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x326292314814a38f1883162882),(1,p 0x18a50b10830e1882),(1,p 0x18a50910830e1882)] ?_
  decide +kernel

theorem step133465 : Forces 13 101 11 [1,0,3,0,8,0,7,5,9,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step73940 : Forces 13 101 10 [1,0,3,0,8,0,7,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step133461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133462⟩, True.intro⟩, step133463⟩, True.intro⟩, step133464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133466 : Forces 13 101 11 [1,0,3,0,8,0,7,5,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step133467 : Forces 13 101 11 [1,10,3,0,8,0,7,5,0,9,4,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step133468 : Forces 13 101 11 [1,0,3,10,8,0,7,5,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step209492 : Forces 13 101 12 [1,0,3,0,8,10,7,5,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step209493 : Forces 13 101 12 [1,11,3,0,8,10,7,5,0,9,4,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step209494 : Forces 13 101 12 [1,0,3,11,8,10,7,5,0,9,4,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step209495 : Forces 13 101 12 [1,0,3,0,8,10,7,5,11,9,4,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step133469 : Forces 13 101 11 [1,0,3,0,8,10,7,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step209492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209493⟩, True.intro⟩, step209494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133470 : Forces 13 101 11 [1,0,3,0,8,0,7,5,10,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step73941 : Forces 13 101 10 [1,0,3,0,8,0,7,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step133466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133467⟩, True.intro⟩, step133468⟩, True.intro⟩, step133469⟩, True.intro⟩, True.intro⟩, step133470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34623 : Forces 13 101 9 [1,0,3,0,8,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step73936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73937⟩, True.intro⟩, step73938⟩, True.intro⟩, step73939⟩, True.intro⟩, True.intro⟩, step73940⟩, step73941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73942 : Forces 13 101 10 [1,0,3,0,0,8,7,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step73943 : Forces 13 101 10 [1,9,3,0,0,8,7,5,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step73944 : Forces 13 101 10 [1,0,3,9,0,8,7,5,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step73945 : Forces 13 101 10 [1,0,3,0,9,8,7,5,0,0,4,2] [] Required := by
  refine priced 10006 [(455,p 0x1964c4a0624e292612929120831a3082),(454,p 0x653252812938910830e1882),(909,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step73946 : Forces 13 101 10 [1,0,3,0,0,8,7,5,9,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629044d1883122082),(1,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step73947 : Forces 13 101 10 [1,0,3,0,0,8,7,5,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step34624 : Forces 13 101 9 [1,0,3,0,0,8,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step73942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73943⟩, True.intro⟩, step73944⟩, step73945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73946⟩, step73947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34625 : Forces 13 101 9 [1,0,3,0,0,0,7,5,8,0,4,2] [] Required := by
  refine priced 10000 [(577,p 0x326292314818a3934cf1883162882),(192,p 0x326292314818a3934cd1883162882),(769,p 0x14a50f2c910830e1882),(97,p 0xd2c910830e1882),(96,p 0xd14a50e1882)] ?_
  decide +kernel

theorem step34626 : Forces 13 101 9 [1,0,3,0,0,0,7,5,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step15449 : Forces 13 101 8 [1,0,3,0,0,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step34620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34621⟩, True.intro⟩, step34622⟩, step34623⟩, step34624⟩, True.intro⟩, True.intro⟩, step34625⟩, step34626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34627 : Forces 13 101 9 [1,0,3,0,0,0,0,5,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f1483162882),(1,p 0x3262924d13cd1083122082),(1,p 0x18a5113cd14840e1882)] ?_
  decide +kernel

theorem step34628 : Forces 13 101 9 [1,8,3,0,0,0,0,5,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step34629 : Forces 13 101 9 [1,0,3,8,0,0,0,5,7,0,4,2] [] Required := by
  refine priced 10002 [(34,p 0x3262923148329a6494820a31a3082),(413,p 0x32629231482699e314818a3162882),(653,p 0x32629231482699e314818a3162082),(446,p 0x44f14a50e1882)] ?_
  decide +kernel

theorem step34630 : Forces 13 101 9 [1,0,3,0,8,0,0,5,7,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x32629231482a992628d1883162882),(1,p 0x32629231482a990628d1883162882),(1,p 0xf18c60e1882)] ?_
  decide +kernel

theorem step73948 : Forces 13 101 10 [1,0,3,0,0,8,0,5,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step73949 : Forces 13 101 10 [1,9,3,0,0,8,0,5,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step73950 : Forces 13 101 10 [1,0,3,9,0,8,0,5,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 12 ?_
  decide +kernel

theorem step73951 : Forces 13 101 10 [1,0,3,0,9,8,0,5,7,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728d1883162882),(263,p 0x19314918a41324e610728d1883162882),(264,p 0x19314918a41324e610728d1883122082),(526,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73952 : Forces 13 101 10 [1,0,3,0,0,8,9,5,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629044d1883122082),(1,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step73953 : Forces 13 101 10 [1,0,3,0,0,8,0,5,7,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step34631 : Forces 13 101 9 [1,0,3,0,0,8,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step73948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73949⟩, True.intro⟩, step73950⟩, step73951⟩, True.intro⟩, step73952⟩, True.intro⟩, True.intro⟩, step73953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34632 : Forces 13 101 9 [1,0,3,0,0,0,8,5,7,0,4,2] [] Required := by
  refine priced 10000 [(577,p 0x326292314818a3934cf1883162882),(192,p 0x326292314818a3934cd1883162882),(769,p 0x14a50f2c910830e1882),(97,p 0xd2c910830e1882),(96,p 0xd14a50e1882)] ?_
  decide +kernel

theorem step34633 : Forces 13 101 9 [1,0,3,0,0,0,0,5,7,8,4,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step15450 : Forces 13 101 8 [1,0,3,0,0,0,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step34627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34628⟩, True.intro⟩, step34629⟩, step34630⟩, step34631⟩, step34632⟩, True.intro⟩, True.intro⟩, step34633⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
