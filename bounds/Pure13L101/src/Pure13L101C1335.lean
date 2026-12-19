import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38652 : Forces 13 101 9 [1,0,0,0,5,0,3,0,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step141583 : Forces 13 101 11 [1,8,0,0,5,0,3,0,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step312447 : Forces 13 101 13 [1,8,10,0,5,0,3,0,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step421693 : Forces 13 101 15 [1,8,10,12,5,0,3,0,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step421694 : Forces 13 101 15 [1,8,10,12,5,14,3,0,0,7,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step421695 : Forces 13 101 15 [1,8,10,12,5,0,3,14,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step421696 : Forces 13 101 15 [1,8,10,12,5,0,3,0,14,7,4,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step383360 : Forces 13 101 14 [1,8,10,12,5,0,3,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step421693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421694⟩, True.intro⟩, step421695⟩, step421696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312448 : Forces 13 101 13 [1,8,10,12,5,0,3,0,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step383360
  decide +kernel

theorem step312449 : Forces 13 101 13 [1,8,10,0,5,12,3,0,0,7,4,2] [] Required := by
  refine priced 8 [(1,p 0x6532107162106),(1,p 0x134c841c2908),(1,p 0x1344841c2908)] ?_
  decide +kernel

theorem step421697 : Forces 13 101 15 [1,8,10,0,5,0,3,12,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421698 : Forces 13 101 15 [1,8,10,14,5,0,3,12,0,7,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step421699 : Forces 13 101 15 [1,8,10,0,5,14,3,12,0,7,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step447551 : Forces 13 101 17 [1,8,10,0,5,0,3,12,14,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447552 : Forces 13 101 17 [1,8,10,16,5,0,3,12,14,7,4,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step447553 : Forces 13 101 17 [1,8,10,0,5,16,3,12,14,7,4,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step440034 : Forces 13 101 16 [1,8,10,0,5,0,3,12,14,7,4,2] [] Required := by
  refine splitGap ?_ step447551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447552⟩, True.intro⟩, step447553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421700 : Forces 13 101 15 [1,8,10,0,5,0,3,12,14,7,4,2] [] Required := by
  refine advance 6 8 ?_ step440034
  decide +kernel

theorem step383361 : Forces 13 101 14 [1,8,10,0,5,0,3,12,0,7,4,2] [] Required := by
  refine splitGap ?_ step421697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421698⟩, True.intro⟩, step421699⟩, True.intro⟩, True.intro⟩, step421700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312450 : Forces 13 101 13 [1,8,10,0,5,0,3,12,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step383361
  decide +kernel

theorem step312451 : Forces 13 101 13 [1,8,10,0,5,0,3,0,12,7,4,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step219391 : Forces 13 101 12 [1,8,10,0,5,0,3,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step312447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312448⟩, True.intro⟩, step312449⟩, True.intro⟩, step312450⟩, step312451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141584 : Forces 13 101 11 [1,8,10,0,5,0,3,0,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step219391
  decide +kernel

theorem step312452 : Forces 13 101 13 [1,8,0,10,5,0,3,0,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step421701 : Forces 13 101 15 [1,8,12,10,5,0,3,0,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step421702 : Forces 13 101 15 [1,8,12,10,5,14,3,0,0,7,4,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step447554 : Forces 13 101 17 [1,8,12,10,5,0,3,14,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447555 : Forces 13 101 17 [1,8,12,10,5,16,3,14,0,7,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step447556 : Forces 13 101 17 [1,8,12,10,5,0,3,14,16,7,4,2] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step440035 : Forces 13 101 16 [1,8,12,10,5,0,3,14,0,7,4,2] [] Required := by
  refine splitGap ?_ step447554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447555⟩, True.intro⟩, True.intro⟩, step447556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421703 : Forces 13 101 15 [1,8,12,10,5,0,3,14,0,7,4,2] [] Required := by
  refine advance 3 5 ?_ step440035
  decide +kernel

theorem step421704 : Forces 13 101 15 [1,8,12,10,5,0,3,0,14,7,4,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step383362 : Forces 13 101 14 [1,8,12,10,5,0,3,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step421701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421702⟩, True.intro⟩, step421703⟩, step421704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312453 : Forces 13 101 13 [1,8,12,10,5,0,3,0,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step383362
  decide +kernel

theorem step312454 : Forces 13 101 13 [1,8,0,10,5,12,3,0,0,7,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step312455 : Forces 13 101 13 [1,8,0,10,5,0,3,12,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step421705 : Forces 13 101 15 [1,8,0,10,5,0,3,0,12,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step421706 : Forces 13 101 15 [1,8,14,10,5,0,3,0,12,7,4,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step421707 : Forces 13 101 15 [1,8,0,10,5,14,3,0,12,7,4,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step421708 : Forces 13 101 15 [1,8,0,10,5,0,3,14,12,7,4,2] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x731818c6)] ?_
  decide +kernel

theorem step383363 : Forces 13 101 14 [1,8,0,10,5,0,3,0,12,7,4,2] [] Required := by
  refine splitGap ?_ step421705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421706⟩, True.intro⟩, True.intro⟩, step421707⟩, True.intro⟩, step421708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312456 : Forces 13 101 13 [1,8,0,10,5,0,3,0,12,7,4,2] [] Required := by
  refine advance 9 12 ?_ step383363
  decide +kernel

theorem step219392 : Forces 13 101 12 [1,8,0,10,5,0,3,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step312452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312453⟩, True.intro⟩, True.intro⟩, step312454⟩, True.intro⟩, step312455⟩, step312456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141585 : Forces 13 101 11 [1,8,0,10,5,0,3,0,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step219392
  decide +kernel

theorem step141586 : Forces 13 101 11 [1,8,0,0,5,10,3,0,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step141587 : Forces 13 101 11 [1,8,0,0,5,0,3,10,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step141588 : Forces 13 101 11 [1,8,0,0,5,0,3,0,10,7,4,2] [] Required := by
  refine priced 10000 [(441,p 0x64c41c890628f2c518828c2),(1471,p 0x4c841c78e628b24318818c2),(147,p 0x890838f1cc51618c6),(882,p 0x2108)] ?_
  decide +kernel

theorem step80997 : Forces 13 101 10 [1,8,0,0,5,0,3,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step141583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141584⟩, step141585⟩, True.intro⟩, step141586⟩, True.intro⟩, step141587⟩, step141588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38653 : Forces 13 101 9 [1,8,0,0,5,0,3,0,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step80997
  decide +kernel

theorem step80998 : Forces 13 101 10 [1,0,8,0,5,0,3,0,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step312457 : Forces 13 101 13 [1,9,8,0,5,0,3,0,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step312458 : Forces 13 101 13 [1,9,8,12,5,0,3,0,0,7,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step312459 : Forces 13 101 13 [1,9,8,0,5,12,3,0,0,7,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step421709 : Forces 13 101 15 [1,9,8,0,5,0,3,12,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421710 : Forces 13 101 15 [1,9,8,14,5,0,3,12,0,7,4,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step421711 : Forces 13 101 15 [1,9,8,0,5,14,3,12,0,7,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step447557 : Forces 13 101 17 [1,9,8,0,5,0,3,12,14,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447558 : Forces 13 101 17 [1,9,8,16,5,0,3,12,14,7,4,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step447559 : Forces 13 101 17 [1,9,8,0,5,16,3,12,14,7,4,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step440036 : Forces 13 101 16 [1,9,8,0,5,0,3,12,14,7,4,2] [] Required := by
  refine splitGap ?_ step447557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447558⟩, True.intro⟩, step447559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421712 : Forces 13 101 15 [1,9,8,0,5,0,3,12,14,7,4,2] [] Required := by
  refine advance 6 8 ?_ step440036
  decide +kernel

theorem step383364 : Forces 13 101 14 [1,9,8,0,5,0,3,12,0,7,4,2] [] Required := by
  refine splitGap ?_ step421709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421710⟩, True.intro⟩, step421711⟩, True.intro⟩, True.intro⟩, step421712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312460 : Forces 13 101 13 [1,9,8,0,5,0,3,12,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step383364
  decide +kernel

theorem step312461 : Forces 13 101 13 [1,9,8,0,5,0,3,0,12,7,4,2] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step219393 : Forces 13 101 12 [1,9,8,0,5,0,3,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step312457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312458⟩, True.intro⟩, step312459⟩, True.intro⟩, step312460⟩, step312461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141589 : Forces 13 101 11 [1,9,8,0,5,0,3,0,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step219393
  decide +kernel

theorem step80999 : Forces 13 101 10 [1,9,8,0,5,0,3,0,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step141589
  decide +kernel

theorem step81000 : Forces 13 101 10 [1,0,8,9,5,0,3,0,0,7,4,2] [] Required := by
  refine priced 10000 [(185,p 0xcb2620e44831441881cc3162882),(278,p 0xcb2620e448314398818c3162882),(185,p 0xcaa520e448314398818c3162882),(185,p 0x655250722398a1cc4162882),(834,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step81001 : Forces 13 101 10 [1,0,8,0,5,9,3,0,0,7,4,2] [] Required := by
  refine priced 10003 [(77,p 0xcaa4a0e210610828f1c83162882),(154,p 0xcaa4a0e210610828f1883122082),(77,p 0xca64a0e210610828f1883122082),(923,p 0x653250710830b14830e1882),(77,p 0x653210710830b14830e1882),(1000,p 0x551210710830b10830e1882)] ?_
  decide +kernel

theorem step141590 : Forces 13 101 11 [1,0,8,0,5,0,3,9,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step141591 : Forces 13 101 11 [1,10,8,0,5,0,3,9,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step141592 : Forces 13 101 11 [1,0,8,10,5,0,3,9,0,7,4,2] [] Required := by
  refine priced 9998 [(392,p 0x64c4a0624e44831441881cc3162882),(196,p 0x64b4a0524e44831441881cc3162882),(392,p 0x64b4a0524e448314398818c3162882),(1079,p 0xa1082)] ?_
  decide +kernel

theorem step141593 : Forces 13 101 11 [1,0,8,0,5,10,3,9,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step141594 : Forces 13 101 11 [1,0,8,0,5,0,3,9,10,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step81002 : Forces 13 101 10 [1,0,8,0,5,0,3,9,0,7,4,2] [] Required := by
  refine splitGap ?_ step141590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141591⟩, True.intro⟩, step141592⟩, True.intro⟩, step141593⟩, True.intro⟩, True.intro⟩, step141594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81003 : Forces 13 101 10 [1,0,8,0,5,0,3,0,9,7,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38654 : Forces 13 101 9 [1,0,8,0,5,0,3,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step80998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80999⟩, True.intro⟩, step81000⟩, True.intro⟩, step81001⟩, True.intro⟩, step81002⟩, step81003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38655 : Forces 13 101 9 [1,0,0,8,5,0,3,0,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step38656 : Forces 13 101 9 [1,0,0,0,5,8,3,0,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step38657 : Forces 13 101 9 [1,0,0,0,5,0,3,8,0,7,4,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step38658 : Forces 13 101 9 [1,0,0,0,5,0,3,0,8,7,4,2] [] Required := by
  refine priced 10004 [(313,p 0xc98839120c51e5962882),(625,p 0x992838f1cc51e58e1882),(312,p 0x992838f1cc51658e1882),(625,p 0x992838f1cc51648e1882)] ?_
  decide +kernel

theorem step17369 : Forces 13 101 8 [1,0,0,0,5,0,3,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step38652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38653⟩, step38654⟩, step38655⟩, True.intro⟩, step38656⟩, True.intro⟩, step38657⟩, step38658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17370 : Forces 13 101 8 [1,0,0,0,0,5,3,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92838941889e5962882),(1,p 0xcb2992838841879a4922082),(1,p 0x6534c841c69638e1882)] ?_
  decide +kernel

theorem step17371 : Forces 13 101 8 [1,7,0,0,0,5,3,0,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 8 ?_
  decide +kernel

theorem step81004 : Forces 13 101 10 [1,0,7,0,0,5,3,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step219394 : Forces 13 101 12 [1,9,7,0,0,5,3,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step312462 : Forces 13 101 13 [1,9,7,11,0,5,3,0,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step312463 : Forces 13 101 13 [1,9,7,11,12,5,3,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step312464 : Forces 13 101 13 [1,9,7,11,0,5,3,12,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a0394a)] ?_
  decide +kernel

theorem step383365 : Forces 13 101 14 [1,9,7,11,0,5,3,0,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step383366 : Forces 13 101 14 [1,9,7,11,13,5,3,0,12,0,4,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step383367 : Forces 13 101 14 [1,9,7,11,0,5,3,13,12,0,4,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step383368 : Forces 13 101 14 [1,9,7,11,0,5,3,0,12,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step312465 : Forces 13 101 13 [1,9,7,11,0,5,3,0,12,0,4,2] [] Required := by
  refine splitGap ?_ step383365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383366⟩, True.intro⟩, True.intro⟩, step383367⟩, True.intro⟩, step383368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312466 : Forces 13 101 13 [1,9,7,11,0,5,3,0,0,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step219395 : Forces 13 101 12 [1,9,7,11,0,5,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step312462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312463⟩, True.intro⟩, True.intro⟩, step312464⟩, step312465⟩, step312466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219396 : Forces 13 101 12 [1,9,7,0,11,5,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step219397 : Forces 13 101 12 [1,9,7,0,0,5,3,11,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a07922106)] ?_
  decide +kernel

theorem step312467 : Forces 13 101 13 [1,9,7,0,0,5,3,0,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step383369 : Forces 13 101 14 [1,9,7,12,0,5,3,0,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step383370 : Forces 13 101 14 [1,9,7,12,13,5,3,0,11,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step383371 : Forces 13 101 14 [1,9,7,12,0,5,3,13,11,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step383372 : Forces 13 101 14 [1,9,7,12,0,5,3,0,11,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step312468 : Forces 13 101 13 [1,9,7,12,0,5,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step383369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383370⟩, True.intro⟩, True.intro⟩, step383371⟩, True.intro⟩, step383372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312469 : Forces 13 101 13 [1,9,7,0,12,5,3,0,11,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step312470 : Forces 13 101 13 [1,9,7,0,0,5,3,12,11,0,4,2] [] Required := by
  refine priced 3 [(1,p 0xc5287922106)] ?_
  decide +kernel

theorem step312471 : Forces 13 101 13 [1,9,7,0,0,5,3,0,11,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step219398 : Forces 13 101 12 [1,9,7,0,0,5,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step312467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312468⟩, step312469⟩, True.intro⟩, True.intro⟩, step312470⟩, True.intro⟩, step312471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219399 : Forces 13 101 12 [1,9,7,0,0,5,3,0,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step141595 : Forces 13 101 11 [1,9,7,0,0,5,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step219394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219395⟩, step219396⟩, True.intro⟩, True.intro⟩, step219397⟩, step219398⟩, step219399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81005 : Forces 13 101 10 [1,9,7,0,0,5,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141595
  decide +kernel

theorem step141596 : Forces 13 101 11 [1,0,7,9,0,5,3,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step312472 : Forces 13 101 13 [1,10,7,9,0,5,3,0,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step312473 : Forces 13 101 13 [1,10,7,9,12,5,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step312474 : Forces 13 101 13 [1,10,7,9,0,5,3,12,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0xcaa4a5025271e2948)] ?_
  decide +kernel

theorem step383373 : Forces 13 101 14 [1,10,7,9,0,5,3,0,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step383374 : Forces 13 101 14 [1,10,7,9,13,5,3,0,12,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step383375 : Forces 13 101 14 [1,10,7,9,0,5,3,13,12,0,4,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step383376 : Forces 13 101 14 [1,10,7,9,0,5,3,0,12,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step312475 : Forces 13 101 13 [1,10,7,9,0,5,3,0,12,0,4,2] [] Required := by
  refine splitGap ?_ step383373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383374⟩, True.intro⟩, True.intro⟩, step383375⟩, True.intro⟩, step383376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312476 : Forces 13 101 13 [1,10,7,9,0,5,3,0,0,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step219400 : Forces 13 101 12 [1,10,7,9,0,5,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step312472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312473⟩, True.intro⟩, True.intro⟩, step312474⟩, step312475⟩, step312476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141597 : Forces 13 101 11 [1,10,7,9,0,5,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step219400
  decide +kernel

theorem step141598 : Forces 13 101 11 [1,0,7,9,10,5,3,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step141599 : Forces 13 101 11 [1,0,7,9,0,5,3,10,0,0,4,2] [] Required := by
  refine priced 10008 [(455,p 0x1964c4a0624e312626414820a31e3882),(303,p 0xca64a5018a50e1882),(757,p 0xca64a5014a50e1882),(152,p 0x25290a1082)] ?_
  decide +kernel

theorem step141600 : Forces 13 101 11 [1,0,7,9,0,5,3,0,10,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step141601 : Forces 13 101 11 [1,0,7,9,0,5,3,0,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step81006 : Forces 13 101 10 [1,0,7,9,0,5,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step141596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141597⟩, True.intro⟩, True.intro⟩, step141598⟩, True.intro⟩, True.intro⟩, step141599⟩, step141600⟩, step141601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141602 : Forces 13 101 11 [1,0,7,0,9,5,3,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step141603 : Forces 13 101 11 [1,10,7,0,9,5,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step141604 : Forces 13 101 11 [1,0,7,10,9,5,3,0,0,0,4,2] [] Required := by
  refine collision 2 4 4 7 17 ?_
  decide +kernel

theorem step141605 : Forces 13 101 11 [1,0,7,0,9,5,3,10,0,0,4,2] [] Required := by
  refine priced 9996 [(145,p 0x1964c4a0624e31261892932483224082),(72,p 0x1964c4a0624e31261292932483224082),(145,p 0x1964c4a0624e312612929320831a3082),(1377,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step219401 : Forces 13 101 12 [1,0,7,0,9,5,3,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step383377 : Forces 13 101 14 [1,11,7,0,9,5,3,0,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step383378 : Forces 13 101 14 [1,11,7,13,9,5,3,0,10,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step383379 : Forces 13 101 14 [1,11,7,0,9,5,3,13,10,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x64c5246290314718a30b51499041872083902),(2,p 0x192949162106)] ?_
  decide +kernel

theorem step383380 : Forces 13 101 14 [1,11,7,0,9,5,3,0,10,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step312477 : Forces 13 101 13 [1,11,7,0,9,5,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step383377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383379⟩, True.intro⟩, step383380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219402 : Forces 13 101 12 [1,11,7,0,9,5,3,0,10,0,4,2] [] Required := by
  refine advance 0 2 ?_ step312477
  decide +kernel

theorem step219403 : Forces 13 101 12 [1,0,7,11,9,5,3,0,10,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step219404 : Forces 13 101 12 [1,0,7,0,9,5,3,11,10,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step219405 : Forces 13 101 12 [1,0,7,0,9,5,3,0,10,11,4,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step141606 : Forces 13 101 11 [1,0,7,0,9,5,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step219401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219402⟩, True.intro⟩, step219403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219404⟩, True.intro⟩, step219405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141607 : Forces 13 101 11 [1,0,7,0,9,5,3,0,0,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step81007 : Forces 13 101 10 [1,0,7,0,9,5,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step141602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141603⟩, True.intro⟩, step141604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141605⟩, step141606⟩, step141607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81008 : Forces 13 101 10 [1,0,7,0,0,5,3,9,0,0,4,2] [] Required := by
  refine priced 10002 [(152,p 0x32c98940c49c624c55320831e3882),(252,p 0x32c98940c49c624c4d120831a3082),(1263,p 0xca64a5034910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step141608 : Forces 13 101 11 [1,0,7,0,0,5,3,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step312478 : Forces 13 101 13 [1,10,7,0,0,5,3,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step383381 : Forces 13 101 14 [1,10,7,12,0,5,3,0,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step383382 : Forces 13 101 14 [1,10,7,12,13,5,3,0,9,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step383383 : Forces 13 101 14 [1,10,7,12,0,5,3,13,9,0,4,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step383384 : Forces 13 101 14 [1,10,7,12,0,5,3,0,9,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step312479 : Forces 13 101 13 [1,10,7,12,0,5,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step383381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383382⟩, True.intro⟩, True.intro⟩, step383383⟩, True.intro⟩, step383384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312480 : Forces 13 101 13 [1,10,7,0,12,5,3,0,9,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step383385 : Forces 13 101 14 [1,10,7,0,0,5,3,12,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step383386 : Forces 13 101 14 [1,10,7,13,0,5,3,12,9,0,4,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step383387 : Forces 13 101 14 [1,10,7,0,13,5,3,12,9,0,4,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step383388 : Forces 13 101 14 [1,10,7,0,0,5,3,12,9,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step312481 : Forces 13 101 13 [1,10,7,0,0,5,3,12,9,0,4,2] [] Required := by
  refine splitGap ?_ step383385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383386⟩, step383387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312482 : Forces 13 101 13 [1,10,7,0,0,5,3,0,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step219406 : Forces 13 101 12 [1,10,7,0,0,5,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step312478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312479⟩, step312480⟩, True.intro⟩, True.intro⟩, step312481⟩, True.intro⟩, step312482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141609 : Forces 13 101 11 [1,10,7,0,0,5,3,0,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step219406
  decide +kernel

theorem step141610 : Forces 13 101 11 [1,0,7,10,0,5,3,0,9,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step219407 : Forces 13 101 12 [1,0,7,0,10,5,3,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step219408 : Forces 13 101 12 [1,11,7,0,10,5,3,0,9,0,4,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step219409 : Forces 13 101 12 [1,0,7,11,10,5,3,0,9,0,4,2] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step219410 : Forces 13 101 12 [1,0,7,0,10,5,3,11,9,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48b1483122082),(1,p 0xc94a48b14830e1882)] ?_
  decide +kernel

theorem step219411 : Forces 13 101 12 [1,0,7,0,10,5,3,0,9,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step141611 : Forces 13 101 11 [1,0,7,0,10,5,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step219407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219408⟩, True.intro⟩, step219409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219410⟩, True.intro⟩, step219411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141612 : Forces 13 101 11 [1,0,7,0,0,5,3,10,9,0,4,2] [] Required := by
  refine priced 10006 [(132,p 0x19314918a40c51c628c55320831e3882),(394,p 0x32629244d1083122082),(658,p 0x3262923cd1083122082),(395,p 0x3252923cb10830e1882)] ?_
  decide +kernel

theorem step141613 : Forces 13 101 11 [1,0,7,0,0,5,3,0,9,10,4,2] [] Required := by
  refine priced 10004 [(88,p 0x64c41c620c4cf1c83162882),(965,p 0x4c941c420c3cd1083122082),(175,p 0x4c941c420c3cd10830e1882),(526,p 0x4c841c420c3cd10830e1882),(176,p 0x4c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step81009 : Forces 13 101 10 [1,0,7,0,0,5,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step141608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141609⟩, True.intro⟩, step141610⟩, step141611⟩, True.intro⟩, True.intro⟩, step141612⟩, True.intro⟩, step141613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141614 : Forces 13 101 11 [1,0,7,0,0,5,3,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step141615 : Forces 13 101 11 [1,10,7,0,0,5,3,0,0,9,4,2] [] Required := by
  refine priced 8 [(1,p 0xca64a0e21061e68841842082102),(1,p 0x2a89083884187922106)] ?_
  decide +kernel

theorem step219412 : Forces 13 101 12 [1,0,7,10,0,5,3,0,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250622394814a3162882),(1,p 0x653250710830f18a4122082),(1,p 0x26990838d14a40e1882)] ?_
  decide +kernel

theorem step219413 : Forces 13 101 12 [1,11,7,10,0,5,3,0,0,9,4,2] [] Required := by
  refine priced 16 [(2,p 0xca64a0e21061e3148),(1,p 0xaa2420e21061e2948),(1,p 0x2a8908388418314a)] ?_
  decide +kernel

theorem step219414 : Forces 13 101 12 [1,0,7,10,11,5,3,0,0,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c2105162882),(1,p 0xca64a0e2106122082),(1,p 0x4d321070e1882)] ?_
  decide +kernel

theorem step219415 : Forces 13 101 12 [1,0,7,10,0,5,3,11,0,9,4,2] [] Required := by
  refine priced 10006 [(385,p 0x64c4a0624e31262241481ca3122082),(2884,p 0x4a5218a50a1082),(962,p 0x25290a1082)] ?_
  decide +kernel

theorem step219416 : Forces 13 101 12 [1,0,7,10,0,5,3,0,11,9,4,2] [] Required := by
  refine priced 4 [(1,p 0x13210710830f14a40e1882)] ?_
  decide +kernel

theorem step141616 : Forces 13 101 11 [1,0,7,10,0,5,3,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step219412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219413⟩, True.intro⟩, True.intro⟩, step219414⟩, True.intro⟩, True.intro⟩, step219415⟩, step219416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141617 : Forces 13 101 11 [1,0,7,0,10,5,3,0,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step141618 : Forces 13 101 11 [1,0,7,0,0,5,3,10,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step141619 : Forces 13 101 11 [1,0,7,0,0,5,3,0,10,9,4,2] [] Required := by
  refine priced 10004 [(88,p 0x64c41c620c4cf1c83162882),(965,p 0x4c941c420c3cd1083122082),(175,p 0x4c941c420c3cd10830e1882),(526,p 0x4c841c420c3cd10830e1882),(176,p 0x4c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step81010 : Forces 13 101 10 [1,0,7,0,0,5,3,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step141614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141615⟩, True.intro⟩, step141616⟩, step141617⟩, True.intro⟩, True.intro⟩, step141618⟩, step141619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38659 : Forces 13 101 9 [1,0,7,0,0,5,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step81004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81005⟩, True.intro⟩, step81006⟩, step81007⟩, True.intro⟩, True.intro⟩, step81008⟩, step81009⟩, step81010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17372 : Forces 13 101 8 [1,0,7,0,0,5,3,0,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step38659
  decide +kernel

end Pure13L101
