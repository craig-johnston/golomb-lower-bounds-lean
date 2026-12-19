import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17394 : Forces 13 101 8 [1,0,0,0,0,0,3,0,0,5,4,2] [7] Required := by
  refine priced 18 [(1,p 0x65925072689e5962882),(1,p 0x65325072279a4922082),(1,p 0x4d321071e69638e1882)] ?_
  decide +kernel

theorem step17395 : Forces 13 101 8 [1,7,0,0,0,0,3,0,0,5,4,2] [] Required := by
  refine priced 10000 [(1111,p 0x32890838f34b24318818c2),(1111,p 0x2a890838f2cb1c318818c2),(2222,p 0x4d121071e59218c6),(1112,p 0x132108162108),(1111,p 0x162108)] ?_
  decide +kernel

theorem step38694 : Forces 13 101 9 [1,0,7,0,0,0,3,0,0,5,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step38695 : Forces 13 101 9 [1,8,7,0,0,0,3,0,0,5,4,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step38696 : Forces 13 101 9 [1,0,7,8,0,0,3,0,0,5,4,2] [] Required := by
  refine priced 10003 [(455,p 0x1964c41c9a239481ca3162882),(454,p 0x194c841c89e314814a3122082),(682,p 0xaa2420e3cb14a40e1882),(454,p 0x26890838f14a50a1082)] ?_
  decide +kernel

theorem step141762 : Forces 13 101 11 [1,0,7,0,8,0,3,0,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step141763 : Forces 13 101 11 [1,10,7,0,8,0,3,0,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step141764 : Forces 13 101 11 [1,0,7,10,8,0,3,0,0,5,4,2] [] Required := by
  refine priced 16 [(1,p 0xcb2620e44831439881cc3162882),(1,p 0x2a890838f1cc50e1882),(1,p 0xaa2420e1cc60e1882)] ?_
  decide +kernel

theorem step141765 : Forces 13 101 11 [1,0,7,0,8,10,3,0,0,5,4,2] [] Required := by
  refine priced 10000 [(357,p 0xcb2620e29061082911c83162882),(714,p 0x651210710830b10830e1882),(358,p 0x551210710830b10830e1882),(714,p 0x2a890838b10830e1882)] ?_
  decide +kernel

theorem step312812 : Forces 13 101 13 [1,0,7,0,8,0,3,10,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step312813 : Forces 13 101 13 [1,12,7,0,8,0,3,10,0,5,4,2] [] Required := by
  refine collision 0 2 6 8 13 ?_
  decide +kernel

theorem step312814 : Forces 13 101 13 [1,0,7,12,8,0,3,10,0,5,4,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e44831439881cc3162882),(1667,p 0x18c60a1082)] ?_
  decide +kernel

theorem step312815 : Forces 13 101 13 [1,0,7,0,8,12,3,10,0,5,4,2] [] Required := by
  refine priced 10006 [(220,p 0x32625031271493111c83162882),(55,p 0x326250312714930f1483122082),(220,p 0x326250312712930f1483122082),(1648,p 0x14948b10830e1882)] ?_
  decide +kernel

theorem step312816 : Forces 13 101 13 [1,0,7,0,8,0,3,10,12,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step219662 : Forces 13 101 12 [1,0,7,0,8,0,3,10,0,5,4,2] [] Required := by
  refine splitGap ?_ step312812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step312813⟩, True.intro⟩, step312814⟩, True.intro⟩, step312815⟩, True.intro⟩, True.intro⟩, step312816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141766 : Forces 13 101 11 [1,0,7,0,8,0,3,10,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step219662
  decide +kernel

theorem step141767 : Forces 13 101 11 [1,0,7,0,8,0,3,0,10,5,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step81117 : Forces 13 101 10 [1,0,7,0,8,0,3,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step141762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141763⟩, True.intro⟩, step141764⟩, True.intro⟩, step141765⟩, True.intro⟩, step141766⟩, step141767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38697 : Forces 13 101 9 [1,0,7,0,8,0,3,0,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step81117
  decide +kernel

theorem step38698 : Forces 13 101 9 [1,0,7,0,0,8,3,0,0,5,4,2] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step38699 : Forces 13 101 9 [1,0,7,0,0,0,3,8,0,5,4,2] [] Required := by
  refine collision 6 8 9 12 11 ?_
  decide +kernel

theorem step38700 : Forces 13 101 9 [1,0,7,0,0,0,3,0,8,5,4,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step17396 : Forces 13 101 8 [1,0,7,0,0,0,3,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step38694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38695⟩, True.intro⟩, step38696⟩, step38697⟩, step38698⟩, True.intro⟩, step38699⟩, step38700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17397 : Forces 13 101 8 [1,0,0,7,0,0,3,0,0,5,4,2] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step38701 : Forces 13 101 9 [1,0,0,0,7,0,3,0,0,5,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step38702 : Forces 13 101 9 [1,8,0,0,7,0,3,0,0,5,4,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step141768 : Forces 13 101 11 [1,0,8,0,7,0,3,0,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step141769 : Forces 13 101 11 [1,10,8,0,7,0,3,0,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step141770 : Forces 13 101 11 [1,0,8,10,7,0,3,0,0,5,4,2] [] Required := by
  refine priced 16 [(1,p 0xcb2620e44831439881cc3162882),(1,p 0x2a890838f1cc50e1882),(1,p 0xaa2420e1cc60e1882)] ?_
  decide +kernel

theorem step141771 : Forces 13 101 11 [1,0,8,0,7,10,3,0,0,5,4,2] [] Required := by
  refine priced 10000 [(357,p 0xcb2620e29061082911c83162882),(714,p 0x651210710830b10830e1882),(358,p 0x551210710830b10830e1882),(714,p 0x2a890838b10830e1882)] ?_
  decide +kernel

theorem step141772 : Forces 13 101 11 [1,0,8,0,7,0,3,10,0,5,4,2] [] Required := by
  refine priced 9998 [(714,p 0xc98940c49c990628f1883162882),(715,p 0x94a4398c10840a1082),(1428,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step141773 : Forces 13 101 11 [1,0,8,0,7,0,3,0,10,5,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step81118 : Forces 13 101 10 [1,0,8,0,7,0,3,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step141768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141769⟩, True.intro⟩, step141770⟩, True.intro⟩, step141771⟩, True.intro⟩, step141772⟩, step141773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38703 : Forces 13 101 9 [1,0,8,0,7,0,3,0,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step81118
  decide +kernel

theorem step141774 : Forces 13 101 11 [1,0,0,8,7,0,3,0,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c99062873105962882),(1,p 0x194c941c88e62863104922082),(1,p 0x9a6420e3c631438e1882)] ?_
  decide +kernel

theorem step141775 : Forces 13 101 11 [1,10,0,8,7,0,3,0,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step141776 : Forces 13 101 11 [1,0,10,8,7,0,3,0,0,5,4,2] [] Required := by
  refine priced 20 [(1,p 0xcb2620e448314398818c3162882),(2,p 0x2e890838f1cc50e1882),(1,p 0x9a2420e1cc60a1082),(1,p 0x9a2420e18c60a1082)] ?_
  decide +kernel

theorem step141777 : Forces 13 101 11 [1,0,0,8,7,10,3,0,0,5,4,2] [] Required := by
  refine priced 10000 [(303,p 0xcae520e21061082884107962882),(606,p 0x32890838841858e1882),(909,p 0x1944841c48a1082),(152,p 0x1544841c48a1082),(454,p 0x1544841c38a1082),(1061,p 0x44841c38a1082)] ?_
  decide +kernel

theorem step141778 : Forces 13 101 11 [1,0,0,8,7,0,3,10,0,5,4,2] [] Required := by
  refine priced 9998 [(714,p 0xc98940c49c99062883107962882),(715,p 0x12948731838a1082),(1428,p 0x38a1082)] ?_
  decide +kernel

theorem step141779 : Forces 13 101 11 [1,0,0,8,7,0,3,0,10,5,4,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step81119 : Forces 13 101 10 [1,0,0,8,7,0,3,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step141774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141775⟩, step141776⟩, True.intro⟩, True.intro⟩, step141777⟩, True.intro⟩, step141778⟩, step141779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38704 : Forces 13 101 9 [1,0,0,8,7,0,3,0,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step81119
  decide +kernel

theorem step38705 : Forces 13 101 9 [1,0,0,0,7,8,3,0,0,5,4,2] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step38706 : Forces 13 101 9 [1,0,0,0,7,0,3,8,0,5,4,2] [] Required := by
  refine collision 6 8 9 12 11 ?_
  decide +kernel

theorem step38707 : Forces 13 101 9 [1,0,0,0,7,0,3,0,8,5,4,2] [] Required := by
  refine priced 10004 [(313,p 0xc98839120c51e5962882),(625,p 0x992838f1cc51e58e1882),(312,p 0x992838f1cc51658e1882),(625,p 0x992838f1cc51648e1882)] ?_
  decide +kernel

theorem step17398 : Forces 13 101 8 [1,0,0,0,7,0,3,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step38701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38702⟩, step38703⟩, step38704⟩, True.intro⟩, step38705⟩, True.intro⟩, step38706⟩, step38707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17399 : Forces 13 101 8 [1,0,0,0,0,7,3,0,0,5,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x32990838841879a48e1882),(1666,p 0x1344841c59238a1082),(1667,p 0x1218c6)] ?_
  decide +kernel

theorem step17400 : Forces 13 101 8 [1,0,0,0,0,0,3,7,0,5,4,2] [] Required := by
  refine priced 9999 [(714,p 0x32625031272689e5962882),(715,p 0x25292259238a1082),(714,p 0x1e59238a1082),(714,p 0x59238a1082),(714,p 0x59218c6)] ?_
  decide +kernel

theorem step17401 : Forces 13 101 8 [1,0,0,0,0,0,3,0,7,5,4,2] [] Required := by
  refine priced 10002 [(455,p 0x1525072279e5922082),(454,p 0x1525072279a58e1882),(455,p 0x1325071e69648e1882),(909,p 0x1321071e69638e1882)] ?_
  decide +kernel

theorem step8086 : Forces 13 101 7 [1,0,0,0,0,0,3,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step17394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17395⟩, step17396⟩, step17397⟩, step17398⟩, step17399⟩, True.intro⟩, step17400⟩, step17401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3124 : Forces 13 101 6 [1,0,0,0,0,0,3,0,0,5,4,2] [] Required := by
  refine advance 10 12 ?_ step8086
  decide +kernel

theorem step959 : Forces 13 101 5 [1,0,0,0,0,0,0,3,0,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x65964c4a09a689e5962882),(1,p 0x6596494a09a279a4922082),(1,p 0x6594c94a089e69638e1882)] ?_
  decide +kernel

theorem step8087 : Forces 13 101 7 [1,4,0,0,0,0,0,3,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb262504d344f2c518828c2),(1,p 0x32cb24a504d13cd24418820c2),(1,p 0x32ca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step17402 : Forces 13 101 8 [1,4,6,0,0,0,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a278a41852082902),(1,p 0x1965925282689e68841842082102),(1,p 0x1965325282279a2908)] ?_
  decide +kernel

theorem step17403 : Forces 13 101 8 [1,4,6,7,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0xcb2c9894134d11ca40a51852882942),(313,p 0x1965529282689a2948),(937,p 0x1965325282279a2948)] ?_
  decide +kernel

theorem step38708 : Forces 13 101 9 [1,4,6,0,7,0,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step38709 : Forces 13 101 9 [1,4,6,8,7,0,0,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c83143988),(1,p 0xcb2c9294134473143188),(1,p 0x6594c94a089e318a)] ?_
  decide +kernel

theorem step81120 : Forces 13 101 10 [1,4,6,0,7,8,0,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839478a41852082902),(1,p 0x6596494a0990730739468841842082102),(1,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step81121 : Forces 13 101 10 [1,4,6,9,7,8,0,3,0,0,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step81122 : Forces 13 101 10 [1,4,6,0,7,8,9,3,0,0,0,2] [] Required := by
  refine priced 16 [(2,p 0xcb2a94940949c58a41842082102),(1,p 0x6594c94a02908),(2,p 0x6554c94a02108)] ?_
  decide +kernel

theorem step81123 : Forces 13 101 10 [1,4,6,0,7,8,0,3,9,0,0,2] [] Required := by
  refine priced 10000 [(395,p 0x32c98a48c520a92730939468c41862083102),(131,p 0x32c98a48c520990730839468c41862083102),(395,p 0x32c98a48c520990730839468a41852082902),(132,p 0xc94a50839c2108),(1052,p 0x64a52841ce),(132,p 0x325294)] ?_
  decide +kernel

theorem step312817 : Forces 13 101 13 [1,4,6,0,7,8,0,3,0,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step312818 : Forces 13 101 13 [1,4,6,12,7,8,0,3,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step312819 : Forces 13 101 13 [1,4,6,0,7,8,12,3,0,9,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step312820 : Forces 13 101 13 [1,4,6,0,7,8,0,3,12,9,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step383556 : Forces 13 101 14 [1,4,6,0,7,8,0,3,0,9,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step383557 : Forces 13 101 14 [1,4,6,13,7,8,0,3,0,9,12,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step383558 : Forces 13 101 14 [1,4,6,0,7,8,13,3,0,9,12,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step383559 : Forces 13 101 14 [1,4,6,0,7,8,0,3,13,9,12,2] [] Required := by
  refine priced 10 [(1,p 0x992730839468c41852082902),(2,p 0x39ce)] ?_
  decide +kernel

theorem step312821 : Forces 13 101 13 [1,4,6,0,7,8,0,3,0,9,12,2] [] Required := by
  refine splitGap ?_ step383556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383557⟩, True.intro⟩, True.intro⟩, step383558⟩, True.intro⟩, step383559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219663 : Forces 13 101 12 [1,4,6,0,7,8,0,3,0,9,0,2] [] Required := by
  refine splitGap ?_ step312817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312818⟩, True.intro⟩, True.intro⟩, step312819⟩, True.intro⟩, step312820⟩, True.intro⟩, step312821⟩, True.intro⟩
  decide +kernel

theorem step141780 : Forces 13 101 11 [1,4,6,0,7,8,0,3,0,9,0,2] [] Required := by
  refine advance 0 3 ?_ step219663
  decide +kernel

theorem step81124 : Forces 13 101 10 [1,4,6,0,7,8,0,3,0,9,0,2] [] Required := by
  refine advance 1 3 ?_ step141780
  decide +kernel

theorem step81125 : Forces 13 101 10 [1,4,6,0,7,8,0,3,0,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step38710 : Forces 13 101 9 [1,4,6,0,7,8,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step81120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81121⟩, True.intro⟩, True.intro⟩, step81122⟩, True.intro⟩, step81123⟩, step81124⟩, step81125⟩, True.intro⟩
  decide +kernel

theorem step38711 : Forces 13 101 9 [1,4,6,0,7,0,8,3,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step38712 : Forces 13 101 9 [1,4,6,0,7,0,0,3,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step81126 : Forces 13 101 10 [1,4,6,0,7,0,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step81127 : Forces 13 101 10 [1,4,6,9,7,0,0,3,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step312822 : Forces 13 101 13 [1,4,6,0,7,9,0,3,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step312823 : Forces 13 101 13 [1,4,6,12,7,9,0,3,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step383560 : Forces 13 101 14 [1,4,6,0,7,9,12,3,0,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step383561 : Forces 13 101 14 [1,4,6,13,7,9,12,3,0,8,0,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step383562 : Forces 13 101 14 [1,4,6,0,7,9,12,3,13,8,0,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step383563 : Forces 13 101 14 [1,4,6,0,7,9,12,3,0,8,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step312824 : Forces 13 101 13 [1,4,6,0,7,9,12,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step383560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383562⟩, True.intro⟩, step383563⟩, True.intro⟩
  decide +kernel

theorem step312825 : Forces 13 101 13 [1,4,6,0,7,9,0,3,12,8,0,2] [] Required := by
  refine priced 20 [(2,p 0x19316a18b48c5a0a92730839468c41852082902),(1,p 0xc5ac41ce)] ?_
  decide +kernel

theorem step383564 : Forces 13 101 14 [1,4,6,0,7,9,0,3,0,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step383565 : Forces 13 101 14 [1,4,6,13,7,9,0,3,0,8,12,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step383566 : Forces 13 101 14 [1,4,6,0,7,9,13,3,0,8,12,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step383567 : Forces 13 101 14 [1,4,6,0,7,9,0,3,13,8,12,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step312826 : Forces 13 101 13 [1,4,6,0,7,9,0,3,0,8,12,2] [] Required := by
  refine splitGap ?_ step383564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383565⟩, True.intro⟩, True.intro⟩, step383566⟩, True.intro⟩, step383567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219664 : Forces 13 101 12 [1,4,6,0,7,9,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step312822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312823⟩, True.intro⟩, True.intro⟩, step312824⟩, True.intro⟩, step312825⟩, True.intro⟩, step312826⟩, True.intro⟩
  decide +kernel

theorem step141781 : Forces 13 101 11 [1,4,6,0,7,9,0,3,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step219664
  decide +kernel

theorem step81128 : Forces 13 101 10 [1,4,6,0,7,9,0,3,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step141781
  decide +kernel

theorem step81129 : Forces 13 101 10 [1,4,6,0,7,0,9,3,0,8,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262d454a4a04a4e44731458a41842082102),(1666,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step81130 : Forces 13 101 10 [1,4,6,0,7,0,0,3,9,8,0,2] [] Required := by
  refine priced 10002 [(411,p 0x3262d4316918b4154c831468c41852082902),(222,p 0x3262d4316918b4134c831468c41852082902),(126,p 0x3262d4316916b41344831468a41852082902),(159,p 0x19316a16b49344831458a41852082902),(601,p 0x3262d445118c5122106),(32,p 0xc98b51118c6122106),(31,p 0x316b22318c),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step81131 : Forces 13 101 10 [1,4,6,0,7,0,0,3,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step38713 : Forces 13 101 9 [1,4,6,0,7,0,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81127⟩, True.intro⟩, step81128⟩, step81129⟩, True.intro⟩, step81130⟩, True.intro⟩, step81131⟩, True.intro⟩
  decide +kernel

theorem step38714 : Forces 13 101 9 [1,4,6,0,7,0,0,3,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step17404 : Forces 13 101 8 [1,4,6,0,7,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38709⟩, True.intro⟩, step38710⟩, step38711⟩, True.intro⟩, step38712⟩, step38713⟩, step38714⟩, True.intro⟩
  decide +kernel

theorem step38715 : Forces 13 101 9 [1,4,6,0,0,7,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step38716 : Forces 13 101 9 [1,4,6,8,0,7,0,3,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0x1965529282641cc3462902946)] ?_
  decide +kernel

theorem step81132 : Forces 13 101 10 [1,4,6,0,8,7,0,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839478a41852082902),(1,p 0x6596494a0990730739468841842082102),(1,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step81133 : Forces 13 101 10 [1,4,6,9,8,7,0,3,0,0,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step81134 : Forces 13 101 10 [1,4,6,0,8,7,9,3,0,0,0,2] [] Required := by
  refine priced 16 [(2,p 0xcb2a94940949c58a41842082102),(1,p 0x6594c94a02908),(2,p 0x6554c94a02108)] ?_
  decide +kernel

theorem step81135 : Forces 13 101 10 [1,4,6,0,8,7,0,3,9,0,0,2] [] Required := by
  refine priced 10000 [(395,p 0x32c98a48c520a92730939468c41862083102),(131,p 0x32c98a48c520990730839468c41862083102),(395,p 0x32c98a48c520990730839468a41852082902),(132,p 0xc94a50839c2108),(1052,p 0x64a52841ce),(132,p 0x325294)] ?_
  decide +kernel

theorem step312827 : Forces 13 101 13 [1,4,6,0,8,7,0,3,0,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step312828 : Forces 13 101 13 [1,4,6,12,8,7,0,3,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step312829 : Forces 13 101 13 [1,4,6,0,8,7,12,3,0,9,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step312830 : Forces 13 101 13 [1,4,6,0,8,7,0,3,12,9,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step383568 : Forces 13 101 14 [1,4,6,0,8,7,0,3,0,9,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step383569 : Forces 13 101 14 [1,4,6,13,8,7,0,3,0,9,12,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step383570 : Forces 13 101 14 [1,4,6,0,8,7,13,3,0,9,12,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step383571 : Forces 13 101 14 [1,4,6,0,8,7,0,3,13,9,12,2] [] Required := by
  refine priced 9997 [(833,p 0xa92730839468c41862083102),(2500,p 0x39ce)] ?_
  decide +kernel

theorem step312831 : Forces 13 101 13 [1,4,6,0,8,7,0,3,0,9,12,2] [] Required := by
  refine splitGap ?_ step383568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383569⟩, True.intro⟩, True.intro⟩, step383570⟩, True.intro⟩, step383571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219665 : Forces 13 101 12 [1,4,6,0,8,7,0,3,0,9,0,2] [] Required := by
  refine splitGap ?_ step312827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312828⟩, True.intro⟩, True.intro⟩, step312829⟩, True.intro⟩, step312830⟩, True.intro⟩, step312831⟩, True.intro⟩
  decide +kernel

theorem step141782 : Forces 13 101 11 [1,4,6,0,8,7,0,3,0,9,0,2] [] Required := by
  refine advance 0 3 ?_ step219665
  decide +kernel

theorem step81136 : Forces 13 101 10 [1,4,6,0,8,7,0,3,0,9,0,2] [] Required := by
  refine advance 1 3 ?_ step141782
  decide +kernel

theorem step81137 : Forces 13 101 10 [1,4,6,0,8,7,0,3,0,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step38717 : Forces 13 101 9 [1,4,6,0,8,7,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step81132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81133⟩, True.intro⟩, True.intro⟩, step81134⟩, True.intro⟩, step81135⟩, step81136⟩, step81137⟩, True.intro⟩
  decide +kernel

theorem step38718 : Forces 13 101 9 [1,4,6,0,0,7,8,3,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step38719 : Forces 13 101 9 [1,4,6,0,0,7,0,3,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step81138 : Forces 13 101 10 [1,4,6,0,0,7,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step81139 : Forces 13 101 10 [1,4,6,9,0,7,0,3,0,8,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step312832 : Forces 13 101 13 [1,4,6,0,9,7,0,3,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step312833 : Forces 13 101 13 [1,4,6,12,9,7,0,3,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step383572 : Forces 13 101 14 [1,4,6,0,9,7,12,3,0,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step383573 : Forces 13 101 14 [1,4,6,13,9,7,12,3,0,8,0,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step383574 : Forces 13 101 14 [1,4,6,0,9,7,12,3,13,8,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step383575 : Forces 13 101 14 [1,4,6,0,9,7,12,3,0,8,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step312834 : Forces 13 101 13 [1,4,6,0,9,7,12,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step383572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383574⟩, True.intro⟩, step383575⟩, True.intro⟩
  decide +kernel

theorem step312835 : Forces 13 101 13 [1,4,6,0,9,7,0,3,12,8,0,2] [] Required := by
  refine priced 20 [(2,p 0x19316a18b48c5a0a92730839468c41852082902),(1,p 0xc5ac41ce)] ?_
  decide +kernel

theorem step383576 : Forces 13 101 14 [1,4,6,0,9,7,0,3,0,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step383577 : Forces 13 101 14 [1,4,6,13,9,7,0,3,0,8,12,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step383578 : Forces 13 101 14 [1,4,6,0,9,7,13,3,0,8,12,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step383579 : Forces 13 101 14 [1,4,6,0,9,7,0,3,13,8,12,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step312836 : Forces 13 101 13 [1,4,6,0,9,7,0,3,0,8,12,2] [] Required := by
  refine splitGap ?_ step383576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383577⟩, True.intro⟩, True.intro⟩, step383578⟩, True.intro⟩, step383579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219666 : Forces 13 101 12 [1,4,6,0,9,7,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step312832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312833⟩, True.intro⟩, True.intro⟩, step312834⟩, True.intro⟩, step312835⟩, True.intro⟩, step312836⟩, True.intro⟩
  decide +kernel

theorem step141783 : Forces 13 101 11 [1,4,6,0,9,7,0,3,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step219666
  decide +kernel

theorem step81140 : Forces 13 101 10 [1,4,6,0,9,7,0,3,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step141783
  decide +kernel

theorem step81141 : Forces 13 101 10 [1,4,6,0,0,7,9,3,0,8,0,2] [] Required := by
  refine priced 10008 [(74,p 0x3262d464c4a0624e31262a89041882084102),(220,p 0x3262d454a4a0524e25262258841842082102),(956,p 0x19316a2a4a5025271e58841842082102),(147,p 0xc98b51525281e58841842082102),(956,p 0x3262d45494a07922106)] ?_
  decide +kernel

theorem step81142 : Forces 13 101 10 [1,4,6,0,0,7,0,3,9,8,0,2] [] Required := by
  refine priced 10002 [(411,p 0x3262d4316918b41524e62268c41852082902),(222,p 0x3262d4316918b41324e62268c41852082902),(126,p 0x3262d4316916b41320e62268a41852082902),(159,p 0x19316a16b49320e62258a41852082902),(601,p 0x3262d44483986922106),(32,p 0xc98b50839c5922106),(31,p 0x18b58839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step81143 : Forces 13 101 10 [1,4,6,0,0,7,0,3,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step38720 : Forces 13 101 9 [1,4,6,0,0,7,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81139⟩, step81140⟩, True.intro⟩, step81141⟩, True.intro⟩, step81142⟩, True.intro⟩, step81143⟩, True.intro⟩
  decide +kernel

theorem step38721 : Forces 13 101 9 [1,4,6,0,0,7,0,3,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step17405 : Forces 13 101 8 [1,4,6,0,0,7,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38716⟩, step38717⟩, True.intro⟩, step38718⟩, True.intro⟩, step38719⟩, step38720⟩, step38721⟩, True.intro⟩
  decide +kernel

theorem step17406 : Forces 13 101 8 [1,4,6,0,0,0,7,3,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step17407 : Forces 13 101 8 [1,4,6,0,0,0,0,3,7,0,0,2] [] Required := by
  refine collision 1 3 7 9 10 ?_
  decide +kernel

theorem step38722 : Forces 13 101 9 [1,4,6,0,0,0,0,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step38723 : Forces 13 101 9 [1,4,6,8,0,0,0,3,0,7,0,2] [] Required := by
  refine priced 9999 [(251,p 0x64c5a8c9894154d118a40c51862882942),(171,p 0x64c5a8c9894134d118a40c51862882942),(251,p 0x64c5a8c94941344f14a40a51852882942),(164,p 0x3262d46494a09a278a520528c2944),(178,p 0xc98b51525282689e2948),(105,p 0xc98b51525282289a2948),(171,p 0x3262d45494a08a2314a),(181,p 0x3262d45494a089e314a),(101,p 0x3262d44c94a089e314a),(4,p 0xc98b5094a489e314a),(177,p 0xc96b5094a489e314a),(321,p 0x18b5894a479a294a)] ?_
  decide +kernel

theorem step81144 : Forces 13 101 10 [1,4,6,0,8,0,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step81145 : Forces 13 101 10 [1,4,6,9,8,0,0,3,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step312837 : Forces 13 101 13 [1,4,6,0,8,9,0,3,0,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step312838 : Forces 13 101 13 [1,4,6,12,8,9,0,3,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step383580 : Forces 13 101 14 [1,4,6,0,8,9,12,3,0,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step383581 : Forces 13 101 14 [1,4,6,13,8,9,12,3,0,7,0,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step383582 : Forces 13 101 14 [1,4,6,0,8,9,12,3,13,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x19316a18b48c5a068a41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step383583 : Forces 13 101 14 [1,4,6,0,8,9,12,3,0,7,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step312839 : Forces 13 101 13 [1,4,6,0,8,9,12,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step383580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383582⟩, True.intro⟩, step383583⟩, True.intro⟩
  decide +kernel

theorem step312840 : Forces 13 101 13 [1,4,6,0,8,9,0,3,12,7,0,2] [] Required := by
  refine priced 20 [(2,p 0x19316a18b48c5a0a92730839468c41852082902),(1,p 0xc5ac41ce)] ?_
  decide +kernel

theorem step383584 : Forces 13 101 14 [1,4,6,0,8,9,0,3,0,7,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step383585 : Forces 13 101 14 [1,4,6,13,8,9,0,3,0,7,12,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step440057 : Forces 13 101 16 [1,4,6,0,8,9,13,3,0,7,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step440058 : Forces 13 101 16 [1,4,6,15,8,9,13,3,0,7,12,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step440059 : Forces 13 101 16 [1,4,6,0,8,9,13,3,15,7,12,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step421785 : Forces 13 101 15 [1,4,6,0,8,9,13,3,0,7,12,2] [] Required := by
  refine splitGap ?_ step440057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383586 : Forces 13 101 14 [1,4,6,0,8,9,13,3,0,7,12,2] [] Required := by
  refine advance 10 12 ?_ step421785
  decide +kernel

theorem step383587 : Forces 13 101 14 [1,4,6,0,8,9,0,3,13,7,12,2] [] Required := by
  refine priced 9999 [(952,p 0xa92730839468c41852082902),(477,p 0x4473982108)] ?_
  decide +kernel

theorem step312841 : Forces 13 101 13 [1,4,6,0,8,9,0,3,0,7,12,2] [] Required := by
  refine splitGap ?_ step383584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383585⟩, True.intro⟩, True.intro⟩, step383586⟩, True.intro⟩, step383587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219667 : Forces 13 101 12 [1,4,6,0,8,9,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step312837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312838⟩, True.intro⟩, True.intro⟩, step312839⟩, True.intro⟩, step312840⟩, True.intro⟩, step312841⟩, True.intro⟩
  decide +kernel

theorem step141784 : Forces 13 101 11 [1,4,6,0,8,9,0,3,0,7,0,2] [] Required := by
  refine advance 0 3 ?_ step219667
  decide +kernel

theorem step81146 : Forces 13 101 10 [1,4,6,0,8,9,0,3,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step141784
  decide +kernel

theorem step81147 : Forces 13 101 10 [1,4,6,0,8,0,9,3,0,7,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262d454a4a04a4e44731458a41842082102),(1666,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step81148 : Forces 13 101 10 [1,4,6,0,8,0,0,3,9,7,0,2] [] Required := by
  refine priced 10002 [(411,p 0x3262d4316918b4154c831468c41852082902),(222,p 0x3262d4316918b4134c831468c41852082902),(126,p 0x3262d4316916b41344831468a41852082902),(159,p 0x19316a16b49344831458a41852082902),(601,p 0x3262d445118c5122106),(32,p 0xc98b51118c6122106),(31,p 0x316b22318c),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step81149 : Forces 13 101 10 [1,4,6,0,8,0,0,3,0,7,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step38724 : Forces 13 101 9 [1,4,6,0,8,0,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81145⟩, True.intro⟩, step81146⟩, step81147⟩, True.intro⟩, step81148⟩, True.intro⟩, step81149⟩, True.intro⟩
  decide +kernel

theorem step81150 : Forces 13 101 10 [1,4,6,0,0,8,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step81151 : Forces 13 101 10 [1,4,6,9,0,8,0,3,0,7,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step312842 : Forces 13 101 13 [1,4,6,0,9,8,0,3,0,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step312843 : Forces 13 101 13 [1,4,6,12,9,8,0,3,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step383588 : Forces 13 101 14 [1,4,6,0,9,8,12,3,0,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step383589 : Forces 13 101 14 [1,4,6,13,9,8,12,3,0,7,0,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step383590 : Forces 13 101 14 [1,4,6,0,9,8,12,3,13,7,0,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step383591 : Forces 13 101 14 [1,4,6,0,9,8,12,3,0,7,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step312844 : Forces 13 101 13 [1,4,6,0,9,8,12,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step383588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383590⟩, True.intro⟩, step383591⟩, True.intro⟩
  decide +kernel

theorem step312845 : Forces 13 101 13 [1,4,6,0,9,8,0,3,12,7,0,2] [] Required := by
  refine priced 20 [(2,p 0x19316a18b48c5a0a92730839468c41852082902),(1,p 0xc5ac41ce)] ?_
  decide +kernel

theorem step383592 : Forces 13 101 14 [1,4,6,0,9,8,0,3,0,7,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step383593 : Forces 13 101 14 [1,4,6,13,9,8,0,3,0,7,12,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step383594 : Forces 13 101 14 [1,4,6,0,9,8,13,3,0,7,12,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step383595 : Forces 13 101 14 [1,4,6,0,9,8,0,3,13,7,12,2] [] Required := by
  refine priced 9999 [(952,p 0xa92730839468c41852082902),(477,p 0x4473982108)] ?_
  decide +kernel

theorem step312846 : Forces 13 101 13 [1,4,6,0,9,8,0,3,0,7,12,2] [] Required := by
  refine splitGap ?_ step383592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383593⟩, True.intro⟩, True.intro⟩, step383594⟩, True.intro⟩, step383595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219668 : Forces 13 101 12 [1,4,6,0,9,8,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step312842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312843⟩, True.intro⟩, True.intro⟩, step312844⟩, True.intro⟩, step312845⟩, True.intro⟩, step312846⟩, True.intro⟩
  decide +kernel

theorem step141785 : Forces 13 101 11 [1,4,6,0,9,8,0,3,0,7,0,2] [] Required := by
  refine advance 0 3 ?_ step219668
  decide +kernel

theorem step81152 : Forces 13 101 10 [1,4,6,0,9,8,0,3,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step141785
  decide +kernel

theorem step81153 : Forces 13 101 10 [1,4,6,0,0,8,9,3,0,7,0,2] [] Required := by
  refine priced 10001 [(1471,p 0x19316a2a525025272258841842082102),(294,p 0xc98b51525281a58841842082102),(588,p 0x3262d45494a06922106),(588,p 0xb5ac294a)] ?_
  decide +kernel

theorem step81154 : Forces 13 101 10 [1,4,6,0,0,8,0,3,9,7,0,2] [] Required := by
  refine priced 10002 [(411,p 0x3262d4316918b41524e62268c41852082902),(222,p 0x3262d4316918b41324e62268c41852082902),(126,p 0x3262d4316916b41320e62268a41852082902),(159,p 0x19316a16b49320e62258a41852082902),(601,p 0x3262d44483986922106),(32,p 0xc98b50839c5922106),(31,p 0x18b58839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step81155 : Forces 13 101 10 [1,4,6,0,0,8,0,3,0,7,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step38725 : Forces 13 101 9 [1,4,6,0,0,8,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81151⟩, step81152⟩, True.intro⟩, step81153⟩, True.intro⟩, step81154⟩, True.intro⟩, step81155⟩, True.intro⟩
  decide +kernel

theorem step38726 : Forces 13 101 9 [1,4,6,0,0,0,8,3,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step38727 : Forces 13 101 9 [1,4,6,0,0,0,0,3,8,7,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step38728 : Forces 13 101 9 [1,4,6,0,0,0,0,3,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step17408 : Forces 13 101 8 [1,4,6,0,0,0,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step38722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38723⟩, step38724⟩, step38725⟩, step38726⟩, True.intro⟩, step38727⟩, True.intro⟩, step38728⟩, True.intro⟩
  decide +kernel

theorem step17409 : Forces 13 101 8 [1,4,6,0,0,0,0,3,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x1525291e6962108)] ?_
  decide +kernel

theorem step8088 : Forces 13 101 7 [1,4,6,0,0,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step17402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17403⟩, step17404⟩, step17405⟩, step17406⟩, True.intro⟩, step17407⟩, step17408⟩, step17409⟩, True.intro⟩
  decide +kernel

theorem step17410 : Forces 13 101 8 [1,4,0,6,0,0,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step17411 : Forces 13 101 8 [1,4,7,6,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0xcb2c9894134d11ca40a51852882942),(313,p 0x1965529282689a2948),(937,p 0x1965325282279a2948)] ?_
  decide +kernel

end Pure13L101
