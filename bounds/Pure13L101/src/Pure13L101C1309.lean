import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38267 : Forces 13 101 9 [1,0,6,0,4,0,3,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step140847 : Forces 13 101 11 [1,8,6,0,4,0,3,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step140848 : Forces 13 101 11 [1,8,6,10,4,0,3,0,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step140849 : Forces 13 101 11 [1,8,6,0,4,10,3,0,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step218491 : Forces 13 101 12 [1,8,6,0,4,0,3,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step218492 : Forces 13 101 12 [1,8,6,11,4,0,3,10,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step218493 : Forces 13 101 12 [1,8,6,0,4,11,3,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step311597 : Forces 13 101 13 [1,8,6,0,4,0,3,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step311598 : Forces 13 101 13 [1,8,6,12,4,0,3,10,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19314922398a),(1,p 0x19294922398a)] ?_
  decide +kernel

theorem step311599 : Forces 13 101 13 [1,8,6,0,4,12,3,10,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step447449 : Forces 13 101 17 [1,8,6,0,4,0,3,10,11,12,5,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447450 : Forces 13 101 17 [1,8,6,16,4,0,3,10,11,12,5,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step447451 : Forces 13 101 17 [1,8,6,0,4,16,3,10,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step439904 : Forces 13 101 16 [1,8,6,0,4,0,3,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step447449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447450⟩, True.intro⟩, step447451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421468 : Forces 13 101 15 [1,8,6,0,4,0,3,10,11,12,5,2] [] Required := by
  refine advance 0 3 ?_ step439904
  decide +kernel

theorem step382831 : Forces 13 101 14 [1,8,6,0,4,0,3,10,11,12,5,2] [] Required := by
  refine advance 1 3 ?_ step421468
  decide +kernel

theorem step311600 : Forces 13 101 13 [1,8,6,0,4,0,3,10,11,12,5,2] [] Required := by
  refine advance 6 8 ?_ step382831
  decide +kernel

theorem step218494 : Forces 13 101 12 [1,8,6,0,4,0,3,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step311597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311598⟩, True.intro⟩, step311599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311601 : Forces 13 101 13 [1,8,6,0,4,0,3,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step311602 : Forces 13 101 13 [1,8,6,12,4,0,3,10,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step311603 : Forces 13 101 13 [1,8,6,0,4,12,3,10,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step450052 : Forces 13 101 18 [1,8,6,0,4,0,3,10,12,11,5,2] [17] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step450053 : Forces 13 101 18 [1,8,6,17,4,0,3,10,12,11,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step450054 : Forces 13 101 18 [1,8,6,0,4,17,3,10,12,11,5,2] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step447452 : Forces 13 101 17 [1,8,6,0,4,0,3,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step450052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450053⟩, True.intro⟩, step450054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439905 : Forces 13 101 16 [1,8,6,0,4,0,3,10,12,11,5,2] [] Required := by
  refine advance 9 11 ?_ step447452
  decide +kernel

theorem step421469 : Forces 13 101 15 [1,8,6,0,4,0,3,10,12,11,5,2] [] Required := by
  refine advance 0 3 ?_ step439905
  decide +kernel

theorem step382832 : Forces 13 101 14 [1,8,6,0,4,0,3,10,12,11,5,2] [] Required := by
  refine advance 1 3 ?_ step421469
  decide +kernel

theorem step311604 : Forces 13 101 13 [1,8,6,0,4,0,3,10,12,11,5,2] [] Required := by
  refine advance 6 8 ?_ step382832
  decide +kernel

theorem step218495 : Forces 13 101 12 [1,8,6,0,4,0,3,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step311601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311602⟩, True.intro⟩, step311603⟩, True.intro⟩, True.intro⟩, step311604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140850 : Forces 13 101 11 [1,8,6,0,4,0,3,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step218491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218492⟩, True.intro⟩, step218493⟩, True.intro⟩, True.intro⟩, step218494⟩, step218495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218496 : Forces 13 101 12 [1,8,6,0,4,0,3,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218497 : Forces 13 101 12 [1,8,6,11,4,0,3,0,10,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step218498 : Forces 13 101 12 [1,8,6,0,4,11,3,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step218499 : Forces 13 101 12 [1,8,6,0,4,0,3,11,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step218500 : Forces 13 101 12 [1,8,6,0,4,0,3,0,10,11,5,2] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step140851 : Forces 13 101 11 [1,8,6,0,4,0,3,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step218496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218497⟩, True.intro⟩, step218498⟩, True.intro⟩, step218499⟩, True.intro⟩, step218500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140852 : Forces 13 101 11 [1,8,6,0,4,0,3,0,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step80216 : Forces 13 101 10 [1,8,6,0,4,0,3,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step140847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140848⟩, True.intro⟩, step140849⟩, True.intro⟩, step140850⟩, step140851⟩, step140852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38268 : Forces 13 101 9 [1,8,6,0,4,0,3,0,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step80216
  decide +kernel

theorem step38269 : Forces 13 101 9 [1,0,6,8,4,0,3,0,0,0,5,2] [] Required := by
  refine priced 40 [(2,p 0x32cb2620e44831441881cc3162882),(2,p 0x19653250722398a1cc4162882),(1,p 0xcaa992838f1cc5162882)] ?_
  decide +kernel

theorem step80217 : Forces 13 101 10 [1,0,6,0,4,8,3,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step80218 : Forces 13 101 10 [1,9,6,0,4,8,3,0,0,0,5,2] [] Required := by
  refine collision 1 3 4 7 15 ?_
  decide +kernel

theorem step80219 : Forces 13 101 10 [1,0,6,9,4,8,3,0,0,0,5,2] [] Required := by
  refine collision 2 4 4 7 15 ?_
  decide +kernel

theorem step80220 : Forces 13 101 10 [1,0,6,0,4,8,3,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step140853 : Forces 13 101 11 [1,0,6,0,4,8,3,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step140854 : Forces 13 101 11 [1,10,6,0,4,8,3,0,9,0,5,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step140855 : Forces 13 101 11 [1,0,6,10,4,8,3,0,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step140856 : Forces 13 101 11 [1,0,6,0,4,8,3,10,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step140857 : Forces 13 101 11 [1,0,6,0,4,8,3,0,9,10,5,2] [] Required := by
  refine collision 4 7 9 11 15 ?_
  decide +kernel

theorem step80221 : Forces 13 101 10 [1,0,6,0,4,8,3,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step140853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140854⟩, True.intro⟩, step140855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140856⟩, True.intro⟩, step140857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80222 : Forces 13 101 10 [1,0,6,0,4,8,3,0,0,9,5,2] [] Required := by
  refine priced 10003 [(77,p 0xcaa4a0e210610828f1c83162882),(154,p 0xcaa4a0e210610828f1883122082),(77,p 0xca64a0e210610828f1883122082),(923,p 0x653250710830b14830e1882),(77,p 0x653210710830b14830e1882),(1000,p 0x551210710830b10830e1882)] ?_
  decide +kernel

theorem step38270 : Forces 13 101 9 [1,0,6,0,4,8,3,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80218⟩, True.intro⟩, step80219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80220⟩, step80221⟩, step80222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80223 : Forces 13 101 10 [1,0,6,0,4,0,3,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step311605 : Forces 13 101 13 [1,9,6,0,4,0,3,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step311606 : Forces 13 101 13 [1,9,6,12,4,0,3,8,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step311607 : Forces 13 101 13 [1,9,6,0,4,12,3,8,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step382833 : Forces 13 101 14 [1,9,6,0,4,0,3,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step382834 : Forces 13 101 14 [1,9,6,13,4,0,3,8,12,0,5,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step382835 : Forces 13 101 14 [1,9,6,0,4,13,3,8,12,0,5,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step382836 : Forces 13 101 14 [1,9,6,0,4,0,3,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step311608 : Forces 13 101 13 [1,9,6,0,4,0,3,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step382833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382834⟩, True.intro⟩, step382835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382837 : Forces 13 101 14 [1,9,6,0,4,0,3,8,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step382838 : Forces 13 101 14 [1,9,6,13,4,0,3,8,0,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step382839 : Forces 13 101 14 [1,9,6,0,4,13,3,8,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step421470 : Forces 13 101 15 [1,9,6,0,4,0,3,8,13,12,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step421471 : Forces 13 101 15 [1,9,6,14,4,0,3,8,13,12,5,2] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step421472 : Forces 13 101 15 [1,9,6,0,4,14,3,8,13,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step382840 : Forces 13 101 14 [1,9,6,0,4,0,3,8,13,12,5,2] [] Required := by
  refine splitGap ?_ step421470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421471⟩, True.intro⟩, step421472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311609 : Forces 13 101 13 [1,9,6,0,4,0,3,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step382837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382838⟩, True.intro⟩, step382839⟩, True.intro⟩, True.intro⟩, step382840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218501 : Forces 13 101 12 [1,9,6,0,4,0,3,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step311605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311606⟩, True.intro⟩, step311607⟩, True.intro⟩, True.intro⟩, step311608⟩, step311609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140858 : Forces 13 101 11 [1,9,6,0,4,0,3,8,0,0,5,2] [] Required := by
  refine advance 6 8 ?_ step218501
  decide +kernel

theorem step80224 : Forces 13 101 10 [1,9,6,0,4,0,3,8,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step140858
  decide +kernel

theorem step80225 : Forces 13 101 10 [1,0,6,9,4,0,3,8,0,0,5,2] [] Required := by
  refine priced 10004 [(149,p 0x1964c4a0624e4c831441881cc3162882),(373,p 0x1964c4a0624e44831441881cc3162882),(150,p 0x195494a04a4e44831441881cc3162882),(671,p 0x655252812938f18c5122082),(150,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step80226 : Forces 13 101 10 [1,0,6,0,4,9,3,8,0,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x1964c4a0624e312614929320831e3882),(252,p 0x1964c4a0624e312612929120831a3082),(1263,p 0x32992940910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step80227 : Forces 13 101 10 [1,0,6,0,4,0,3,8,9,0,5,2] [] Required := by
  refine priced 9998 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step140859 : Forces 13 101 11 [1,0,6,0,4,0,3,8,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step140860 : Forces 13 101 11 [1,10,6,0,4,0,3,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step140861 : Forces 13 101 11 [1,0,6,10,4,0,3,8,0,9,5,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step140862 : Forces 13 101 11 [1,0,6,0,4,10,3,8,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step140863 : Forces 13 101 11 [1,0,6,0,4,0,3,8,10,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step80228 : Forces 13 101 10 [1,0,6,0,4,0,3,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140860⟩, True.intro⟩, step140861⟩, True.intro⟩, step140862⟩, True.intro⟩, True.intro⟩, step140863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38271 : Forces 13 101 9 [1,0,6,0,4,0,3,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80224⟩, True.intro⟩, step80225⟩, True.intro⟩, step80226⟩, True.intro⟩, True.intro⟩, step80227⟩, step80228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80229 : Forces 13 101 10 [1,0,6,0,4,0,3,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step218502 : Forces 13 101 12 [1,9,6,0,4,0,3,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218503 : Forces 13 101 12 [1,9,6,11,4,0,3,0,8,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step218504 : Forces 13 101 12 [1,9,6,0,4,11,3,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step311610 : Forces 13 101 13 [1,9,6,0,4,0,3,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step311611 : Forces 13 101 13 [1,9,6,12,4,0,3,11,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step311612 : Forces 13 101 13 [1,9,6,0,4,12,3,11,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step311613 : Forces 13 101 13 [1,9,6,0,4,0,3,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step218505 : Forces 13 101 12 [1,9,6,0,4,0,3,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step311610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311611⟩, True.intro⟩, step311612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218506 : Forces 13 101 12 [1,9,6,0,4,0,3,0,8,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step140864 : Forces 13 101 11 [1,9,6,0,4,0,3,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step218502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218503⟩, True.intro⟩, step218504⟩, True.intro⟩, step218505⟩, True.intro⟩, step218506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80230 : Forces 13 101 10 [1,9,6,0,4,0,3,0,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step140864
  decide +kernel

theorem step80231 : Forces 13 101 10 [1,0,6,9,4,0,3,0,8,0,5,2] [] Required := by
  refine priced 10003 [(227,p 0x19314932620e4c931439881cc3162882),(228,p 0x19314932620e4c831439881cc3162882),(227,p 0x193149264a0e4c831439881cc3162882),(341,p 0x64c524992838f1cc5162882),(227,p 0x64b524992838f1cc5162882)] ?_
  decide +kernel

theorem step140865 : Forces 13 101 11 [1,0,6,0,4,9,3,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step140866 : Forces 13 101 11 [1,10,6,0,4,9,3,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 7 16 ?_
  decide +kernel

theorem step140867 : Forces 13 101 11 [1,0,6,10,4,9,3,0,8,0,5,2] [] Required := by
  refine collision 2 4 4 7 16 ?_
  decide +kernel

theorem step140868 : Forces 13 101 11 [1,0,6,0,4,9,3,10,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step140869 : Forces 13 101 11 [1,0,6,0,4,9,3,0,8,10,5,2] [] Required := by
  refine priced 10007 [(74,p 0x32620e310614829320831e3882),(808,p 0x13250710830f18830e1882),(1471,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step80232 : Forces 13 101 10 [1,0,6,0,4,9,3,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step140865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140866⟩, True.intro⟩, step140867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140868⟩, True.intro⟩, step140869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80233 : Forces 13 101 10 [1,0,6,0,4,0,3,9,8,0,5,2] [] Required := by
  refine priced 9998 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step80234 : Forces 13 101 10 [1,0,6,0,4,0,3,0,8,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38272 : Forces 13 101 9 [1,0,6,0,4,0,3,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step80229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80230⟩, True.intro⟩, step80231⟩, True.intro⟩, step80232⟩, True.intro⟩, step80233⟩, True.intro⟩, step80234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80235 : Forces 13 101 10 [1,0,6,0,4,0,3,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step80236 : Forces 13 101 10 [1,9,6,0,4,0,3,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step80237 : Forces 13 101 10 [1,0,6,9,4,0,3,0,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step80238 : Forces 13 101 10 [1,0,6,0,4,9,3,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step140870 : Forces 13 101 11 [1,0,6,0,4,0,3,9,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step421473 : Forces 13 101 15 [1,10,6,0,4,0,3,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421474 : Forces 13 101 15 [1,10,6,14,4,0,3,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step421475 : Forces 13 101 15 [1,10,6,0,4,14,3,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step421476 : Forces 13 101 15 [1,10,6,0,4,0,3,9,14,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(417,p 0x1120c5162906)] ?_
  decide +kernel

theorem step382841 : Forces 13 101 14 [1,10,6,0,4,0,3,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step421473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421474⟩, True.intro⟩, step421475⟩, True.intro⟩, True.intro⟩, step421476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311614 : Forces 13 101 13 [1,10,6,0,4,0,3,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step382841
  decide +kernel

theorem step218507 : Forces 13 101 12 [1,10,6,0,4,0,3,9,0,8,5,2] [] Required := by
  refine advance 6 8 ?_ step311614
  decide +kernel

theorem step140871 : Forces 13 101 11 [1,10,6,0,4,0,3,9,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step218507
  decide +kernel

theorem step140872 : Forces 13 101 11 [1,0,6,10,4,0,3,9,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e44831439881cc3162882),(2,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step140873 : Forces 13 101 11 [1,0,6,0,4,10,3,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step140874 : Forces 13 101 11 [1,0,6,0,4,0,3,9,10,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step80239 : Forces 13 101 10 [1,0,6,0,4,0,3,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step140870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140871⟩, True.intro⟩, step140872⟩, True.intro⟩, step140873⟩, True.intro⟩, True.intro⟩, step140874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80240 : Forces 13 101 10 [1,0,6,0,4,0,3,0,9,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38273 : Forces 13 101 9 [1,0,6,0,4,0,3,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80236⟩, True.intro⟩, step80237⟩, True.intro⟩, step80238⟩, True.intro⟩, step80239⟩, step80240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17188 : Forces 13 101 8 [1,0,6,0,4,0,3,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step38267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38268⟩, True.intro⟩, step38269⟩, True.intro⟩, step38270⟩, True.intro⟩, step38271⟩, step38272⟩, step38273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7942 : Forces 13 101 7 [1,0,6,0,4,0,3,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17188
  decide +kernel

theorem step38274 : Forces 13 101 9 [1,0,0,6,4,0,3,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step218508 : Forces 13 101 12 [1,8,0,6,4,0,3,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218509 : Forces 13 101 12 [1,8,11,6,4,0,3,0,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step218510 : Forces 13 101 12 [1,8,0,6,4,11,3,0,0,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x1965931071483094144a083c718838c2),(1,p 0x19653250710830841442083c518828c2)] ?_
  decide +kernel

theorem step218511 : Forces 13 101 12 [1,8,0,6,4,0,3,11,0,0,5,2] [] Required := by
  refine priced 49 [(2,p 0x1964c4a0624e4c831441883c518828c2),(1,p 0x1964a4a0524e44831441882c518828c2),(1,p 0x1964a4a0524e44831439882c518828c2),(1,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step218512 : Forces 13 101 12 [1,8,0,6,4,0,3,0,11,0,5,2] [] Required := by
  refine priced 9998 [(345,p 0x19314932620e4c931441883c518828c2),(689,p 0x1931492a4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step311615 : Forces 13 101 13 [1,8,0,6,4,0,3,0,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311616 : Forces 13 101 13 [1,8,12,6,4,0,3,0,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step311617 : Forces 13 101 13 [1,8,0,6,4,12,3,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step311618 : Forces 13 101 13 [1,8,0,6,4,0,3,12,0,11,5,2] [] Required := by
  refine priced 9997 [(345,p 0x64c4a0624e4c831441883c518828c2),(345,p 0x64a4a0524e44831441882c518828c2),(344,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step382842 : Forces 13 101 14 [1,8,0,6,4,0,3,0,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step382843 : Forces 13 101 14 [1,8,13,6,4,0,3,0,12,11,5,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step382844 : Forces 13 101 14 [1,8,0,6,4,13,3,0,12,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step382845 : Forces 13 101 14 [1,8,0,6,4,0,3,13,12,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step311619 : Forces 13 101 13 [1,8,0,6,4,0,3,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step382842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382843⟩, True.intro⟩, True.intro⟩, step382844⟩, True.intro⟩, step382845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218513 : Forces 13 101 12 [1,8,0,6,4,0,3,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step311615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311616⟩, True.intro⟩, True.intro⟩, step311617⟩, True.intro⟩, step311618⟩, step311619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140875 : Forces 13 101 11 [1,8,0,6,4,0,3,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step218508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218509⟩, True.intro⟩, True.intro⟩, step218510⟩, True.intro⟩, step218511⟩, step218512⟩, step218513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80241 : Forces 13 101 10 [1,8,0,6,4,0,3,0,0,0,5,2] [] Required := by
  refine advance 3 5 ?_ step140875
  decide +kernel

theorem step38275 : Forces 13 101 9 [1,8,0,6,4,0,3,0,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step80241
  decide +kernel

theorem step38276 : Forces 13 101 9 [1,0,8,6,4,0,3,0,0,0,5,2] [] Required := by
  refine priced 40 [(2,p 0x32cb2620e44831441881cc3162882),(2,p 0x19653250722398a1cc4162882),(1,p 0xcaa992838f1cc5162882)] ?_
  decide +kernel

theorem step38277 : Forces 13 101 9 [1,0,0,6,4,8,3,0,0,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x32cb2620e310614828941089e3882),(909,p 0xcb299283884184922082),(545,p 0x6534c841c38e1882)] ?_
  decide +kernel

theorem step38278 : Forces 13 101 9 [1,0,0,6,4,0,3,8,0,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x32c98940c49c99062883106962882),(1,p 0x32c94940a49c89062883106962882),(2,p 0x32c94940a49c89062883105962882),(1,p 0xb52838a1082)] ?_
  decide +kernel

theorem step38279 : Forces 13 101 9 [1,0,0,6,4,0,3,0,8,0,5,2] [] Required := by
  refine priced 10000 [(357,p 0x32629264c41c99262883107962882),(143,p 0x32629264c41c99062873106962882),(71,p 0x32629254a41c88e62873105962882),(572,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step38280 : Forces 13 101 9 [1,0,0,6,4,0,3,0,0,8,5,2] [] Required := by
  refine priced 10000 [(370,p 0x1964c41c99062883107962882),(371,p 0x1954a41c89062873105962882),(370,p 0x194c941c88e62873105922082),(926,p 0xa1082)] ?_
  decide +kernel

theorem step17189 : Forces 13 101 8 [1,0,0,6,4,0,3,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step38274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38275⟩, step38276⟩, True.intro⟩, True.intro⟩, step38277⟩, True.intro⟩, step38278⟩, step38279⟩, step38280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7943 : Forces 13 101 7 [1,0,0,6,4,0,3,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17189
  decide +kernel

theorem step7944 : Forces 13 101 7 [1,0,0,0,4,6,3,0,0,0,5,2] [] Required := by
  refine priced 10003 [(27,p 0x65964c41c620c31052a79e3882),(303,p 0x65964c41c520c25052279e3882),(494,p 0x32ca64a0e21061e58e1882),(687,p 0x194d321071638e1882),(522,p 0x5494a438a1082)] ?_
  decide +kernel

theorem step38281 : Forces 13 101 9 [1,0,0,0,4,0,3,6,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step38282 : Forces 13 101 9 [1,8,0,0,4,0,3,6,0,0,5,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step140876 : Forces 13 101 11 [1,0,8,0,4,0,3,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step311620 : Forces 13 101 13 [1,10,8,0,4,0,3,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step382846 : Forces 13 101 14 [1,10,8,12,4,0,3,6,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step382847 : Forces 13 101 14 [1,10,8,12,4,13,3,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step382848 : Forces 13 101 14 [1,10,8,12,4,0,3,6,13,0,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step382849 : Forces 13 101 14 [1,10,8,12,4,0,3,6,0,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step311621 : Forces 13 101 13 [1,10,8,12,4,0,3,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step382846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382847⟩, True.intro⟩, True.intro⟩, step382848⟩, step382849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311622 : Forces 13 101 13 [1,10,8,0,4,12,3,6,0,0,5,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step311623 : Forces 13 101 13 [1,10,8,0,4,0,3,6,12,0,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step311624 : Forces 13 101 13 [1,10,8,0,4,0,3,6,0,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step218514 : Forces 13 101 12 [1,10,8,0,4,0,3,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step311620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311621⟩, True.intro⟩, step311622⟩, True.intro⟩, True.intro⟩, step311623⟩, step311624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140877 : Forces 13 101 11 [1,10,8,0,4,0,3,6,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step218514
  decide +kernel

theorem step140878 : Forces 13 101 11 [1,0,8,10,4,0,3,6,0,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(666,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step140879 : Forces 13 101 11 [1,0,8,0,4,10,3,6,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step140880 : Forces 13 101 11 [1,0,8,0,4,0,3,6,10,0,5,2] [] Required := by
  refine priced 51 [(3,p 0x19314918a40c51ca9262912083162882),(1,p 0x19314918a40c51c890628b1483162882)] ?_
  decide +kernel

theorem step140881 : Forces 13 101 11 [1,0,8,0,4,0,3,6,0,10,5,2] [] Required := by
  refine priced 10003 [(702,p 0xc98940c49c99262911c83162882),(175,p 0x94a488e628b14830e1882),(176,p 0x10840a1082)] ?_
  decide +kernel

theorem step80242 : Forces 13 101 10 [1,0,8,0,4,0,3,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step140876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140877⟩, True.intro⟩, step140878⟩, True.intro⟩, step140879⟩, True.intro⟩, True.intro⟩, step140880⟩, step140881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38283 : Forces 13 101 9 [1,0,8,0,4,0,3,6,0,0,5,2] [] Required := by
  refine advance 6 8 ?_ step80242
  decide +kernel

theorem step38284 : Forces 13 101 9 [1,0,0,8,4,0,3,6,0,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x32c98940c49c99062883106962882),(1,p 0x32c94940a49c89062883106962882),(2,p 0x32c94940a49c89062883105962882),(1,p 0xb52838a1082)] ?_
  decide +kernel

theorem step38285 : Forces 13 101 9 [1,0,0,0,4,8,3,6,0,0,5,2] [] Required := by
  refine priced 9999 [(86,p 0x32c98940c49c624c3125268a24082),(29,p 0x32c98940c49c624c2525268a24082),(86,p 0x32c98940c49c624c25251e79e3882),(891,p 0xcb24a5025271a4922082),(431,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step38286 : Forces 13 101 9 [1,0,0,0,4,0,3,6,8,0,5,2] [] Required := by
  refine priced 9997 [(625,p 0x326292314818a39324c5227962882),(208,p 0x326292314818a39324c51a5962882),(1250,p 0x38a1082)] ?_
  decide +kernel

theorem step38287 : Forces 13 101 9 [1,0,0,0,4,0,3,6,0,8,5,2] [] Required := by
  refine priced 9999 [(91,p 0x19312818939320c5227962882),(636,p 0x19312818939320c5226962882),(273,p 0x99294111cc51648e1882),(182,p 0xf18c51638a1082),(1363,p 0x38a1082)] ?_
  decide +kernel

theorem step17190 : Forces 13 101 8 [1,0,0,0,4,0,3,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step38281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38282⟩, step38283⟩, step38284⟩, True.intro⟩, step38285⟩, True.intro⟩, True.intro⟩, step38286⟩, step38287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7945 : Forces 13 101 7 [1,0,0,0,4,0,3,6,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17190
  decide +kernel

end Pure13L101
