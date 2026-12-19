import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42973 : Forces 13 101 9 [1,0,0,0,7,0,4,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step231998 : Forces 13 101 12 [1,8,0,0,7,0,4,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step326591 : Forces 13 101 13 [1,8,11,0,7,0,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step326592 : Forces 13 101 13 [1,8,11,12,7,0,4,6,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step326593 : Forces 13 101 13 [1,8,11,0,7,12,4,6,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step392874 : Forces 13 101 14 [1,8,11,0,7,0,4,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step392875 : Forces 13 101 14 [1,8,11,13,7,0,4,6,12,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step392876 : Forces 13 101 14 [1,8,11,0,7,13,4,6,12,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step392877 : Forces 13 101 14 [1,8,11,0,7,0,4,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326594 : Forces 13 101 13 [1,8,11,0,7,0,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step392874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392875⟩, True.intro⟩, step392876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392878 : Forces 13 101 14 [1,8,11,0,7,0,4,6,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step392879 : Forces 13 101 14 [1,8,11,13,7,0,4,6,0,12,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step392880 : Forces 13 101 14 [1,8,11,0,7,13,4,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step392881 : Forces 13 101 14 [1,8,11,0,7,0,4,6,13,12,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step326595 : Forces 13 101 13 [1,8,11,0,7,0,4,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step392878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392879⟩, True.intro⟩, step392880⟩, True.intro⟩, True.intro⟩, step392881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231999 : Forces 13 101 12 [1,8,11,0,7,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326592⟩, True.intro⟩, step326593⟩, True.intro⟩, True.intro⟩, step326594⟩, step326595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326596 : Forces 13 101 13 [1,8,0,11,7,0,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step392882 : Forces 13 101 14 [1,8,12,11,7,0,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392883 : Forces 13 101 14 [1,8,12,11,7,13,4,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step392884 : Forces 13 101 14 [1,8,12,11,7,0,4,6,13,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step392885 : Forces 13 101 14 [1,8,12,11,7,0,4,6,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step326597 : Forces 13 101 13 [1,8,12,11,7,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392883⟩, True.intro⟩, True.intro⟩, step392884⟩, step392885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392886 : Forces 13 101 14 [1,8,0,11,7,12,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step392887 : Forces 13 101 14 [1,8,13,11,7,12,4,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step392888 : Forces 13 101 14 [1,8,0,11,7,12,4,6,13,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step392889 : Forces 13 101 14 [1,8,0,11,7,12,4,6,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step326598 : Forces 13 101 13 [1,8,0,11,7,12,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392888⟩, step392889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326599 : Forces 13 101 13 [1,8,0,11,7,0,4,6,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step392890 : Forces 13 101 14 [1,8,0,11,7,0,4,6,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step427474 : Forces 13 101 15 [1,8,13,11,7,0,4,6,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step427475 : Forces 13 101 15 [1,8,13,11,7,14,4,6,0,12,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step427476 : Forces 13 101 15 [1,8,13,11,7,0,4,6,14,12,3,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step392891 : Forces 13 101 14 [1,8,13,11,7,0,4,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step427474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427475⟩, True.intro⟩, True.intro⟩, step427476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392892 : Forces 13 101 14 [1,8,0,11,7,13,4,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step392893 : Forces 13 101 14 [1,8,0,11,7,0,4,6,13,12,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step326600 : Forces 13 101 13 [1,8,0,11,7,0,4,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step392890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392891⟩, True.intro⟩, True.intro⟩, step392892⟩, True.intro⟩, True.intro⟩, step392893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232000 : Forces 13 101 12 [1,8,0,11,7,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326597⟩, True.intro⟩, True.intro⟩, step326598⟩, True.intro⟩, True.intro⟩, step326599⟩, step326600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326601 : Forces 13 101 13 [1,8,0,0,7,11,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step326602 : Forces 13 101 13 [1,8,12,0,7,11,4,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step392894 : Forces 13 101 14 [1,8,0,12,7,11,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step392895 : Forces 13 101 14 [1,8,13,12,7,11,4,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step392896 : Forces 13 101 14 [1,8,0,12,7,11,4,6,13,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step392897 : Forces 13 101 14 [1,8,0,12,7,11,4,6,0,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step326603 : Forces 13 101 13 [1,8,0,12,7,11,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392896⟩, step392897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326604 : Forces 13 101 13 [1,8,0,0,7,11,4,6,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step326605 : Forces 13 101 13 [1,8,0,0,7,11,4,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step232001 : Forces 13 101 12 [1,8,0,0,7,11,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326602⟩, step326603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326604⟩, step326605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232002 : Forces 13 101 12 [1,8,0,0,7,0,4,6,11,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262913c518828c2),(416,p 0x19314918a40c51c99262912c518828c2)] ?_
  decide +kernel

theorem step326606 : Forces 13 101 13 [1,8,0,0,7,0,4,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step392898 : Forces 13 101 14 [1,8,12,0,7,0,4,6,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step392899 : Forces 13 101 14 [1,8,12,13,7,0,4,6,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step392900 : Forces 13 101 14 [1,8,12,0,7,13,4,6,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step392901 : Forces 13 101 14 [1,8,12,0,7,0,4,6,13,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step326607 : Forces 13 101 13 [1,8,12,0,7,0,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step392898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392899⟩, True.intro⟩, step392900⟩, True.intro⟩, True.intro⟩, step392901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392902 : Forces 13 101 14 [1,8,0,12,7,0,4,6,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step442683 : Forces 13 101 16 [1,8,13,12,7,0,4,6,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step442684 : Forces 13 101 16 [1,8,13,12,7,15,4,6,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step442685 : Forces 13 101 16 [1,8,13,12,7,0,4,6,15,11,3,2] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step427477 : Forces 13 101 15 [1,8,13,12,7,0,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step442683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442684⟩, True.intro⟩, True.intro⟩, step442685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392903 : Forces 13 101 14 [1,8,13,12,7,0,4,6,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427477
  decide +kernel

theorem step442686 : Forces 13 101 16 [1,8,0,12,7,13,4,6,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442687 : Forces 13 101 16 [1,8,15,12,7,13,4,6,0,11,3,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step442688 : Forces 13 101 16 [1,8,0,12,7,13,4,6,15,11,3,2] [] Required := by
  refine collision 3 6 7 10 32 ?_
  decide +kernel

theorem step427478 : Forces 13 101 15 [1,8,0,12,7,13,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step442686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392904 : Forces 13 101 14 [1,8,0,12,7,13,4,6,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427478
  decide +kernel

theorem step392905 : Forces 13 101 14 [1,8,0,12,7,0,4,6,13,11,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step326608 : Forces 13 101 13 [1,8,0,12,7,0,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step392902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392903⟩, True.intro⟩, True.intro⟩, step392904⟩, True.intro⟩, True.intro⟩, step392905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326609 : Forces 13 101 13 [1,8,0,0,7,12,4,6,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step326610 : Forces 13 101 13 [1,8,0,0,7,0,4,6,12,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step232003 : Forces 13 101 12 [1,8,0,0,7,0,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step326606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326607⟩, step326608⟩, True.intro⟩, step326609⟩, True.intro⟩, True.intro⟩, step326610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151818 : Forces 13 101 11 [1,8,0,0,7,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step231998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231999⟩, step232000⟩, True.intro⟩, step232001⟩, True.intro⟩, True.intro⟩, step232002⟩, step232003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89265 : Forces 13 101 10 [1,8,0,0,7,0,4,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151818
  decide +kernel

theorem step42974 : Forces 13 101 9 [1,8,0,0,7,0,4,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89265
  decide +kernel

theorem step89266 : Forces 13 101 10 [1,0,8,0,7,0,4,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step89267 : Forces 13 101 10 [1,9,8,0,7,0,4,6,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step232004 : Forces 13 101 12 [1,0,8,9,7,0,4,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step392906 : Forces 13 101 14 [1,11,8,9,7,0,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392907 : Forces 13 101 14 [1,11,8,9,7,13,4,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step392908 : Forces 13 101 14 [1,11,8,9,7,0,4,6,13,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step392909 : Forces 13 101 14 [1,11,8,9,7,0,4,6,0,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step326611 : Forces 13 101 13 [1,11,8,9,7,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392907⟩, True.intro⟩, True.intro⟩, step392908⟩, step392909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232005 : Forces 13 101 12 [1,11,8,9,7,0,4,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step326611
  decide +kernel

theorem step232006 : Forces 13 101 12 [1,0,8,9,7,11,4,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step232007 : Forces 13 101 12 [1,0,8,9,7,0,4,6,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step232008 : Forces 13 101 12 [1,0,8,9,7,0,4,6,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step151819 : Forces 13 101 11 [1,0,8,9,7,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step232004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step232005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232006⟩, True.intro⟩, True.intro⟩, step232007⟩, step232008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89268 : Forces 13 101 10 [1,0,8,9,7,0,4,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151819
  decide +kernel

theorem step89269 : Forces 13 101 10 [1,0,8,0,7,9,4,6,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step89270 : Forces 13 101 10 [1,0,8,0,7,0,4,6,9,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step232009 : Forces 13 101 12 [1,0,8,0,7,0,4,6,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step232010 : Forces 13 101 12 [1,11,8,0,7,0,4,6,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step232011 : Forces 13 101 12 [1,0,8,11,7,0,4,6,0,9,3,2] [] Required := by
  refine priced 10000 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60e1882),(714,p 0xa1082)] ?_
  decide +kernel

theorem step232012 : Forces 13 101 12 [1,0,8,0,7,11,4,6,0,9,3,2] [] Required := by
  refine priced 9998 [(333,p 0x64c4a0624e25261292911c83162882),(667,p 0x192d2812938d14830e1882),(2333,p 0x10840a1082)] ?_
  decide +kernel

theorem step232013 : Forces 13 101 12 [1,0,8,0,7,0,4,6,11,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step151820 : Forces 13 101 11 [1,0,8,0,7,0,4,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step232009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step232010⟩, True.intro⟩, step232011⟩, True.intro⟩, step232012⟩, True.intro⟩, True.intro⟩, step232013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89271 : Forces 13 101 10 [1,0,8,0,7,0,4,6,0,9,3,2] [] Required := by
  refine advance 6 8 ?_ step151820
  decide +kernel

theorem step42975 : Forces 13 101 9 [1,0,8,0,7,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step89266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89267⟩, True.intro⟩, step89268⟩, True.intro⟩, step89269⟩, True.intro⟩, True.intro⟩, step89270⟩, step89271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89272 : Forces 13 101 10 [1,0,0,8,7,0,4,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step89273 : Forces 13 101 10 [1,9,0,8,7,0,4,6,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step232014 : Forces 13 101 12 [1,0,9,8,7,0,4,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step392910 : Forces 13 101 14 [1,11,9,8,7,0,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392911 : Forces 13 101 14 [1,11,9,8,7,13,4,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step392912 : Forces 13 101 14 [1,11,9,8,7,0,4,6,13,0,3,2] [] Required := by
  refine priced 10004 [(217,p 0x19314918a40c51c99262883103986),(435,p 0x19314918a40c51c99062883103186),(218,p 0x19314918a40a51c99062883103186)] ?_
  decide +kernel

theorem step427479 : Forces 13 101 15 [1,11,9,8,7,0,4,6,0,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step427480 : Forces 13 101 15 [1,11,9,8,7,14,4,6,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step427481 : Forces 13 101 15 [1,11,9,8,7,0,4,6,14,13,3,2] [] Required := by
  refine collision 0 5 7 11 36 ?_
  decide +kernel

theorem step392913 : Forces 13 101 14 [1,11,9,8,7,0,4,6,0,13,3,2] [] Required := by
  refine splitGap ?_ step427479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427480⟩, True.intro⟩, True.intro⟩, step427481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326612 : Forces 13 101 13 [1,11,9,8,7,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392911⟩, True.intro⟩, True.intro⟩, step392912⟩, step392913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232015 : Forces 13 101 12 [1,11,9,8,7,0,4,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step326612
  decide +kernel

theorem step232016 : Forces 13 101 12 [1,0,9,8,7,11,4,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step232017 : Forces 13 101 12 [1,0,9,8,7,0,4,6,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step232018 : Forces 13 101 12 [1,0,9,8,7,0,4,6,0,11,3,2] [] Required := by
  refine priced 10000 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60e1882),(714,p 0xa1082)] ?_
  decide +kernel

theorem step151821 : Forces 13 101 11 [1,0,9,8,7,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step232014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step232015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232016⟩, True.intro⟩, True.intro⟩, step232017⟩, step232018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89274 : Forces 13 101 10 [1,0,9,8,7,0,4,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151821
  decide +kernel

theorem step89275 : Forces 13 101 10 [1,0,0,8,7,9,4,6,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step89276 : Forces 13 101 10 [1,0,0,8,7,0,4,6,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step89277 : Forces 13 101 10 [1,0,0,8,7,0,4,6,0,9,3,2] [] Required := by
  refine priced 9998 [(833,p 0xc98940c49c89062883106962882),(1667,p 0x631838a1082)] ?_
  decide +kernel

theorem step42976 : Forces 13 101 9 [1,0,0,8,7,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step89272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89273⟩, step89274⟩, True.intro⟩, True.intro⟩, step89275⟩, True.intro⟩, True.intro⟩, step89276⟩, step89277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42977 : Forces 13 101 9 [1,0,0,0,7,8,4,6,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step42978 : Forces 13 101 9 [1,0,0,0,7,0,4,6,8,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0x326292314818a39324c5227962882),(277,p 0x326292314818a39324c51e5962882),(1389,p 0x38a1082)] ?_
  decide +kernel

theorem step42979 : Forces 13 101 9 [1,0,0,0,7,0,4,6,0,8,3,2] [] Required := by
  refine priced 9998 [(769,p 0x19312818939320c5226962882),(769,p 0x1cc61238a1082),(1154,p 0x38a1082)] ?_
  decide +kernel

theorem step19281 : Forces 13 101 8 [1,0,0,0,7,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step42973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42974⟩, step42975⟩, step42976⟩, True.intro⟩, step42977⟩, True.intro⟩, True.intro⟩, step42978⟩, step42979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42980 : Forces 13 101 9 [1,0,0,0,0,7,4,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812938949889e5962882),(1,p 0x32c92940949c79a4922082),(1,p 0x194c94a069638e1882)] ?_
  decide +kernel

theorem step42981 : Forces 13 101 9 [1,8,0,0,0,7,4,6,0,0,3,2] [] Required := by
  refine priced 2 [(1,p 0x5c94a459218c6),(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step42982 : Forces 13 101 9 [1,0,8,0,0,7,4,6,0,0,3,2] [] Required := by
  refine priced 9998 [(333,p 0x32c98940c49c624c4d120831a3082),(1000,p 0x194c94a04a4e34b10830e1882),(667,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step89278 : Forces 13 101 10 [1,0,0,8,0,7,4,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step89279 : Forces 13 101 10 [1,9,0,8,0,7,4,6,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step89280 : Forces 13 101 10 [1,0,9,8,0,7,4,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step89281 : Forces 13 101 10 [1,0,0,8,9,7,4,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step89282 : Forces 13 101 10 [1,0,0,8,0,7,4,6,9,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89283 : Forces 13 101 10 [1,0,0,8,0,7,4,6,0,9,3,2] [] Required := by
  refine priced 10006 [(455,p 0xc98940c49c524c4482906922082),(909,p 0x4a5234529048a1082),(1818,p 0x12948529448a1082),(909,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step42983 : Forces 13 101 9 [1,0,0,8,0,7,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step89278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89279⟩, step89280⟩, True.intro⟩, step89281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89282⟩, step89283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42984 : Forces 13 101 9 [1,0,0,0,8,7,4,6,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step42985 : Forces 13 101 9 [1,0,0,0,0,7,4,6,8,0,3,2] [] Required := by
  refine priced 10003 [(143,p 0x326292314818a38c5189a679a3082),(1000,p 0xc98a48a52089a4922082),(143,p 0x64c52479a4922082),(857,p 0x59238a1082)] ?_
  decide +kernel

theorem step42986 : Forces 13 101 9 [1,0,0,0,0,7,4,6,0,8,3,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step19282 : Forces 13 101 8 [1,0,0,0,0,7,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step42980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42981⟩, step42982⟩, step42983⟩, step42984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42985⟩, step42986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19283 : Forces 13 101 8 [1,0,0,0,0,0,4,6,7,0,3,2] [] Required := by
  refine priced 9998 [(263,p 0x64c52462903147269a26962882),(263,p 0x64c524629031472699e5962882),(263,p 0x64c524629031472689e5922082),(527,p 0x294a1e59248e1882),(395,p 0x1e59238a1082),(657,p 0x59238a1082)] ?_
  decide +kernel

theorem step19284 : Forces 13 101 8 [1,0,0,0,0,0,4,6,0,7,3,2] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step19285 : Forces 13 101 8 [1,0,0,0,0,0,4,0,6,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

end Pure13L101
