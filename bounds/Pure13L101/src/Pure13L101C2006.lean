import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96934 : Forces 13 101 10 [3,1,0,0,6,0,0,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step96935 : Forces 13 101 10 [3,1,9,0,6,0,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step96936 : Forces 13 101 10 [3,1,0,9,6,0,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step96937 : Forces 13 101 10 [3,1,0,0,6,9,0,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step162198 : Forces 13 101 11 [3,1,0,0,6,0,9,0,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step162199 : Forces 13 101 11 [3,1,10,0,6,0,9,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xca6420e3c731458841842082102),(1,p 0xaa2420e3c63142908),(2,p 0x2689083863182108)] ?_
  decide +kernel

theorem step247692 : Forces 13 101 12 [3,1,0,10,6,0,9,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step247693 : Forces 13 101 12 [3,1,11,10,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step344230 : Forces 13 101 13 [3,1,0,10,6,11,9,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step344231 : Forces 13 101 13 [3,1,12,10,6,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431113 : Forces 13 101 15 [3,1,0,10,6,11,9,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431114 : Forces 13 101 15 [3,1,14,10,6,11,9,12,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431115 : Forces 13 101 15 [3,1,0,10,6,11,9,12,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step401652 : Forces 13 101 14 [3,1,0,10,6,11,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step431113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344232 : Forces 13 101 13 [3,1,0,10,6,11,9,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401652
  decide +kernel

theorem step344233 : Forces 13 101 13 [3,1,0,10,6,11,9,0,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step247694 : Forces 13 101 12 [3,1,0,10,6,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step344230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344232⟩, step344233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344234 : Forces 13 101 13 [3,1,0,10,6,0,9,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step344235 : Forces 13 101 13 [3,1,12,10,6,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431116 : Forces 13 101 15 [3,1,0,10,6,12,9,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431117 : Forces 13 101 15 [3,1,14,10,6,12,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431118 : Forces 13 101 15 [3,1,0,10,6,12,9,11,14,8,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step401653 : Forces 13 101 14 [3,1,0,10,6,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step431116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344236 : Forces 13 101 13 [3,1,0,10,6,12,9,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401653
  decide +kernel

theorem step344237 : Forces 13 101 13 [3,1,0,10,6,0,9,11,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step247695 : Forces 13 101 12 [3,1,0,10,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step344234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344235⟩, True.intro⟩, True.intro⟩, step344236⟩, True.intro⟩, True.intro⟩, step344237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344238 : Forces 13 101 13 [3,1,0,10,6,0,9,0,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step344239 : Forces 13 101 13 [3,1,12,10,6,0,9,0,11,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431119 : Forces 13 101 15 [3,1,0,10,6,12,9,0,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step431120 : Forces 13 101 15 [3,1,14,10,6,12,9,0,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450484 : Forces 13 101 18 [3,1,0,10,6,12,9,14,11,8,5,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450485 : Forces 13 101 18 [3,1,17,10,6,12,9,14,11,8,5,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step449090 : Forces 13 101 17 [3,1,0,10,6,12,9,14,11,8,5,2] [] Required := by
  refine splitGap ?_ step450484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444053 : Forces 13 101 16 [3,1,0,10,6,12,9,14,11,8,5,2] [] Required := by
  refine advance 3 5 ?_ step449090
  decide +kernel

theorem step431121 : Forces 13 101 15 [3,1,0,10,6,12,9,14,11,8,5,2] [] Required := by
  refine advance 9 12 ?_ step444053
  decide +kernel

theorem step401654 : Forces 13 101 14 [3,1,0,10,6,12,9,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step431119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344240 : Forces 13 101 13 [3,1,0,10,6,12,9,0,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401654
  decide +kernel

theorem step431122 : Forces 13 101 15 [3,1,0,10,6,0,9,12,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step431123 : Forces 13 101 15 [3,1,14,10,6,0,9,12,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431124 : Forces 13 101 15 [3,1,0,10,6,14,9,12,11,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step401655 : Forces 13 101 14 [3,1,0,10,6,0,9,12,11,8,5,2] [] Required := by
  refine splitGap ?_ step431122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431123⟩, True.intro⟩, True.intro⟩, step431124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344241 : Forces 13 101 13 [3,1,0,10,6,0,9,12,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401655
  decide +kernel

theorem step247696 : Forces 13 101 12 [3,1,0,10,6,0,9,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step344238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344239⟩, True.intro⟩, True.intro⟩, step344240⟩, True.intro⟩, step344241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162200 : Forces 13 101 11 [3,1,0,10,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step247692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247693⟩, True.intro⟩, True.intro⟩, step247694⟩, True.intro⟩, step247695⟩, step247696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247697 : Forces 13 101 12 [3,1,0,0,6,10,9,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250610828f2c518828c2),(1,p 0x653250710830d24418820c2),(1,p 0x26990838b1c318818c2)] ?_
  decide +kernel

theorem step247698 : Forces 13 101 12 [3,1,11,0,6,10,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step344242 : Forces 13 101 13 [3,1,0,11,6,10,9,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step344243 : Forces 13 101 13 [3,1,12,11,6,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431125 : Forces 13 101 15 [3,1,0,11,6,10,9,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431126 : Forces 13 101 15 [3,1,14,11,6,10,9,12,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431127 : Forces 13 101 15 [3,1,0,11,6,10,9,12,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step401656 : Forces 13 101 14 [3,1,0,11,6,10,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step431125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344244 : Forces 13 101 13 [3,1,0,11,6,10,9,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401656
  decide +kernel

theorem step344245 : Forces 13 101 13 [3,1,0,11,6,10,9,0,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step247699 : Forces 13 101 12 [3,1,0,11,6,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step344242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344244⟩, step344245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344246 : Forces 13 101 13 [3,1,0,0,6,10,9,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step344247 : Forces 13 101 13 [3,1,12,0,6,10,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431128 : Forces 13 101 15 [3,1,0,12,6,10,9,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431129 : Forces 13 101 15 [3,1,14,12,6,10,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431130 : Forces 13 101 15 [3,1,0,12,6,10,9,11,14,8,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step401657 : Forces 13 101 14 [3,1,0,12,6,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step431128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344248 : Forces 13 101 13 [3,1,0,12,6,10,9,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401657
  decide +kernel

theorem step344249 : Forces 13 101 13 [3,1,0,0,6,10,9,11,12,8,5,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step247700 : Forces 13 101 12 [3,1,0,0,6,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step344246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344247⟩, step344248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247701 : Forces 13 101 12 [3,1,0,0,6,10,9,0,11,8,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step162201 : Forces 13 101 11 [3,1,0,0,6,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step247697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247698⟩, step247699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247700⟩, step247701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247702 : Forces 13 101 12 [3,1,0,0,6,0,9,10,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step247703 : Forces 13 101 12 [3,1,11,0,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step344250 : Forces 13 101 13 [3,1,0,11,6,0,9,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step344251 : Forces 13 101 13 [3,1,12,11,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431131 : Forces 13 101 15 [3,1,0,11,6,12,9,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431132 : Forces 13 101 15 [3,1,14,11,6,12,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431133 : Forces 13 101 15 [3,1,0,11,6,12,9,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step401658 : Forces 13 101 14 [3,1,0,11,6,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step431131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344252 : Forces 13 101 13 [3,1,0,11,6,12,9,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401658
  decide +kernel

theorem step431134 : Forces 13 101 15 [3,1,0,11,6,0,9,10,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step431135 : Forces 13 101 15 [3,1,14,11,6,0,9,10,12,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431136 : Forces 13 101 15 [3,1,0,11,6,14,9,10,12,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step401659 : Forces 13 101 14 [3,1,0,11,6,0,9,10,12,8,5,2] [] Required := by
  refine splitGap ?_ step431134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431135⟩, True.intro⟩, True.intro⟩, step431136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344253 : Forces 13 101 13 [3,1,0,11,6,0,9,10,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401659
  decide +kernel

theorem step247704 : Forces 13 101 12 [3,1,0,11,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step344250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344251⟩, True.intro⟩, True.intro⟩, step344252⟩, True.intro⟩, True.intro⟩, step344253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344254 : Forces 13 101 13 [3,1,0,0,6,11,9,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step344255 : Forces 13 101 13 [3,1,12,0,6,11,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431137 : Forces 13 101 15 [3,1,0,12,6,11,9,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431138 : Forces 13 101 15 [3,1,14,12,6,11,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431139 : Forces 13 101 15 [3,1,0,12,6,11,9,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step401660 : Forces 13 101 14 [3,1,0,12,6,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step431137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344256 : Forces 13 101 13 [3,1,0,12,6,11,9,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401660
  decide +kernel

theorem step344257 : Forces 13 101 13 [3,1,0,0,6,11,9,10,12,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step247705 : Forces 13 101 12 [3,1,0,0,6,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step344254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344255⟩, step344256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247706 : Forces 13 101 12 [3,1,0,0,6,0,9,10,11,8,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step162202 : Forces 13 101 11 [3,1,0,0,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step247702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247703⟩, step247704⟩, True.intro⟩, step247705⟩, True.intro⟩, True.intro⟩, step247706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247707 : Forces 13 101 12 [3,1,0,0,6,0,9,0,10,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step247708 : Forces 13 101 12 [3,1,11,0,6,0,9,0,10,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step344258 : Forces 13 101 13 [3,1,0,11,6,0,9,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step344259 : Forces 13 101 13 [3,1,12,11,6,0,9,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step344260 : Forces 13 101 13 [3,1,0,11,6,12,9,0,10,8,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step431140 : Forces 13 101 15 [3,1,0,11,6,0,9,12,10,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step431141 : Forces 13 101 15 [3,1,14,11,6,0,9,12,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431142 : Forces 13 101 15 [3,1,0,11,6,14,9,12,10,8,5,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step401661 : Forces 13 101 14 [3,1,0,11,6,0,9,12,10,8,5,2] [] Required := by
  refine splitGap ?_ step431140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431141⟩, True.intro⟩, True.intro⟩, step431142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344261 : Forces 13 101 13 [3,1,0,11,6,0,9,12,10,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401661
  decide +kernel

theorem step247709 : Forces 13 101 12 [3,1,0,11,6,0,9,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step344258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344259⟩, True.intro⟩, True.intro⟩, step344260⟩, True.intro⟩, step344261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247710 : Forces 13 101 12 [3,1,0,0,6,11,9,0,10,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step247711 : Forces 13 101 12 [3,1,0,0,6,0,9,11,10,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step162203 : Forces 13 101 11 [3,1,0,0,6,0,9,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step247707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247708⟩, step247709⟩, True.intro⟩, step247710⟩, True.intro⟩, step247711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96938 : Forces 13 101 10 [3,1,0,0,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step162198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162199⟩, step162200⟩, True.intro⟩, step162201⟩, True.intro⟩, step162202⟩, step162203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162204 : Forces 13 101 11 [3,1,0,0,6,0,0,9,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step162205 : Forces 13 101 11 [3,1,10,0,6,0,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x4c94a089a318a2c420c2104),(3333,p 0x99294113463142108)] ?_
  decide +kernel

theorem step247712 : Forces 13 101 12 [3,1,0,10,6,0,0,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step247713 : Forces 13 101 12 [3,1,11,10,6,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step344262 : Forces 13 101 13 [3,1,0,10,6,11,0,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step344263 : Forces 13 101 13 [3,1,12,10,6,11,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431143 : Forces 13 101 15 [3,1,0,10,6,11,12,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431144 : Forces 13 101 15 [3,1,14,10,6,11,12,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431145 : Forces 13 101 15 [3,1,0,10,6,11,12,9,14,8,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step401662 : Forces 13 101 14 [3,1,0,10,6,11,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step431143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344264 : Forces 13 101 13 [3,1,0,10,6,11,12,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401662
  decide +kernel

theorem step344265 : Forces 13 101 13 [3,1,0,10,6,11,0,9,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step247714 : Forces 13 101 12 [3,1,0,10,6,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step344262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344264⟩, True.intro⟩, step344265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344266 : Forces 13 101 13 [3,1,0,10,6,0,11,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step344267 : Forces 13 101 13 [3,1,12,10,6,0,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431146 : Forces 13 101 15 [3,1,0,10,6,12,11,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431147 : Forces 13 101 15 [3,1,14,10,6,12,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431148 : Forces 13 101 15 [3,1,0,10,6,12,11,9,14,8,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step401663 : Forces 13 101 14 [3,1,0,10,6,12,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step431146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344268 : Forces 13 101 13 [3,1,0,10,6,12,11,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401663
  decide +kernel

theorem step344269 : Forces 13 101 13 [3,1,0,10,6,0,11,9,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step247715 : Forces 13 101 12 [3,1,0,10,6,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step344266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344267⟩, True.intro⟩, True.intro⟩, step344268⟩, True.intro⟩, True.intro⟩, step344269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344270 : Forces 13 101 13 [3,1,0,10,6,0,0,9,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step344271 : Forces 13 101 13 [3,1,12,10,6,0,0,9,11,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step344272 : Forces 13 101 13 [3,1,0,10,6,12,0,9,11,8,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step431149 : Forces 13 101 15 [3,1,0,10,6,0,12,9,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step431150 : Forces 13 101 15 [3,1,14,10,6,0,12,9,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431151 : Forces 13 101 15 [3,1,0,10,6,14,12,9,11,8,5,2] [] Required := by
  refine collision 5 7 8 12 26 ?_
  decide +kernel

theorem step401664 : Forces 13 101 14 [3,1,0,10,6,0,12,9,11,8,5,2] [] Required := by
  refine splitGap ?_ step431149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431150⟩, True.intro⟩, True.intro⟩, step431151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344273 : Forces 13 101 13 [3,1,0,10,6,0,12,9,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401664
  decide +kernel

theorem step247716 : Forces 13 101 12 [3,1,0,10,6,0,0,9,11,8,5,2] [] Required := by
  refine splitGap ?_ step344270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344271⟩, True.intro⟩, True.intro⟩, step344272⟩, step344273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162206 : Forces 13 101 11 [3,1,0,10,6,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step247712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247713⟩, True.intro⟩, True.intro⟩, step247714⟩, step247715⟩, True.intro⟩, step247716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247717 : Forces 13 101 12 [3,1,0,0,6,10,0,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step247718 : Forces 13 101 12 [3,1,11,0,6,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step344274 : Forces 13 101 13 [3,1,0,11,6,10,0,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step344275 : Forces 13 101 13 [3,1,12,11,6,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431152 : Forces 13 101 15 [3,1,0,11,6,10,12,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431153 : Forces 13 101 15 [3,1,14,11,6,10,12,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431154 : Forces 13 101 15 [3,1,0,11,6,10,12,9,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step401665 : Forces 13 101 14 [3,1,0,11,6,10,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step431152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344276 : Forces 13 101 13 [3,1,0,11,6,10,12,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401665
  decide +kernel

theorem step344277 : Forces 13 101 13 [3,1,0,11,6,10,0,9,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step247719 : Forces 13 101 12 [3,1,0,11,6,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step344274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344276⟩, True.intro⟩, step344277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344278 : Forces 13 101 13 [3,1,0,0,6,10,11,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step344279 : Forces 13 101 13 [3,1,12,0,6,10,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431155 : Forces 13 101 15 [3,1,0,12,6,10,11,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431156 : Forces 13 101 15 [3,1,14,12,6,10,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431157 : Forces 13 101 15 [3,1,0,12,6,10,11,9,14,8,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step401666 : Forces 13 101 14 [3,1,0,12,6,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step431155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344280 : Forces 13 101 13 [3,1,0,12,6,10,11,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401666
  decide +kernel

theorem step344281 : Forces 13 101 13 [3,1,0,0,6,10,11,9,12,8,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step247720 : Forces 13 101 12 [3,1,0,0,6,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step344278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344279⟩, step344280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344282 : Forces 13 101 13 [3,1,0,0,6,10,0,9,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step344283 : Forces 13 101 13 [3,1,12,0,6,10,0,9,11,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step344284 : Forces 13 101 13 [3,1,0,12,6,10,0,9,11,8,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step344285 : Forces 13 101 13 [3,1,0,0,6,10,12,9,11,8,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step247721 : Forces 13 101 12 [3,1,0,0,6,10,0,9,11,8,5,2] [] Required := by
  refine splitGap ?_ step344282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344283⟩, step344284⟩, True.intro⟩, True.intro⟩, step344285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162207 : Forces 13 101 11 [3,1,0,0,6,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step247717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247718⟩, step247719⟩, True.intro⟩, True.intro⟩, step247720⟩, True.intro⟩, step247721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247722 : Forces 13 101 12 [3,1,0,0,6,0,10,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step247723 : Forces 13 101 12 [3,1,11,0,6,0,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step344286 : Forces 13 101 13 [3,1,0,11,6,0,10,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step344287 : Forces 13 101 13 [3,1,12,11,6,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431158 : Forces 13 101 15 [3,1,0,11,6,12,10,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431159 : Forces 13 101 15 [3,1,14,11,6,12,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431160 : Forces 13 101 15 [3,1,0,11,6,12,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step401667 : Forces 13 101 14 [3,1,0,11,6,12,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step431158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344288 : Forces 13 101 13 [3,1,0,11,6,12,10,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401667
  decide +kernel

theorem step431161 : Forces 13 101 15 [3,1,0,11,6,0,10,9,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step431162 : Forces 13 101 15 [3,1,14,11,6,0,10,9,12,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431163 : Forces 13 101 15 [3,1,0,11,6,14,10,9,12,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step401668 : Forces 13 101 14 [3,1,0,11,6,0,10,9,12,8,5,2] [] Required := by
  refine splitGap ?_ step431161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431162⟩, True.intro⟩, True.intro⟩, step431163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344289 : Forces 13 101 13 [3,1,0,11,6,0,10,9,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401668
  decide +kernel

theorem step247724 : Forces 13 101 12 [3,1,0,11,6,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step344286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344287⟩, True.intro⟩, True.intro⟩, step344288⟩, True.intro⟩, True.intro⟩, step344289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344290 : Forces 13 101 13 [3,1,0,0,6,11,10,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step344291 : Forces 13 101 13 [3,1,12,0,6,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431164 : Forces 13 101 15 [3,1,0,12,6,11,10,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431165 : Forces 13 101 15 [3,1,14,12,6,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431166 : Forces 13 101 15 [3,1,0,12,6,11,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step401669 : Forces 13 101 14 [3,1,0,12,6,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step431164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344292 : Forces 13 101 13 [3,1,0,12,6,11,10,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401669
  decide +kernel

theorem step344293 : Forces 13 101 13 [3,1,0,0,6,11,10,9,12,8,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step247725 : Forces 13 101 12 [3,1,0,0,6,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step344290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344291⟩, step344292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247726 : Forces 13 101 12 [3,1,0,0,6,0,10,9,11,8,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step162208 : Forces 13 101 11 [3,1,0,0,6,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step247722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247723⟩, step247724⟩, True.intro⟩, step247725⟩, True.intro⟩, True.intro⟩, step247726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247727 : Forces 13 101 12 [3,1,0,0,6,0,0,9,10,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step247728 : Forces 13 101 12 [3,1,11,0,6,0,0,9,10,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step344294 : Forces 13 101 13 [3,1,0,11,6,0,0,9,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step344295 : Forces 13 101 13 [3,1,12,11,6,0,0,9,10,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step344296 : Forces 13 101 13 [3,1,0,11,6,12,0,9,10,8,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step431167 : Forces 13 101 15 [3,1,0,11,6,0,12,9,10,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step431168 : Forces 13 101 15 [3,1,14,11,6,0,12,9,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431169 : Forces 13 101 15 [3,1,0,11,6,14,12,9,10,8,5,2] [] Required := by
  refine collision 4 7 7 11 32 ?_
  decide +kernel

theorem step401670 : Forces 13 101 14 [3,1,0,11,6,0,12,9,10,8,5,2] [] Required := by
  refine splitGap ?_ step431167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431168⟩, True.intro⟩, True.intro⟩, step431169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344297 : Forces 13 101 13 [3,1,0,11,6,0,12,9,10,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401670
  decide +kernel

theorem step247729 : Forces 13 101 12 [3,1,0,11,6,0,0,9,10,8,5,2] [] Required := by
  refine splitGap ?_ step344294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344295⟩, True.intro⟩, True.intro⟩, step344296⟩, step344297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247730 : Forces 13 101 12 [3,1,0,0,6,11,0,9,10,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step247731 : Forces 13 101 12 [3,1,0,0,6,0,11,9,10,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step162209 : Forces 13 101 11 [3,1,0,0,6,0,0,9,10,8,5,2] [] Required := by
  refine splitGap ?_ step247727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247728⟩, step247729⟩, True.intro⟩, step247730⟩, step247731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96939 : Forces 13 101 10 [3,1,0,0,6,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step162204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162205⟩, step162206⟩, True.intro⟩, step162207⟩, step162208⟩, True.intro⟩, step162209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96940 : Forces 13 101 10 [3,1,0,0,6,0,0,0,9,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step47206 : Forces 13 101 9 [3,1,0,0,6,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step96934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96935⟩, step96936⟩, True.intro⟩, step96937⟩, step96938⟩, step96939⟩, step96940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47207 : Forces 13 101 9 [3,1,0,0,0,6,0,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47208 : Forces 13 101 9 [3,1,8,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x32aa688e730d2c420c2104),(1,p 0x1344739c294a)] ?_
  decide +kernel

end Pure13L101
