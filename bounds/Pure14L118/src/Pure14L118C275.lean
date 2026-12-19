import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28991 : Forces 14 118 11 [1,3,0,0,9,0,5,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step28992 : Forces 14 118 11 [1,3,10,0,9,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step53583 : Forces 14 118 12 [1,3,0,10,9,0,5,0,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step53584 : Forces 14 118 12 [1,3,11,10,9,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step93125 : Forces 14 118 13 [1,3,0,10,9,11,5,0,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6b948389418420a34518828c2),(2,p 0x6d554941c420c24418820c2),(2,p 0x2a9a6420e1c318818c2)] ?_
  decide +kernel

theorem step93126 : Forces 14 118 13 [1,3,12,10,9,11,5,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step93127 : Forces 14 118 13 [1,3,0,10,9,11,5,12,0,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step162620 : Forces 14 118 15 [1,3,0,10,9,11,5,0,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162621 : Forces 14 118 15 [1,3,14,10,9,11,5,0,12,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x365a924c941c420c),(1,p 0x172949264a0e)] ?_
  decide +kernel

theorem step162622 : Forces 14 118 15 [1,3,0,10,9,11,5,14,12,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step162623 : Forces 14 118 15 [1,3,0,10,9,11,5,0,12,14,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x4c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step136195 : Forces 14 118 14 [1,3,0,10,9,11,5,0,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step162620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162622⟩, True.intro⟩, step162623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93128 : Forces 14 118 13 [1,3,0,10,9,11,5,0,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136195
  decide +kernel

theorem step93129 : Forces 14 118 13 [1,3,0,10,9,11,5,0,0,12,7,6,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step53585 : Forces 14 118 12 [1,3,0,10,9,11,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step93125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93127⟩, step93128⟩, step93129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93130 : Forces 14 118 13 [1,3,0,10,9,0,5,11,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step93131 : Forces 14 118 13 [1,3,12,10,9,0,5,11,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step93132 : Forces 14 118 13 [1,3,0,10,9,12,5,11,0,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step162624 : Forces 14 118 15 [1,3,0,10,9,0,5,11,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162625 : Forces 14 118 15 [1,3,14,10,9,0,5,11,12,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step162626 : Forces 14 118 15 [1,3,0,10,9,14,5,11,12,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step162627 : Forces 14 118 15 [1,3,0,10,9,0,5,11,12,14,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step136196 : Forces 14 118 14 [1,3,0,10,9,0,5,11,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step162624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162625⟩, True.intro⟩, True.intro⟩, step162626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93133 : Forces 14 118 13 [1,3,0,10,9,0,5,11,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136196
  decide +kernel

theorem step93134 : Forces 14 118 13 [1,3,0,10,9,0,5,11,0,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step53586 : Forces 14 118 12 [1,3,0,10,9,0,5,11,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step93130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93131⟩, True.intro⟩, True.intro⟩, step93132⟩, True.intro⟩, True.intro⟩, step93133⟩, step93134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93135 : Forces 14 118 13 [1,3,0,10,9,0,5,0,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step93136 : Forces 14 118 13 [1,3,12,10,9,0,5,0,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162628 : Forces 14 118 15 [1,3,0,10,9,12,5,0,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162629 : Forces 14 118 15 [1,3,14,10,9,12,5,0,11,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step162630 : Forces 14 118 15 [1,3,0,10,9,12,5,14,11,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step162631 : Forces 14 118 15 [1,3,0,10,9,12,5,0,11,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step136197 : Forces 14 118 14 [1,3,0,10,9,12,5,0,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step162628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162630⟩, True.intro⟩, step162631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93137 : Forces 14 118 13 [1,3,0,10,9,12,5,0,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136197
  decide +kernel

theorem step162632 : Forces 14 118 15 [1,3,0,10,9,0,5,12,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162633 : Forces 14 118 15 [1,3,14,10,9,0,5,12,11,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step162634 : Forces 14 118 15 [1,3,0,10,9,14,5,12,11,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step162635 : Forces 14 118 15 [1,3,0,10,9,0,5,12,11,14,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step136198 : Forces 14 118 14 [1,3,0,10,9,0,5,12,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step162632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162633⟩, True.intro⟩, True.intro⟩, step162634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93138 : Forces 14 118 13 [1,3,0,10,9,0,5,12,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136198
  decide +kernel

theorem step93139 : Forces 14 118 13 [1,3,0,10,9,0,5,0,11,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step53587 : Forces 14 118 12 [1,3,0,10,9,0,5,0,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step93135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93136⟩, True.intro⟩, True.intro⟩, step93137⟩, True.intro⟩, step93138⟩, True.intro⟩, step93139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93140 : Forces 14 118 13 [1,3,0,10,9,0,5,0,0,11,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0xdae520e4c8314398834518828c2),(2,p 0xaaa4a0e447314318824418820c2),(2,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step93141 : Forces 14 118 13 [1,3,12,10,9,0,5,0,0,11,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step93142 : Forces 14 118 13 [1,3,0,10,9,12,5,0,0,11,7,6,2] [] Required := by
  refine collision 4 7 9 13 26 ?_
  decide +kernel

theorem step162636 : Forces 14 118 15 [1,3,0,10,9,0,5,12,0,11,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162637 : Forces 14 118 15 [1,3,14,10,9,0,5,12,0,11,7,6,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step162638 : Forces 14 118 15 [1,3,0,10,9,14,5,12,0,11,7,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step162639 : Forces 14 118 15 [1,3,0,10,9,0,5,12,14,11,7,6,2] [] Required := by
  refine collision 7 9 9 13 26 ?_
  decide +kernel

theorem step136199 : Forces 14 118 14 [1,3,0,10,9,0,5,12,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step162636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162637⟩, True.intro⟩, True.intro⟩, step162638⟩, True.intro⟩, True.intro⟩, step162639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93143 : Forces 14 118 13 [1,3,0,10,9,0,5,12,0,11,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136199
  decide +kernel

theorem step93144 : Forces 14 118 13 [1,3,0,10,9,0,5,0,12,11,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831439882c518828c2),(278,p 0x2a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step53588 : Forces 14 118 12 [1,3,0,10,9,0,5,0,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step93140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93141⟩, True.intro⟩, True.intro⟩, step93142⟩, True.intro⟩, step93143⟩, step93144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28993 : Forces 14 118 11 [1,3,0,10,9,0,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step53583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53584⟩, True.intro⟩, True.intro⟩, step53585⟩, True.intro⟩, step53586⟩, step53587⟩, step53588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28994 : Forces 14 118 11 [1,3,0,0,9,10,5,0,0,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step28995 : Forces 14 118 11 [1,3,0,0,9,0,5,10,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step53589 : Forces 14 118 12 [1,3,0,0,9,0,5,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step53590 : Forces 14 118 12 [1,3,11,0,9,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step93145 : Forces 14 118 13 [1,3,0,11,9,0,5,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step93146 : Forces 14 118 13 [1,3,12,11,9,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162640 : Forces 14 118 15 [1,3,0,11,9,12,5,0,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162641 : Forces 14 118 15 [1,3,14,11,9,12,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step181217 : Forces 14 118 17 [1,3,0,11,9,12,5,14,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181218 : Forces 14 118 17 [1,3,16,11,9,12,5,14,10,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step181219 : Forces 14 118 17 [1,3,0,11,9,12,5,14,10,16,7,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step174492 : Forces 14 118 16 [1,3,0,11,9,12,5,14,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step181217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162642 : Forces 14 118 15 [1,3,0,11,9,12,5,14,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174492
  decide +kernel

theorem step162643 : Forces 14 118 15 [1,3,0,11,9,12,5,0,10,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step136200 : Forces 14 118 14 [1,3,0,11,9,12,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step162640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162642⟩, True.intro⟩, step162643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93147 : Forces 14 118 13 [1,3,0,11,9,12,5,0,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136200
  decide +kernel

theorem step162644 : Forces 14 118 15 [1,3,0,11,9,0,5,12,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162645 : Forces 14 118 15 [1,3,14,11,9,0,5,12,10,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step181220 : Forces 14 118 17 [1,3,0,11,9,14,5,12,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181221 : Forces 14 118 17 [1,3,16,11,9,14,5,12,10,0,7,6,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step181222 : Forces 14 118 17 [1,3,0,11,9,14,5,12,10,16,7,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step174493 : Forces 14 118 16 [1,3,0,11,9,14,5,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step181220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162646 : Forces 14 118 15 [1,3,0,11,9,14,5,12,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174493
  decide +kernel

theorem step162647 : Forces 14 118 15 [1,3,0,11,9,0,5,12,10,14,7,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step136201 : Forces 14 118 14 [1,3,0,11,9,0,5,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step162644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162645⟩, True.intro⟩, True.intro⟩, step162646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93148 : Forces 14 118 13 [1,3,0,11,9,0,5,12,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136201
  decide +kernel

theorem step93149 : Forces 14 118 13 [1,3,0,11,9,0,5,0,10,12,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831439882c518828c2),(278,p 0x2a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step53591 : Forces 14 118 12 [1,3,0,11,9,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step93145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93146⟩, True.intro⟩, True.intro⟩, step93147⟩, True.intro⟩, step93148⟩, True.intro⟩, step93149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93150 : Forces 14 118 13 [1,3,0,0,9,11,5,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step93151 : Forces 14 118 13 [1,3,12,0,9,11,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162648 : Forces 14 118 15 [1,3,0,12,9,11,5,0,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162649 : Forces 14 118 15 [1,3,14,12,9,11,5,0,10,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x365a924c941c420c),(1,p 0x172949264a0e)] ?_
  decide +kernel

theorem step185115 : Forces 14 118 18 [1,3,0,12,9,11,5,14,10,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185116 : Forces 14 118 18 [1,3,17,12,9,11,5,14,10,0,7,6,2] [] Required := by
  refine collision 2 4 6 9 29 ?_
  decide +kernel

theorem step185117 : Forces 14 118 18 [1,3,0,12,9,11,5,14,10,17,7,6,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step181223 : Forces 14 118 17 [1,3,0,12,9,11,5,14,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step185115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174494 : Forces 14 118 16 [1,3,0,12,9,11,5,14,10,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step181223
  decide +kernel

theorem step162650 : Forces 14 118 15 [1,3,0,12,9,11,5,14,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174494
  decide +kernel

theorem step162651 : Forces 14 118 15 [1,3,0,12,9,11,5,0,10,14,7,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step136202 : Forces 14 118 14 [1,3,0,12,9,11,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step162648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162650⟩, True.intro⟩, step162651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93152 : Forces 14 118 13 [1,3,0,12,9,11,5,0,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136202
  decide +kernel

theorem step93153 : Forces 14 118 13 [1,3,0,0,9,11,5,12,10,0,7,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step93154 : Forces 14 118 13 [1,3,0,0,9,11,5,0,10,12,7,6,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step53592 : Forces 14 118 12 [1,3,0,0,9,11,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step93150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93151⟩, step93152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93153⟩, True.intro⟩, step93154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93155 : Forces 14 118 13 [1,3,0,0,9,0,5,11,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step93156 : Forces 14 118 13 [1,3,12,0,9,0,5,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step93157 : Forces 14 118 13 [1,3,0,12,9,0,5,11,10,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step93158 : Forces 14 118 13 [1,3,0,0,9,12,5,11,10,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step93159 : Forces 14 118 13 [1,3,0,0,9,0,5,11,10,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step53593 : Forces 14 118 12 [1,3,0,0,9,0,5,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step93155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93156⟩, step93157⟩, True.intro⟩, step93158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53594 : Forces 14 118 12 [1,3,0,0,9,0,5,0,10,11,7,6,2] [] Required := by
  refine priced 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step28996 : Forces 14 118 11 [1,3,0,0,9,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step53589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53590⟩, step53591⟩, True.intro⟩, step53592⟩, True.intro⟩, step53593⟩, True.intro⟩, step53594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28997 : Forces 14 118 11 [1,3,0,0,9,0,5,0,0,10,7,6,2] [] Required := by
  refine priced 10000 [(833,p 0x1b54a41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step15405 : Forces 14 118 10 [1,3,0,0,9,0,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step28991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28992⟩, step28993⟩, True.intro⟩, step28994⟩, True.intro⟩, step28995⟩, step28996⟩, step28997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28998 : Forces 14 118 11 [1,3,0,0,0,9,5,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c4a0c44f34518828c2),(2,p 0x6d554941c420c3cd24418820c2),(2,p 0x2a9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step28999 : Forces 14 118 11 [1,3,10,0,0,9,5,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step29000 : Forces 14 118 11 [1,3,0,10,0,9,5,0,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x36ba64a0e21061e394824418820c2),(1428,p 0xaa6890838529418c6)] ?_
  decide +kernel

theorem step29001 : Forces 14 118 11 [1,3,0,0,10,9,5,0,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xba6890838b1c318818c2),(3334,p 0x154c84202108)] ?_
  decide +kernel

theorem step29002 : Forces 14 118 11 [1,3,0,0,0,9,5,10,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step53595 : Forces 14 118 12 [1,3,0,0,0,9,5,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step53596 : Forces 14 118 12 [1,3,11,0,0,9,5,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step53597 : Forces 14 118 12 [1,3,0,11,0,9,5,0,10,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step93160 : Forces 14 118 13 [1,3,0,0,11,9,5,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step93161 : Forces 14 118 13 [1,3,12,0,11,9,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step181224 : Forces 14 118 17 [1,3,0,12,11,9,5,0,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step181225 : Forces 14 118 17 [1,3,16,12,11,9,5,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step185118 : Forces 14 118 18 [1,3,0,12,11,9,5,16,10,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185119 : Forces 14 118 18 [1,3,17,12,11,9,5,16,10,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step185120 : Forces 14 118 18 [1,3,0,12,11,9,5,16,10,17,7,6,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step181226 : Forces 14 118 17 [1,3,0,12,11,9,5,16,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step185118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181227 : Forces 14 118 17 [1,3,0,12,11,9,5,0,10,16,7,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step174495 : Forces 14 118 16 [1,3,0,12,11,9,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step181224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181226⟩, True.intro⟩, step181227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162652 : Forces 14 118 15 [1,3,0,12,11,9,5,0,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174495
  decide +kernel

theorem step136203 : Forces 14 118 14 [1,3,0,12,11,9,5,0,10,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step162652
  decide +kernel

theorem step93162 : Forces 14 118 13 [1,3,0,12,11,9,5,0,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136203
  decide +kernel

theorem step93163 : Forces 14 118 13 [1,3,0,0,11,9,5,12,10,0,7,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step93164 : Forces 14 118 13 [1,3,0,0,11,9,5,0,10,12,7,6,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step53598 : Forces 14 118 12 [1,3,0,0,11,9,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step93160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93161⟩, step93162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93163⟩, True.intro⟩, step93164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53599 : Forces 14 118 12 [1,3,0,0,0,9,5,11,10,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cb52452903cd24418820c2),(1,p 0x5a943491c318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step53600 : Forces 14 118 12 [1,3,0,0,0,9,5,0,10,11,7,6,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c4a0c44f2c518828c2),(422,p 0x54a41c4a0c44f2c518828c2),(94,p 0x4c941c420c3cd24418820c2),(235,p 0x4c941c420c3cb24418820c2),(141,p 0x4c841c420c3c91c318818c2),(47,p 0x26420e3491c318818c2),(93,p 0x42102c91c318818c2)] ?_
  decide +kernel

theorem step29003 : Forces 14 118 11 [1,3,0,0,0,9,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step53595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53596⟩, step53597⟩, step53598⟩, True.intro⟩, True.intro⟩, step53599⟩, True.intro⟩, step53600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29004 : Forces 14 118 11 [1,3,0,0,0,9,5,0,0,10,7,6,2] [] Required := by
  refine priced 10002 [(476,p 0x1b54a41c4a0c44f24418820c2),(476,p 0x174c941c420c3cf24418820c2),(477,p 0x174c841c420c3cb24418820c2),(476,p 0x1544841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step15406 : Forces 14 118 10 [1,3,0,0,0,9,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step28998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28999⟩, step29000⟩, step29001⟩, True.intro⟩, True.intro⟩, step29002⟩, step29003⟩, step29004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29005 : Forces 14 118 11 [1,3,0,0,0,0,5,9,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d2814939344f34518828c2),(2,p 0x6d529281293913cd24418820c2),(2,p 0x2a992940f3491c318818c2)] ?_
  decide +kernel

theorem step29006 : Forces 14 118 11 [1,3,10,0,0,0,5,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step53601 : Forces 14 118 12 [1,3,0,10,0,0,5,9,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step53602 : Forces 14 118 12 [1,3,11,10,0,0,5,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step93165 : Forces 14 118 13 [1,3,0,10,11,0,5,9,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step93166 : Forces 14 118 13 [1,3,12,10,11,0,5,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step93167 : Forces 14 118 13 [1,3,0,10,11,12,5,9,0,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step93168 : Forces 14 118 13 [1,3,0,10,11,0,5,9,12,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step93169 : Forces 14 118 13 [1,3,0,10,11,0,5,9,0,12,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a50252722398a24418820c2),(1666,p 0x94a4318c),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step53603 : Forces 14 118 12 [1,3,0,10,11,0,5,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step93165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93166⟩, True.intro⟩, True.intro⟩, step93167⟩, True.intro⟩, True.intro⟩, step93168⟩, step93169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53604 : Forces 14 118 12 [1,3,0,10,0,11,5,9,0,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0xa92948529418c6)] ?_
  decide +kernel

theorem step93170 : Forces 14 118 13 [1,3,0,10,0,0,5,9,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step93171 : Forces 14 118 13 [1,3,12,10,0,0,5,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step181228 : Forces 14 118 17 [1,3,0,10,12,0,5,9,11,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step181229 : Forces 14 118 17 [1,3,16,10,12,0,5,9,11,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step185121 : Forces 14 118 18 [1,3,0,10,12,16,5,9,11,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185122 : Forces 14 118 18 [1,3,17,10,12,16,5,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185123 : Forces 14 118 18 [1,3,0,10,12,16,5,9,11,17,7,6,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step181230 : Forces 14 118 17 [1,3,0,10,12,16,5,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step185121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185124 : Forces 14 118 18 [1,3,0,10,12,0,5,9,11,16,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step185125 : Forces 14 118 18 [1,3,17,10,12,0,5,9,11,16,7,6,2] [] Required := by
  refine collision 0 4 9 13 31 ?_
  decide +kernel

theorem step185126 : Forces 14 118 18 [1,3,0,10,12,17,5,9,11,16,7,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step181231 : Forces 14 118 17 [1,3,0,10,12,0,5,9,11,16,7,6,2] [] Required := by
  refine splitGap ?_ step185124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185125⟩, True.intro⟩, True.intro⟩, step185126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174496 : Forces 14 118 16 [1,3,0,10,12,0,5,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step181228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181229⟩, True.intro⟩, True.intro⟩, step181230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162653 : Forces 14 118 15 [1,3,0,10,12,0,5,9,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174496
  decide +kernel

theorem step136204 : Forces 14 118 14 [1,3,0,10,12,0,5,9,11,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step162653
  decide +kernel

theorem step93172 : Forces 14 118 13 [1,3,0,10,12,0,5,9,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136204
  decide +kernel

theorem step93173 : Forces 14 118 13 [1,3,0,10,0,12,5,9,11,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step93174 : Forces 14 118 13 [1,3,0,10,0,0,5,9,11,12,7,6,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step53605 : Forces 14 118 12 [1,3,0,10,0,0,5,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step93170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93171⟩, True.intro⟩, step93172⟩, step93173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53606 : Forces 14 118 12 [1,3,0,10,0,0,5,9,0,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0xb94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step29007 : Forces 14 118 11 [1,3,0,10,0,0,5,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step53601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53602⟩, True.intro⟩, step53603⟩, step53604⟩, True.intro⟩, True.intro⟩, step53605⟩, step53606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53607 : Forces 14 118 12 [1,3,0,0,10,0,5,9,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step53608 : Forces 14 118 12 [1,3,11,0,10,0,5,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step93175 : Forces 14 118 13 [1,3,0,11,10,0,5,9,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step93176 : Forces 14 118 13 [1,3,12,11,10,0,5,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step93177 : Forces 14 118 13 [1,3,0,11,10,12,5,9,0,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step93178 : Forces 14 118 13 [1,3,0,11,10,0,5,9,12,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step181232 : Forces 14 118 17 [1,3,0,11,10,0,5,9,0,12,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step181233 : Forces 14 118 17 [1,3,16,11,10,0,5,9,0,12,7,6,2] [] Required := by
  refine collision 2 4 9 13 27 ?_
  decide +kernel

theorem step181234 : Forces 14 118 17 [1,3,0,11,10,16,5,9,0,12,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step181235 : Forces 14 118 17 [1,3,0,11,10,0,5,9,16,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 25 ?_
  decide +kernel

theorem step174497 : Forces 14 118 16 [1,3,0,11,10,0,5,9,0,12,7,6,2] [] Required := by
  refine splitGap ?_ step181232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181233⟩, True.intro⟩, True.intro⟩, step181234⟩, True.intro⟩, True.intro⟩, step181235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162654 : Forces 14 118 15 [1,3,0,11,10,0,5,9,0,12,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174497
  decide +kernel

theorem step136205 : Forces 14 118 14 [1,3,0,11,10,0,5,9,0,12,7,6,2] [] Required := by
  refine advance 6 8 ?_ step162654
  decide +kernel

theorem step93179 : Forces 14 118 13 [1,3,0,11,10,0,5,9,0,12,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136205
  decide +kernel

theorem step53609 : Forces 14 118 12 [1,3,0,11,10,0,5,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step93175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93176⟩, True.intro⟩, True.intro⟩, step93177⟩, True.intro⟩, True.intro⟩, step93178⟩, step93179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53610 : Forces 14 118 12 [1,3,0,0,10,11,5,9,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6d5292812938d24418820c2),(1,p 0x2a99294091c318818c2),(2,p 0x5494a42108)] ?_
  decide +kernel

theorem step93180 : Forces 14 118 13 [1,3,0,0,10,0,5,9,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step93181 : Forces 14 118 13 [1,3,12,0,10,0,5,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step181236 : Forces 14 118 17 [1,3,0,12,10,0,5,9,11,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step181237 : Forces 14 118 17 [1,3,16,12,10,0,5,9,11,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step185127 : Forces 14 118 18 [1,3,0,12,10,16,5,9,11,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185128 : Forces 14 118 18 [1,3,17,12,10,16,5,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185129 : Forces 14 118 18 [1,3,0,12,10,16,5,9,11,17,7,6,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step181238 : Forces 14 118 17 [1,3,0,12,10,16,5,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step185127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185130 : Forces 14 118 18 [1,3,0,12,10,0,5,9,11,16,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step185131 : Forces 14 118 18 [1,3,17,12,10,0,5,9,11,16,7,6,2] [] Required := by
  refine collision 2 4 9 12 29 ?_
  decide +kernel

theorem step185132 : Forces 14 118 18 [1,3,0,12,10,17,5,9,11,16,7,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step181239 : Forces 14 118 17 [1,3,0,12,10,0,5,9,11,16,7,6,2] [] Required := by
  refine splitGap ?_ step185130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185131⟩, True.intro⟩, True.intro⟩, step185132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174498 : Forces 14 118 16 [1,3,0,12,10,0,5,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step181236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181237⟩, True.intro⟩, True.intro⟩, step181238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162655 : Forces 14 118 15 [1,3,0,12,10,0,5,9,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174498
  decide +kernel

theorem step136206 : Forces 14 118 14 [1,3,0,12,10,0,5,9,11,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step162655
  decide +kernel

theorem step93182 : Forces 14 118 13 [1,3,0,12,10,0,5,9,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136206
  decide +kernel

theorem step93183 : Forces 14 118 13 [1,3,0,0,10,12,5,9,11,0,7,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step93184 : Forces 14 118 13 [1,3,0,0,10,0,5,9,11,12,7,6,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step53611 : Forces 14 118 12 [1,3,0,0,10,0,5,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step93180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93181⟩, step93182⟩, True.intro⟩, step93183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53612 : Forces 14 118 12 [1,3,0,0,10,0,5,9,0,11,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step29008 : Forces 14 118 11 [1,3,0,0,10,0,5,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step53607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53608⟩, step53609⟩, True.intro⟩, step53610⟩, True.intro⟩, True.intro⟩, step53611⟩, step53612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29009 : Forces 14 118 11 [1,3,0,0,0,10,5,9,0,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step53613 : Forces 14 118 12 [1,3,0,0,0,0,5,9,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d4814a39344f34518828c2),(2,p 0x1b294914a4113cd24418820c2),(2,p 0x14a50f3491c318818c2)] ?_
  decide +kernel

theorem step53614 : Forces 14 118 12 [1,3,11,0,0,0,5,9,10,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step93185 : Forces 14 118 13 [1,3,0,11,0,0,5,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step93186 : Forces 14 118 13 [1,3,12,11,0,0,5,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step181240 : Forces 14 118 17 [1,3,0,11,12,0,5,9,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step181241 : Forces 14 118 17 [1,3,16,11,12,0,5,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step185133 : Forces 14 118 18 [1,3,0,11,12,16,5,9,10,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185134 : Forces 14 118 18 [1,3,17,11,12,16,5,9,10,0,7,6,2] [] Required := by
  refine collision 2 5 5 9 40 ?_
  decide +kernel

theorem step185135 : Forces 14 118 18 [1,3,0,11,12,16,5,9,10,17,7,6,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step181242 : Forces 14 118 17 [1,3,0,11,12,16,5,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step185133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181243 : Forces 14 118 17 [1,3,0,11,12,0,5,9,10,16,7,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step174499 : Forces 14 118 16 [1,3,0,11,12,0,5,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step181240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181241⟩, True.intro⟩, True.intro⟩, step181242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162656 : Forces 14 118 15 [1,3,0,11,12,0,5,9,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174499
  decide +kernel

theorem step136207 : Forces 14 118 14 [1,3,0,11,12,0,5,9,10,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step162656
  decide +kernel

theorem step93187 : Forces 14 118 13 [1,3,0,11,12,0,5,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136207
  decide +kernel

theorem step93188 : Forces 14 118 13 [1,3,0,11,0,12,5,9,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step93189 : Forces 14 118 13 [1,3,0,11,0,0,5,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step53615 : Forces 14 118 12 [1,3,0,11,0,0,5,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step93185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93186⟩, True.intro⟩, step93187⟩, step93188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93190 : Forces 14 118 13 [1,3,0,0,11,0,5,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step93191 : Forces 14 118 13 [1,3,12,0,11,0,5,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step181244 : Forces 14 118 17 [1,3,0,12,11,0,5,9,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step181245 : Forces 14 118 17 [1,3,16,12,11,0,5,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step185136 : Forces 14 118 18 [1,3,0,12,11,16,5,9,10,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185137 : Forces 14 118 18 [1,3,17,12,11,16,5,9,10,0,7,6,2] [] Required := by
  refine collision 2 5 5 9 40 ?_
  decide +kernel

theorem step185138 : Forces 14 118 18 [1,3,0,12,11,16,5,9,10,17,7,6,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step181246 : Forces 14 118 17 [1,3,0,12,11,16,5,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step185136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181247 : Forces 14 118 17 [1,3,0,12,11,0,5,9,10,16,7,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step174500 : Forces 14 118 16 [1,3,0,12,11,0,5,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step181244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181245⟩, True.intro⟩, True.intro⟩, step181246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162657 : Forces 14 118 15 [1,3,0,12,11,0,5,9,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174500
  decide +kernel

theorem step136208 : Forces 14 118 14 [1,3,0,12,11,0,5,9,10,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step162657
  decide +kernel

theorem step93192 : Forces 14 118 13 [1,3,0,12,11,0,5,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136208
  decide +kernel

theorem step93193 : Forces 14 118 13 [1,3,0,0,11,12,5,9,10,0,7,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step93194 : Forces 14 118 13 [1,3,0,0,11,0,5,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step53616 : Forces 14 118 12 [1,3,0,0,11,0,5,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step93190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93191⟩, step93192⟩, True.intro⟩, step93193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53617 : Forces 14 118 12 [1,3,0,0,0,11,5,9,10,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cb52452903cd24418820c2),(1,p 0x5a943491c318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step53618 : Forces 14 118 12 [1,3,0,0,0,0,5,9,10,11,7,6,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step29010 : Forces 14 118 11 [1,3,0,0,0,0,5,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step53613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53614⟩, step53615⟩, step53616⟩, step53617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29011 : Forces 14 118 11 [1,3,0,0,0,0,5,9,0,10,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1729281293913cb24418820c2),(1,p 0x1525281293913cb24318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step15407 : Forces 14 118 10 [1,3,0,0,0,0,5,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step29005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29006⟩, step29007⟩, step29008⟩, step29009⟩, True.intro⟩, True.intro⟩, step29010⟩, step29011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
