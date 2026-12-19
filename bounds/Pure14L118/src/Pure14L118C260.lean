import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28711 : Forces 14 118 11 [1,3,0,8,0,0,5,0,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step28712 : Forces 14 118 11 [1,3,10,8,0,0,5,0,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step52899 : Forces 14 118 12 [1,3,0,8,10,0,5,0,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step52900 : Forces 14 118 12 [1,3,11,8,10,0,5,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step52901 : Forces 14 118 12 [1,3,0,8,10,11,5,0,0,0,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x6d74c941c420c24418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step92248 : Forces 14 118 13 [1,3,0,8,10,0,5,11,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step92249 : Forces 14 118 13 [1,3,12,8,10,0,5,11,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step92250 : Forces 14 118 13 [1,3,0,8,10,12,5,11,0,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step162227 : Forces 14 118 15 [1,3,0,8,10,0,5,11,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162228 : Forces 14 118 15 [1,3,14,8,10,0,5,11,12,0,6,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step185081 : Forces 14 118 18 [1,3,0,8,10,14,5,11,12,0,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185082 : Forces 14 118 18 [1,3,17,8,10,14,5,11,12,0,6,7,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step185083 : Forces 14 118 18 [1,3,0,8,10,14,5,11,12,17,6,7,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step181133 : Forces 14 118 17 [1,3,0,8,10,14,5,11,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step185081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174328 : Forces 14 118 16 [1,3,0,8,10,14,5,11,12,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step181133
  decide +kernel

theorem step162229 : Forces 14 118 15 [1,3,0,8,10,14,5,11,12,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174328
  decide +kernel

theorem step162230 : Forces 14 118 15 [1,3,0,8,10,0,5,11,12,14,6,7,2] [] Required := by
  refine priced 10000 [(798,p 0x4c831439882c518828c2),(94,p 0x447314318824418820c2),(235,p 0x22398a24418820c2),(141,p 0x22398a1c318818c2),(47,p 0x1e318a1c318818c2),(93,p 0x398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step135671 : Forces 14 118 14 [1,3,0,8,10,0,5,11,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step162227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162228⟩, True.intro⟩, True.intro⟩, step162229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92251 : Forces 14 118 13 [1,3,0,8,10,0,5,11,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135671
  decide +kernel

theorem step92252 : Forces 14 118 13 [1,3,0,8,10,0,5,11,0,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step52902 : Forces 14 118 12 [1,3,0,8,10,0,5,11,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step92248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92249⟩, True.intro⟩, True.intro⟩, step92250⟩, True.intro⟩, True.intro⟩, step92251⟩, step92252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92253 : Forces 14 118 13 [1,3,0,8,10,0,5,0,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92254 : Forces 14 118 13 [1,3,12,8,10,0,5,0,11,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step92255 : Forces 14 118 13 [1,3,0,8,10,12,5,0,11,0,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x365a924c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step162231 : Forces 14 118 15 [1,3,0,8,10,0,5,12,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162232 : Forces 14 118 15 [1,3,14,8,10,0,5,12,11,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step181134 : Forces 14 118 17 [1,3,0,8,10,14,5,12,11,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181135 : Forces 14 118 17 [1,3,16,8,10,14,5,12,11,0,6,7,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step181136 : Forces 14 118 17 [1,3,0,8,10,14,5,12,11,16,6,7,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step174329 : Forces 14 118 16 [1,3,0,8,10,14,5,12,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step181134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162233 : Forces 14 118 15 [1,3,0,8,10,14,5,12,11,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174329
  decide +kernel

theorem step162234 : Forces 14 118 15 [1,3,0,8,10,0,5,12,11,14,6,7,2] [] Required := by
  refine priced 10000 [(798,p 0x4c831439882c518828c2),(94,p 0x447314318824418820c2),(235,p 0x22398a24418820c2),(141,p 0x22398a1c318818c2),(47,p 0x1e318a1c318818c2),(93,p 0x398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step135672 : Forces 14 118 14 [1,3,0,8,10,0,5,12,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step162231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162232⟩, True.intro⟩, True.intro⟩, step162233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92256 : Forces 14 118 13 [1,3,0,8,10,0,5,12,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135672
  decide +kernel

theorem step92257 : Forces 14 118 13 [1,3,0,8,10,0,5,0,11,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step52903 : Forces 14 118 12 [1,3,0,8,10,0,5,0,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step92253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92254⟩, True.intro⟩, True.intro⟩, step92255⟩, True.intro⟩, step92256⟩, True.intro⟩, step92257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52904 : Forces 14 118 12 [1,3,0,8,10,0,5,0,0,11,6,7,2] [] Required := by
  refine priced 16 [(1,p 0xdae520e44831439882c518828c2),(1,p 0xba64a0e447314318824418820c2),(1,p 0x26890838731818c6)] ?_
  decide +kernel

theorem step28713 : Forces 14 118 11 [1,3,0,8,10,0,5,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step52899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52900⟩, True.intro⟩, True.intro⟩, step52901⟩, True.intro⟩, step52902⟩, step52903⟩, step52904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28714 : Forces 14 118 11 [1,3,0,8,0,10,5,0,0,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step28715 : Forces 14 118 11 [1,3,0,8,0,0,5,10,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step52905 : Forces 14 118 12 [1,3,0,8,0,0,5,0,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step52906 : Forces 14 118 12 [1,3,11,8,0,0,5,0,10,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step92258 : Forces 14 118 13 [1,3,0,8,11,0,5,0,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92259 : Forces 14 118 13 [1,3,12,8,11,0,5,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162235 : Forces 14 118 15 [1,3,0,8,11,12,5,0,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162236 : Forces 14 118 15 [1,3,14,8,11,12,5,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step162237 : Forces 14 118 15 [1,3,0,8,11,12,5,14,10,0,6,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step162238 : Forces 14 118 15 [1,3,0,8,11,12,5,0,10,14,6,7,2] [] Required := by
  refine priced 10001 [(376,p 0xb948389418420a2c518828c2),(422,p 0xa948389418420a2c518828c2),(329,p 0x4c941c420c24418820c2),(141,p 0x4c841c420c1c318818c2),(47,p 0x26420e1c318818c2),(93,p 0x42101c318818c2)] ?_
  decide +kernel

theorem step135673 : Forces 14 118 14 [1,3,0,8,11,12,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step162235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162237⟩, True.intro⟩, step162238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92260 : Forces 14 118 13 [1,3,0,8,11,12,5,0,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135673
  decide +kernel

theorem step162239 : Forces 14 118 15 [1,3,0,8,11,0,5,12,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162240 : Forces 14 118 15 [1,3,14,8,11,0,5,12,10,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step162241 : Forces 14 118 15 [1,3,0,8,11,14,5,12,10,0,6,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step162242 : Forces 14 118 15 [1,3,0,8,11,0,5,12,10,14,6,7,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step135674 : Forces 14 118 14 [1,3,0,8,11,0,5,12,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step162239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162240⟩, True.intro⟩, True.intro⟩, step162241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92261 : Forces 14 118 13 [1,3,0,8,11,0,5,12,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135674
  decide +kernel

theorem step92262 : Forces 14 118 13 [1,3,0,8,11,0,5,0,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step52907 : Forces 14 118 12 [1,3,0,8,11,0,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step92258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92259⟩, True.intro⟩, True.intro⟩, step92260⟩, True.intro⟩, step92261⟩, True.intro⟩, step92262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92263 : Forces 14 118 13 [1,3,0,8,0,11,5,0,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92264 : Forces 14 118 13 [1,3,12,8,0,11,5,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step92265 : Forces 14 118 13 [1,3,0,8,12,11,5,0,10,0,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x365a924c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step162243 : Forces 14 118 15 [1,3,0,8,0,11,5,12,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162244 : Forces 14 118 15 [1,3,14,8,0,11,5,12,10,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step162245 : Forces 14 118 15 [1,3,0,8,14,11,5,12,10,0,6,7,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step162246 : Forces 14 118 15 [1,3,0,8,0,11,5,12,10,14,6,7,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step135675 : Forces 14 118 14 [1,3,0,8,0,11,5,12,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step162243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162244⟩, True.intro⟩, step162245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92266 : Forces 14 118 13 [1,3,0,8,0,11,5,12,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135675
  decide +kernel

theorem step92267 : Forces 14 118 13 [1,3,0,8,0,11,5,0,10,12,6,7,2] [] Required := by
  refine priced 25 [(1,p 0x2a520e25062239482c418820c2),(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step52908 : Forces 14 118 12 [1,3,0,8,0,11,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step92263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92264⟩, True.intro⟩, step92265⟩, True.intro⟩, True.intro⟩, step92266⟩, True.intro⟩, step92267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92268 : Forces 14 118 13 [1,3,0,8,0,0,5,11,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step92269 : Forces 14 118 13 [1,3,12,8,0,0,5,11,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162247 : Forces 14 118 15 [1,3,0,8,12,0,5,11,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162248 : Forces 14 118 15 [1,3,14,8,12,0,5,11,10,0,6,7,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step162249 : Forces 14 118 15 [1,3,0,8,12,14,5,11,10,0,6,7,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step162250 : Forces 14 118 15 [1,3,0,8,12,0,5,11,10,14,6,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step135676 : Forces 14 118 14 [1,3,0,8,12,0,5,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step162247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162248⟩, True.intro⟩, True.intro⟩, step162249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92270 : Forces 14 118 13 [1,3,0,8,12,0,5,11,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135676
  decide +kernel

theorem step162251 : Forces 14 118 15 [1,3,0,8,0,12,5,11,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162252 : Forces 14 118 15 [1,3,14,8,0,12,5,11,10,0,6,7,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step162253 : Forces 14 118 15 [1,3,0,8,14,12,5,11,10,0,6,7,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step162254 : Forces 14 118 15 [1,3,0,8,0,12,5,11,10,14,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step135677 : Forces 14 118 14 [1,3,0,8,0,12,5,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step162251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162252⟩, True.intro⟩, step162253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92271 : Forces 14 118 13 [1,3,0,8,0,12,5,11,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135677
  decide +kernel

theorem step92272 : Forces 14 118 13 [1,3,0,8,0,0,5,11,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step52909 : Forces 14 118 12 [1,3,0,8,0,0,5,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step92268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92269⟩, True.intro⟩, step92270⟩, step92271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52910 : Forces 14 118 12 [1,3,0,8,0,0,5,0,10,11,6,7,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c9a239482c518828c2),(422,p 0x54a41c9a239482c518828c2),(94,p 0x4c941c89e314824418820c2),(235,p 0x4c941c89e294824418820c2),(141,p 0x13210722394a1c318818c2),(47,p 0x1321071e314a1c318818c2),(93,p 0x21081e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step28716 : Forces 14 118 11 [1,3,0,8,0,0,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step52905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52906⟩, True.intro⟩, step52907⟩, step52908⟩, True.intro⟩, step52909⟩, True.intro⟩, step52910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28717 : Forces 14 118 11 [1,3,0,8,0,0,5,0,0,10,6,7,2] [] Required := by
  refine priced 10002 [(476,p 0x1b5ca41c8a239482c518828c2),(238,p 0x174c941c89e394824418820c2),(715,p 0x174c941c89e294824418820c2),(476,p 0x1344841c7962948)] ?_
  decide +kernel

theorem step15351 : Forces 14 118 10 [1,3,0,8,0,0,5,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step28711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28712⟩, True.intro⟩, step28713⟩, step28714⟩, True.intro⟩, step28715⟩, step28716⟩, step28717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7437 : Forces 14 118 9 [1,3,0,8,0,0,5,0,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step15351
  decide +kernel

theorem step28718 : Forces 14 118 11 [1,3,0,0,8,0,5,0,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step28719 : Forces 14 118 11 [1,3,10,0,8,0,5,0,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step52911 : Forces 14 118 12 [1,3,0,10,8,0,5,0,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step52912 : Forces 14 118 12 [1,3,11,10,8,0,5,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step52913 : Forces 14 118 12 [1,3,0,10,8,11,5,0,0,0,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x6d74c941c420c24418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step92273 : Forces 14 118 13 [1,3,0,10,8,0,5,11,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step92274 : Forces 14 118 13 [1,3,12,10,8,0,5,11,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step92275 : Forces 14 118 13 [1,3,0,10,8,12,5,11,0,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step162255 : Forces 14 118 15 [1,3,0,10,8,0,5,11,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162256 : Forces 14 118 15 [1,3,14,10,8,0,5,11,12,0,6,7,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step185084 : Forces 14 118 18 [1,3,0,10,8,14,5,11,12,0,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185085 : Forces 14 118 18 [1,3,17,10,8,14,5,11,12,0,6,7,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step185086 : Forces 14 118 18 [1,3,0,10,8,14,5,11,12,17,6,7,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step181137 : Forces 14 118 17 [1,3,0,10,8,14,5,11,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step185084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174330 : Forces 14 118 16 [1,3,0,10,8,14,5,11,12,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step181137
  decide +kernel

theorem step162257 : Forces 14 118 15 [1,3,0,10,8,14,5,11,12,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174330
  decide +kernel

theorem step162258 : Forces 14 118 15 [1,3,0,10,8,0,5,11,12,14,6,7,2] [] Required := by
  refine priced 10000 [(798,p 0x4c831439882c518828c2),(94,p 0x447314318824418820c2),(235,p 0x22398a24418820c2),(141,p 0x22398a1c318818c2),(47,p 0x1e318a1c318818c2),(93,p 0x398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step135678 : Forces 14 118 14 [1,3,0,10,8,0,5,11,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step162255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162256⟩, True.intro⟩, True.intro⟩, step162257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92276 : Forces 14 118 13 [1,3,0,10,8,0,5,11,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135678
  decide +kernel

theorem step92277 : Forces 14 118 13 [1,3,0,10,8,0,5,11,0,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step52914 : Forces 14 118 12 [1,3,0,10,8,0,5,11,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step92273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92274⟩, True.intro⟩, True.intro⟩, step92275⟩, True.intro⟩, True.intro⟩, step92276⟩, step92277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92278 : Forces 14 118 13 [1,3,0,10,8,0,5,0,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92279 : Forces 14 118 13 [1,3,12,10,8,0,5,0,11,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162259 : Forces 14 118 15 [1,3,0,10,8,12,5,0,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162260 : Forces 14 118 15 [1,3,14,10,8,12,5,0,11,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step162261 : Forces 14 118 15 [1,3,0,10,8,12,5,14,11,0,6,7,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step162262 : Forces 14 118 15 [1,3,0,10,8,12,5,0,11,14,6,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step135679 : Forces 14 118 14 [1,3,0,10,8,12,5,0,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step162259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162261⟩, True.intro⟩, step162262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92280 : Forces 14 118 13 [1,3,0,10,8,12,5,0,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135679
  decide +kernel

theorem step162263 : Forces 14 118 15 [1,3,0,10,8,0,5,12,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162264 : Forces 14 118 15 [1,3,14,10,8,0,5,12,11,0,6,7,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step181138 : Forces 14 118 17 [1,3,0,10,8,14,5,12,11,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181139 : Forces 14 118 17 [1,3,16,10,8,14,5,12,11,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step181140 : Forces 14 118 17 [1,3,0,10,8,14,5,12,11,16,6,7,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step174331 : Forces 14 118 16 [1,3,0,10,8,14,5,12,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step181138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162265 : Forces 14 118 15 [1,3,0,10,8,14,5,12,11,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174331
  decide +kernel

theorem step162266 : Forces 14 118 15 [1,3,0,10,8,0,5,12,11,14,6,7,2] [] Required := by
  refine priced 10000 [(798,p 0x4c831439882c518828c2),(94,p 0x447314318824418820c2),(235,p 0x22398a24418820c2),(141,p 0x22398a1c318818c2),(47,p 0x1e318a1c318818c2),(93,p 0x398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step135680 : Forces 14 118 14 [1,3,0,10,8,0,5,12,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step162263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162264⟩, True.intro⟩, True.intro⟩, step162265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92281 : Forces 14 118 13 [1,3,0,10,8,0,5,12,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135680
  decide +kernel

theorem step92282 : Forces 14 118 13 [1,3,0,10,8,0,5,0,11,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step52915 : Forces 14 118 12 [1,3,0,10,8,0,5,0,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step92278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92279⟩, True.intro⟩, True.intro⟩, step92280⟩, True.intro⟩, step92281⟩, True.intro⟩, step92282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52916 : Forces 14 118 12 [1,3,0,10,8,0,5,0,0,11,6,7,2] [] Required := by
  refine priced 16 [(1,p 0xdae520e44831439882c518828c2),(1,p 0xba64a0e447314318824418820c2),(1,p 0x26890838731818c6)] ?_
  decide +kernel

theorem step28720 : Forces 14 118 11 [1,3,0,10,8,0,5,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step52911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52912⟩, True.intro⟩, True.intro⟩, step52913⟩, True.intro⟩, step52914⟩, step52915⟩, step52916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28721 : Forces 14 118 11 [1,3,0,0,8,10,5,0,0,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step28722 : Forces 14 118 11 [1,3,0,0,8,0,5,10,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step52917 : Forces 14 118 12 [1,3,0,0,8,0,5,0,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step52918 : Forces 14 118 12 [1,3,11,0,8,0,5,0,10,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step92283 : Forces 14 118 13 [1,3,0,11,8,0,5,0,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92284 : Forces 14 118 13 [1,3,12,11,8,0,5,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162267 : Forces 14 118 15 [1,3,0,11,8,12,5,0,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162268 : Forces 14 118 15 [1,3,14,11,8,12,5,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step162269 : Forces 14 118 15 [1,3,0,11,8,12,5,14,10,0,6,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step162270 : Forces 14 118 15 [1,3,0,11,8,12,5,0,10,14,6,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step135681 : Forces 14 118 14 [1,3,0,11,8,12,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step162267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162269⟩, True.intro⟩, step162270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92285 : Forces 14 118 13 [1,3,0,11,8,12,5,0,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135681
  decide +kernel

theorem step162271 : Forces 14 118 15 [1,3,0,11,8,0,5,12,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162272 : Forces 14 118 15 [1,3,14,11,8,0,5,12,10,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step162273 : Forces 14 118 15 [1,3,0,11,8,14,5,12,10,0,6,7,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step162274 : Forces 14 118 15 [1,3,0,11,8,0,5,12,10,14,6,7,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step135682 : Forces 14 118 14 [1,3,0,11,8,0,5,12,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step162271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162272⟩, True.intro⟩, True.intro⟩, step162273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92286 : Forces 14 118 13 [1,3,0,11,8,0,5,12,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135682
  decide +kernel

theorem step92287 : Forces 14 118 13 [1,3,0,11,8,0,5,0,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step52919 : Forces 14 118 12 [1,3,0,11,8,0,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step92283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92284⟩, True.intro⟩, True.intro⟩, step92285⟩, True.intro⟩, step92286⟩, True.intro⟩, step92287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92288 : Forces 14 118 13 [1,3,0,0,8,11,5,0,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step92289 : Forces 14 118 13 [1,3,12,0,8,11,5,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162275 : Forces 14 118 15 [1,3,0,12,8,11,5,0,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162276 : Forces 14 118 15 [1,3,14,12,8,11,5,0,10,0,6,7,2] [] Required := by
  refine priced 9999 [(217,p 0x6cd524a928389418420a),(435,p 0x366a924c941c420c),(1522,p 0x172949264a0e)] ?_
  decide +kernel

theorem step162277 : Forces 14 118 15 [1,3,0,12,8,11,5,14,10,0,6,7,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step162278 : Forces 14 118 15 [1,3,0,12,8,11,5,0,10,14,6,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step135683 : Forces 14 118 14 [1,3,0,12,8,11,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step162275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162277⟩, True.intro⟩, step162278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92290 : Forces 14 118 13 [1,3,0,12,8,11,5,0,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135683
  decide +kernel

theorem step92291 : Forces 14 118 13 [1,3,0,0,8,11,5,12,10,0,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xb94a48b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step92292 : Forces 14 118 13 [1,3,0,0,8,11,5,0,10,12,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x2a4a0e250610828f2c418820c2),(1,p 0x12840b1c318818c2)] ?_
  decide +kernel

theorem step52920 : Forces 14 118 12 [1,3,0,0,8,11,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step92288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92289⟩, step92290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92291⟩, True.intro⟩, step92292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92293 : Forces 14 118 13 [1,3,0,0,8,0,5,11,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step92294 : Forces 14 118 13 [1,3,12,0,8,0,5,11,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162279 : Forces 14 118 15 [1,3,0,12,8,0,5,11,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162280 : Forces 14 118 15 [1,3,14,12,8,0,5,11,10,0,6,7,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step185087 : Forces 14 118 18 [1,3,0,12,8,14,5,11,10,0,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185088 : Forces 14 118 18 [1,3,17,12,8,14,5,11,10,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step185089 : Forces 14 118 18 [1,3,0,12,8,14,5,11,10,17,6,7,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step181141 : Forces 14 118 17 [1,3,0,12,8,14,5,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step185087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174332 : Forces 14 118 16 [1,3,0,12,8,14,5,11,10,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step181141
  decide +kernel

theorem step162281 : Forces 14 118 15 [1,3,0,12,8,14,5,11,10,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174332
  decide +kernel

theorem step162282 : Forces 14 118 15 [1,3,0,12,8,0,5,11,10,14,6,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step135684 : Forces 14 118 14 [1,3,0,12,8,0,5,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step162279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162280⟩, True.intro⟩, True.intro⟩, step162281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92295 : Forces 14 118 13 [1,3,0,12,8,0,5,11,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135684
  decide +kernel

theorem step92296 : Forces 14 118 13 [1,3,0,0,8,12,5,11,10,0,6,7,2] [] Required := by
  refine priced 9999 [(476,p 0x366a92314816a3912c518828c2),(1905,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step92297 : Forces 14 118 13 [1,3,0,0,8,0,5,11,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step52921 : Forces 14 118 12 [1,3,0,0,8,0,5,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step92293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92294⟩, step92295⟩, True.intro⟩, step92296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52922 : Forces 14 118 12 [1,3,0,0,8,0,5,0,10,11,6,7,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c990628f2c518828c2),(422,p 0x54a41c990628f2c518828c2),(94,p 0x4c941c88e628d24418820c2),(235,p 0x4c941c88e628b24418820c2),(141,p 0x4c841c88e62891c318818c2),(47,p 0x4c841c78c62891c318818c2),(93,p 0x21080e63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step28723 : Forces 14 118 11 [1,3,0,0,8,0,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step52917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52918⟩, step52919⟩, True.intro⟩, step52920⟩, True.intro⟩, step52921⟩, True.intro⟩, step52922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28724 : Forces 14 118 11 [1,3,0,0,8,0,5,0,0,10,6,7,2] [] Required := by
  refine priced 10000 [(833,p 0x1b54a41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step15352 : Forces 14 118 10 [1,3,0,0,8,0,5,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step28718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28719⟩, step28720⟩, True.intro⟩, step28721⟩, True.intro⟩, step28722⟩, step28723⟩, step28724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7438 : Forces 14 118 9 [1,3,0,0,8,0,5,0,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step15352
  decide +kernel

theorem step7439 : Forces 14 118 9 [1,3,0,0,0,8,5,0,0,0,6,7,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step7440 : Forces 14 118 9 [1,3,0,0,0,0,5,8,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step28725 : Forces 14 118 11 [1,3,0,0,0,0,5,0,8,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step28726 : Forces 14 118 11 [1,3,10,0,0,0,5,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step52923 : Forces 14 118 12 [1,3,0,10,0,0,5,0,8,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step52924 : Forces 14 118 12 [1,3,11,10,0,0,5,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step92298 : Forces 14 118 13 [1,3,0,10,11,0,5,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92299 : Forces 14 118 13 [1,3,12,10,11,0,5,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162283 : Forces 14 118 15 [1,3,0,10,11,12,5,0,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162284 : Forces 14 118 15 [1,3,14,10,11,12,5,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step181142 : Forces 14 118 17 [1,3,0,10,11,12,5,14,8,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181143 : Forces 14 118 17 [1,3,16,10,11,12,5,14,8,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step181144 : Forces 14 118 17 [1,3,0,10,11,12,5,14,8,16,6,7,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step174333 : Forces 14 118 16 [1,3,0,10,11,12,5,14,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step181142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162285 : Forces 14 118 15 [1,3,0,10,11,12,5,14,8,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174333
  decide +kernel

theorem step162286 : Forces 14 118 15 [1,3,0,10,11,12,5,0,8,14,6,7,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step135685 : Forces 14 118 14 [1,3,0,10,11,12,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step162283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162285⟩, True.intro⟩, step162286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92300 : Forces 14 118 13 [1,3,0,10,11,12,5,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135685
  decide +kernel

theorem step162287 : Forces 14 118 15 [1,3,0,10,11,0,5,12,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162288 : Forces 14 118 15 [1,3,14,10,11,0,5,12,8,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step162289 : Forces 14 118 15 [1,3,0,10,11,14,5,12,8,0,6,7,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step162290 : Forces 14 118 15 [1,3,0,10,11,0,5,12,8,14,6,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step135686 : Forces 14 118 14 [1,3,0,10,11,0,5,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step162287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162288⟩, True.intro⟩, True.intro⟩, step162289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92301 : Forces 14 118 13 [1,3,0,10,11,0,5,12,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135686
  decide +kernel

theorem step92302 : Forces 14 118 13 [1,3,0,10,11,0,5,0,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step52925 : Forces 14 118 12 [1,3,0,10,11,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step92298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92299⟩, True.intro⟩, True.intro⟩, step92300⟩, True.intro⟩, step92301⟩, True.intro⟩, step92302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92303 : Forces 14 118 13 [1,3,0,10,0,11,5,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92304 : Forces 14 118 13 [1,3,12,10,0,11,5,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162291 : Forces 14 118 15 [1,3,0,10,12,11,5,0,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162292 : Forces 14 118 15 [1,3,14,10,12,11,5,0,8,0,6,7,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step162293 : Forces 14 118 15 [1,3,0,10,12,11,5,14,8,0,6,7,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step162294 : Forces 14 118 15 [1,3,0,10,12,11,5,0,8,14,6,7,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step135687 : Forces 14 118 14 [1,3,0,10,12,11,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step162291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162293⟩, True.intro⟩, step162294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92305 : Forces 14 118 13 [1,3,0,10,12,11,5,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135687
  decide +kernel

theorem step162295 : Forces 14 118 15 [1,3,0,10,0,11,5,12,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162296 : Forces 14 118 15 [1,3,14,10,0,11,5,12,8,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step162297 : Forces 14 118 15 [1,3,0,10,14,11,5,12,8,0,6,7,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step162298 : Forces 14 118 15 [1,3,0,10,0,11,5,12,8,14,6,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step135688 : Forces 14 118 14 [1,3,0,10,0,11,5,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step162295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162296⟩, True.intro⟩, step162297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92306 : Forces 14 118 13 [1,3,0,10,0,11,5,12,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135688
  decide +kernel

theorem step92307 : Forces 14 118 13 [1,3,0,10,0,11,5,0,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step52926 : Forces 14 118 12 [1,3,0,10,0,11,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step92303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92304⟩, True.intro⟩, step92305⟩, True.intro⟩, True.intro⟩, step92306⟩, True.intro⟩, step92307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92308 : Forces 14 118 13 [1,3,0,10,0,0,5,11,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step92309 : Forces 14 118 13 [1,3,12,10,0,0,5,11,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162299 : Forces 14 118 15 [1,3,0,10,12,0,5,11,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162300 : Forces 14 118 15 [1,3,14,10,12,0,5,11,8,0,6,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step162301 : Forces 14 118 15 [1,3,0,10,12,14,5,11,8,0,6,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step162302 : Forces 14 118 15 [1,3,0,10,12,0,5,11,8,14,6,7,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step135689 : Forces 14 118 14 [1,3,0,10,12,0,5,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step162299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162300⟩, True.intro⟩, True.intro⟩, step162301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92310 : Forces 14 118 13 [1,3,0,10,12,0,5,11,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135689
  decide +kernel

theorem step162303 : Forces 14 118 15 [1,3,0,10,0,12,5,11,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162304 : Forces 14 118 15 [1,3,14,10,0,12,5,11,8,0,6,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step162305 : Forces 14 118 15 [1,3,0,10,14,12,5,11,8,0,6,7,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step162306 : Forces 14 118 15 [1,3,0,10,0,12,5,11,8,14,6,7,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step135690 : Forces 14 118 14 [1,3,0,10,0,12,5,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step162303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162304⟩, True.intro⟩, step162305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92311 : Forces 14 118 13 [1,3,0,10,0,12,5,11,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135690
  decide +kernel

theorem step92312 : Forces 14 118 13 [1,3,0,10,0,0,5,11,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step52927 : Forces 14 118 12 [1,3,0,10,0,0,5,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step92308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92309⟩, True.intro⟩, step92310⟩, step92311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52928 : Forces 14 118 12 [1,3,0,10,0,0,5,0,8,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step28727 : Forces 14 118 11 [1,3,0,10,0,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step52923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52924⟩, True.intro⟩, step52925⟩, step52926⟩, True.intro⟩, step52927⟩, True.intro⟩, step52928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52929 : Forces 14 118 12 [1,3,0,0,10,0,5,0,8,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step52930 : Forces 14 118 12 [1,3,11,0,10,0,5,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step92313 : Forces 14 118 13 [1,3,0,11,10,0,5,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92314 : Forces 14 118 13 [1,3,12,11,10,0,5,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162307 : Forces 14 118 15 [1,3,0,11,10,12,5,0,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162308 : Forces 14 118 15 [1,3,14,11,10,12,5,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step162309 : Forces 14 118 15 [1,3,0,11,10,12,5,14,8,0,6,7,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step162310 : Forces 14 118 15 [1,3,0,11,10,12,5,0,8,14,6,7,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step135691 : Forces 14 118 14 [1,3,0,11,10,12,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step162307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162309⟩, True.intro⟩, step162310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92315 : Forces 14 118 13 [1,3,0,11,10,12,5,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135691
  decide +kernel

theorem step162311 : Forces 14 118 15 [1,3,0,11,10,0,5,12,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162312 : Forces 14 118 15 [1,3,14,11,10,0,5,12,8,0,6,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step181145 : Forces 14 118 17 [1,3,0,11,10,14,5,12,8,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181146 : Forces 14 118 17 [1,3,16,11,10,14,5,12,8,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step181147 : Forces 14 118 17 [1,3,0,11,10,14,5,12,8,16,6,7,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step174334 : Forces 14 118 16 [1,3,0,11,10,14,5,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step181145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162313 : Forces 14 118 15 [1,3,0,11,10,14,5,12,8,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174334
  decide +kernel

theorem step162314 : Forces 14 118 15 [1,3,0,11,10,0,5,12,8,14,6,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step135692 : Forces 14 118 14 [1,3,0,11,10,0,5,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step162311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162312⟩, True.intro⟩, True.intro⟩, step162313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92316 : Forces 14 118 13 [1,3,0,11,10,0,5,12,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135692
  decide +kernel

theorem step92317 : Forces 14 118 13 [1,3,0,11,10,0,5,0,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step52931 : Forces 14 118 12 [1,3,0,11,10,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step92313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92314⟩, True.intro⟩, True.intro⟩, step92315⟩, True.intro⟩, step92316⟩, True.intro⟩, step92317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92318 : Forces 14 118 13 [1,3,0,0,10,11,5,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step92319 : Forces 14 118 13 [1,3,12,0,10,11,5,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162315 : Forces 14 118 15 [1,3,0,12,10,11,5,0,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162316 : Forces 14 118 15 [1,3,14,12,10,11,5,0,8,0,6,7,2] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step162317 : Forces 14 118 15 [1,3,0,12,10,11,5,14,8,0,6,7,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step162318 : Forces 14 118 15 [1,3,0,12,10,11,5,0,8,14,6,7,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step135693 : Forces 14 118 14 [1,3,0,12,10,11,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step162315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162317⟩, True.intro⟩, step162318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92320 : Forces 14 118 13 [1,3,0,12,10,11,5,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135693
  decide +kernel

theorem step92321 : Forces 14 118 13 [1,3,0,0,10,11,5,12,8,0,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xb94a48b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step92322 : Forces 14 118 13 [1,3,0,0,10,11,5,0,8,12,6,7,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step52932 : Forces 14 118 12 [1,3,0,0,10,11,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step92318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92319⟩, step92320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92321⟩, True.intro⟩, step92322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92323 : Forces 14 118 13 [1,3,0,0,10,0,5,11,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step92324 : Forces 14 118 13 [1,3,12,0,10,0,5,11,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162319 : Forces 14 118 15 [1,3,0,12,10,0,5,11,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162320 : Forces 14 118 15 [1,3,14,12,10,0,5,11,8,0,6,7,2] [] Required := by
  refine priced 10000 [(1111,p 0x1b294922398a),(2222,p 0xa528398c),(2223,p 0x5294)] ?_
  decide +kernel

theorem step162321 : Forces 14 118 15 [1,3,0,12,10,14,5,11,8,0,6,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step162322 : Forces 14 118 15 [1,3,0,12,10,0,5,11,8,14,6,7,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step135694 : Forces 14 118 14 [1,3,0,12,10,0,5,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step162319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162320⟩, True.intro⟩, True.intro⟩, step162321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92325 : Forces 14 118 13 [1,3,0,12,10,0,5,11,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step135694
  decide +kernel

theorem step92326 : Forces 14 118 13 [1,3,0,0,10,12,5,11,8,0,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xb94a48b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step92327 : Forces 14 118 13 [1,3,0,0,10,0,5,11,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step52933 : Forces 14 118 12 [1,3,0,0,10,0,5,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step92323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92324⟩, step92325⟩, True.intro⟩, step92326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52934 : Forces 14 118 12 [1,3,0,0,10,0,5,0,8,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step28728 : Forces 14 118 11 [1,3,0,0,10,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step52929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52930⟩, step52931⟩, True.intro⟩, step52932⟩, True.intro⟩, step52933⟩, True.intro⟩, step52934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28729 : Forces 14 118 11 [1,3,0,0,0,10,5,0,8,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step28730 : Forces 14 118 11 [1,3,0,0,0,0,5,10,8,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step28731 : Forces 14 118 11 [1,3,0,0,0,0,5,0,8,10,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step15353 : Forces 14 118 10 [1,3,0,0,0,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step28725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28726⟩, step28727⟩, step28728⟩, step28729⟩, True.intro⟩, step28730⟩, True.intro⟩, step28731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7441 : Forces 14 118 9 [1,3,0,0,0,0,5,0,8,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step15353
  decide +kernel

theorem step7442 : Forces 14 118 9 [1,3,0,0,0,0,5,0,0,8,6,7,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838f34b1c318818c2)] ?_
  decide +kernel

theorem step3210 : Forces 14 118 8 [1,3,0,0,0,0,5,0,0,0,0,6,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94839344f34518828c2),(2,p 0x36daaa9283913cd24418820c2),(2,p 0x36aa6990838f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
