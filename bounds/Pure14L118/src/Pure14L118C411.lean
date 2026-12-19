import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31700 : Forces 14 118 11 [1,3,0,6,0,0,9,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31701 : Forces 14 118 11 [1,3,10,6,0,0,9,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step58428 : Forces 14 118 12 [1,3,0,6,10,0,9,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step58429 : Forces 14 118 12 [1,3,11,6,10,0,9,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step58430 : Forces 14 118 12 [1,3,0,6,10,11,9,0,0,0,8,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x6d74c941c420c2c418820c2),(1428,p 0xaa64210),(1429,p 0x264210)] ?_
  decide +kernel

theorem step100146 : Forces 14 118 13 [1,3,0,6,10,0,9,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100147 : Forces 14 118 13 [1,3,12,6,10,0,9,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step100148 : Forces 14 118 13 [1,3,0,6,10,12,9,11,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b5c94a04a4e2c518828c2),(3,p 0x2a4a52)] ?_
  decide +kernel

theorem step165318 : Forces 14 118 15 [1,3,0,6,10,0,9,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165319 : Forces 14 118 15 [1,3,14,6,10,0,9,11,12,0,8,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step165320 : Forces 14 118 15 [1,3,0,6,10,14,9,11,12,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step165321 : Forces 14 118 15 [1,3,0,6,10,0,9,11,12,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step140886 : Forces 14 118 14 [1,3,0,6,10,0,9,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step165318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165319⟩, True.intro⟩, True.intro⟩, step165320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100149 : Forces 14 118 13 [1,3,0,6,10,0,9,11,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140886
  decide +kernel

theorem step100150 : Forces 14 118 13 [1,3,0,6,10,0,9,11,0,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step58431 : Forces 14 118 12 [1,3,0,6,10,0,9,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step100146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100147⟩, True.intro⟩, True.intro⟩, step100148⟩, True.intro⟩, True.intro⟩, step100149⟩, step100150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100151 : Forces 14 118 13 [1,3,0,6,10,0,9,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step100152 : Forces 14 118 13 [1,3,12,6,10,0,9,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step100153 : Forces 14 118 13 [1,3,0,6,10,12,9,0,11,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c420c2c518828c2),(3,p 0x4210)] ?_
  decide +kernel

theorem step165322 : Forces 14 118 15 [1,3,0,6,10,0,9,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165323 : Forces 14 118 15 [1,3,14,6,10,0,9,12,11,0,8,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step165324 : Forces 14 118 15 [1,3,0,6,10,14,9,12,11,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step165325 : Forces 14 118 15 [1,3,0,6,10,0,9,12,11,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step140887 : Forces 14 118 14 [1,3,0,6,10,0,9,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165323⟩, True.intro⟩, True.intro⟩, step165324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100154 : Forces 14 118 13 [1,3,0,6,10,0,9,12,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140887
  decide +kernel

theorem step100155 : Forces 14 118 13 [1,3,0,6,10,0,9,0,11,12,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step58432 : Forces 14 118 12 [1,3,0,6,10,0,9,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step100151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100152⟩, True.intro⟩, True.intro⟩, step100153⟩, True.intro⟩, step100154⟩, True.intro⟩, step100155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58433 : Forces 14 118 12 [1,3,0,6,10,0,9,0,0,11,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xdaa4a0e44831439882c518828c2),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step31702 : Forces 14 118 11 [1,3,0,6,10,0,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step58428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58429⟩, True.intro⟩, True.intro⟩, step58430⟩, True.intro⟩, step58431⟩, step58432⟩, step58433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58434 : Forces 14 118 12 [1,3,0,6,0,10,9,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250622394834518828c2),(2,p 0x36aaa4a0e21061e314824418820c2),(2,p 0x5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step58435 : Forces 14 118 12 [1,3,11,6,0,10,9,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step58436 : Forces 14 118 12 [1,3,0,6,11,10,9,0,0,0,8,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x6d74c941c420c2c418820c2),(1428,p 0xaa64210),(1429,p 0x264210)] ?_
  decide +kernel

theorem step100156 : Forces 14 118 13 [1,3,0,6,0,10,9,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step100157 : Forces 14 118 13 [1,3,12,6,0,10,9,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step100158 : Forces 14 118 13 [1,3,0,6,12,10,9,11,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step165326 : Forces 14 118 15 [1,3,0,6,0,10,9,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165327 : Forces 14 118 15 [1,3,14,6,0,10,9,11,12,0,8,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step165328 : Forces 14 118 15 [1,3,0,6,14,10,9,11,12,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step165329 : Forces 14 118 15 [1,3,0,6,0,10,9,11,12,14,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step140888 : Forces 14 118 14 [1,3,0,6,0,10,9,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step165326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165327⟩, True.intro⟩, step165328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100159 : Forces 14 118 13 [1,3,0,6,0,10,9,11,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140888
  decide +kernel

theorem step100160 : Forces 14 118 13 [1,3,0,6,0,10,9,11,0,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step58437 : Forces 14 118 12 [1,3,0,6,0,10,9,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step100156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100157⟩, True.intro⟩, step100158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100159⟩, step100160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100161 : Forces 14 118 13 [1,3,0,6,0,10,9,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step100162 : Forces 14 118 13 [1,3,12,6,0,10,9,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165330 : Forces 14 118 15 [1,3,0,6,12,10,9,0,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step165331 : Forces 14 118 15 [1,3,14,6,12,10,9,0,11,0,8,5,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step182013 : Forces 14 118 17 [1,3,0,6,12,10,9,14,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182014 : Forces 14 118 17 [1,3,16,6,12,10,9,14,11,0,8,5,2] [] Required := by
  refine collision 1 4 7 9 25 ?_
  decide +kernel

theorem step182015 : Forces 14 118 17 [1,3,0,6,12,10,9,14,11,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step175881 : Forces 14 118 16 [1,3,0,6,12,10,9,14,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step182013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165332 : Forces 14 118 15 [1,3,0,6,12,10,9,14,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175881
  decide +kernel

theorem step165333 : Forces 14 118 15 [1,3,0,6,12,10,9,0,11,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step140889 : Forces 14 118 14 [1,3,0,6,12,10,9,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165332⟩, True.intro⟩, step165333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100163 : Forces 14 118 13 [1,3,0,6,12,10,9,0,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140889
  decide +kernel

theorem step165334 : Forces 14 118 15 [1,3,0,6,0,10,9,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165335 : Forces 14 118 15 [1,3,14,6,0,10,9,12,11,0,8,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step182016 : Forces 14 118 17 [1,3,0,6,14,10,9,12,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182017 : Forces 14 118 17 [1,3,16,6,14,10,9,12,11,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step182018 : Forces 14 118 17 [1,3,0,6,14,10,9,12,11,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step175882 : Forces 14 118 16 [1,3,0,6,14,10,9,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step182016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165336 : Forces 14 118 15 [1,3,0,6,14,10,9,12,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175882
  decide +kernel

theorem step165337 : Forces 14 118 15 [1,3,0,6,0,10,9,12,11,14,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step140890 : Forces 14 118 14 [1,3,0,6,0,10,9,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165335⟩, True.intro⟩, step165336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100164 : Forces 14 118 13 [1,3,0,6,0,10,9,12,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140890
  decide +kernel

theorem step100165 : Forces 14 118 13 [1,3,0,6,0,10,9,0,11,12,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step58438 : Forces 14 118 12 [1,3,0,6,0,10,9,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step100161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100162⟩, True.intro⟩, step100163⟩, True.intro⟩, True.intro⟩, step100164⟩, True.intro⟩, step100165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58439 : Forces 14 118 12 [1,3,0,6,0,10,9,0,0,11,8,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step31703 : Forces 14 118 11 [1,3,0,6,0,10,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step58434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58435⟩, True.intro⟩, step58436⟩, True.intro⟩, True.intro⟩, step58437⟩, step58438⟩, step58439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58440 : Forces 14 118 12 [1,3,0,6,0,0,9,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step58441 : Forces 14 118 12 [1,3,11,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step100166 : Forces 14 118 13 [1,3,0,6,11,0,9,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100167 : Forces 14 118 13 [1,3,12,6,11,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165338 : Forces 14 118 15 [1,3,0,6,11,12,9,10,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step165339 : Forces 14 118 15 [1,3,14,6,11,12,9,10,0,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step182019 : Forces 14 118 17 [1,3,0,6,11,12,9,10,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182020 : Forces 14 118 17 [1,3,16,6,11,12,9,10,14,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 33 ?_
  decide +kernel

theorem step182021 : Forces 14 118 17 [1,3,0,6,11,12,9,10,14,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step175883 : Forces 14 118 16 [1,3,0,6,11,12,9,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step182019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165340 : Forces 14 118 15 [1,3,0,6,11,12,9,10,14,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175883
  decide +kernel

theorem step165341 : Forces 14 118 15 [1,3,0,6,11,12,9,10,0,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step140891 : Forces 14 118 14 [1,3,0,6,11,12,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step165338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165340⟩, step165341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100168 : Forces 14 118 13 [1,3,0,6,11,12,9,10,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140891
  decide +kernel

theorem step165342 : Forces 14 118 15 [1,3,0,6,11,0,9,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165343 : Forces 14 118 15 [1,3,14,6,11,0,9,10,12,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step165344 : Forces 14 118 15 [1,3,0,6,11,14,9,10,12,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165345 : Forces 14 118 15 [1,3,0,6,11,0,9,10,12,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step140892 : Forces 14 118 14 [1,3,0,6,11,0,9,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step165342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165343⟩, True.intro⟩, True.intro⟩, step165344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100169 : Forces 14 118 13 [1,3,0,6,11,0,9,10,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140892
  decide +kernel

theorem step165346 : Forces 14 118 15 [1,3,0,6,11,0,9,10,0,12,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step165347 : Forces 14 118 15 [1,3,14,6,11,0,9,10,0,12,8,5,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step165348 : Forces 14 118 15 [1,3,0,6,11,14,9,10,0,12,8,5,2] [] Required := by
  refine collision 4 6 9 12 25 ?_
  decide +kernel

theorem step165349 : Forces 14 118 15 [1,3,0,6,11,0,9,10,14,12,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step140893 : Forces 14 118 14 [1,3,0,6,11,0,9,10,0,12,8,5,2] [] Required := by
  refine splitGap ?_ step165346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165347⟩, True.intro⟩, True.intro⟩, step165348⟩, True.intro⟩, True.intro⟩, step165349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100170 : Forces 14 118 13 [1,3,0,6,11,0,9,10,0,12,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140893
  decide +kernel

theorem step58442 : Forces 14 118 12 [1,3,0,6,11,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step100166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100167⟩, True.intro⟩, True.intro⟩, step100168⟩, True.intro⟩, True.intro⟩, step100169⟩, step100170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100171 : Forces 14 118 13 [1,3,0,6,0,11,9,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step100172 : Forces 14 118 13 [1,3,12,6,0,11,9,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165350 : Forces 14 118 15 [1,3,0,6,12,11,9,10,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step165351 : Forces 14 118 15 [1,3,14,6,12,11,9,10,0,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step182022 : Forces 14 118 17 [1,3,0,6,12,11,9,10,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182023 : Forces 14 118 17 [1,3,16,6,12,11,9,10,14,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step182024 : Forces 14 118 17 [1,3,0,6,12,11,9,10,14,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step175884 : Forces 14 118 16 [1,3,0,6,12,11,9,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step182022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165352 : Forces 14 118 15 [1,3,0,6,12,11,9,10,14,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175884
  decide +kernel

theorem step165353 : Forces 14 118 15 [1,3,0,6,12,11,9,10,0,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step140894 : Forces 14 118 14 [1,3,0,6,12,11,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step165350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165352⟩, step165353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100173 : Forces 14 118 13 [1,3,0,6,12,11,9,10,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140894
  decide +kernel

theorem step165354 : Forces 14 118 15 [1,3,0,6,0,11,9,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165355 : Forces 14 118 15 [1,3,14,6,0,11,9,10,12,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step165356 : Forces 14 118 15 [1,3,0,6,14,11,9,10,12,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165357 : Forces 14 118 15 [1,3,0,6,0,11,9,10,12,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step140895 : Forces 14 118 14 [1,3,0,6,0,11,9,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step165354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165355⟩, True.intro⟩, step165356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100174 : Forces 14 118 13 [1,3,0,6,0,11,9,10,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140895
  decide +kernel

theorem step100175 : Forces 14 118 13 [1,3,0,6,0,11,9,10,0,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step58443 : Forces 14 118 12 [1,3,0,6,0,11,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step100171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100172⟩, True.intro⟩, step100173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100174⟩, step100175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100176 : Forces 14 118 13 [1,3,0,6,0,0,9,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step100177 : Forces 14 118 13 [1,3,12,6,0,0,9,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165358 : Forces 14 118 15 [1,3,0,6,12,0,9,10,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165359 : Forces 14 118 15 [1,3,14,6,12,0,9,10,11,0,8,5,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step182025 : Forces 14 118 17 [1,3,0,6,12,14,9,10,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182026 : Forces 14 118 17 [1,3,16,6,12,14,9,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step182027 : Forces 14 118 17 [1,3,0,6,12,14,9,10,11,16,8,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step175885 : Forces 14 118 16 [1,3,0,6,12,14,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step182025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165360 : Forces 14 118 15 [1,3,0,6,12,14,9,10,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175885
  decide +kernel

theorem step182028 : Forces 14 118 17 [1,3,0,6,12,0,9,10,11,14,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step182029 : Forces 14 118 17 [1,3,16,6,12,0,9,10,11,14,8,5,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step182030 : Forces 14 118 17 [1,3,0,6,12,16,9,10,11,14,8,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step175886 : Forces 14 118 16 [1,3,0,6,12,0,9,10,11,14,8,5,2] [] Required := by
  refine splitGap ?_ step182028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182029⟩, True.intro⟩, True.intro⟩, step182030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165361 : Forces 14 118 15 [1,3,0,6,12,0,9,10,11,14,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175886
  decide +kernel

theorem step140896 : Forces 14 118 14 [1,3,0,6,12,0,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165359⟩, True.intro⟩, True.intro⟩, step165360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100178 : Forces 14 118 13 [1,3,0,6,12,0,9,10,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140896
  decide +kernel

theorem step100179 : Forces 14 118 13 [1,3,0,6,0,12,9,10,11,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step100180 : Forces 14 118 13 [1,3,0,6,0,0,9,10,11,12,8,5,2] [] Required := by
  refine priced 10002 [(638,p 0x9a239482c518828c2),(426,p 0x99e39482c418820c2),(213,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step58444 : Forces 14 118 12 [1,3,0,6,0,0,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step100176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100177⟩, True.intro⟩, step100178⟩, step100179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58445 : Forces 14 118 12 [1,3,0,6,0,0,9,10,0,11,8,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step31704 : Forces 14 118 11 [1,3,0,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step58440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58441⟩, True.intro⟩, step58442⟩, step58443⟩, True.intro⟩, True.intro⟩, step58444⟩, step58445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58446 : Forces 14 118 12 [1,3,0,6,0,0,9,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step58447 : Forces 14 118 12 [1,3,11,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step100181 : Forces 14 118 13 [1,3,0,6,11,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step100182 : Forces 14 118 13 [1,3,12,6,11,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step100183 : Forces 14 118 13 [1,3,0,6,11,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c420c2c518828c2),(3,p 0x4210)] ?_
  decide +kernel

theorem step165362 : Forces 14 118 15 [1,3,0,6,11,0,9,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165363 : Forces 14 118 15 [1,3,14,6,11,0,9,12,10,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step165364 : Forces 14 118 15 [1,3,0,6,11,14,9,12,10,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165365 : Forces 14 118 15 [1,3,0,6,11,0,9,12,10,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step140897 : Forces 14 118 14 [1,3,0,6,11,0,9,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165363⟩, True.intro⟩, True.intro⟩, step165364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100184 : Forces 14 118 13 [1,3,0,6,11,0,9,12,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140897
  decide +kernel

theorem step100185 : Forces 14 118 13 [1,3,0,6,11,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step58448 : Forces 14 118 12 [1,3,0,6,11,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step100181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100182⟩, True.intro⟩, True.intro⟩, step100183⟩, True.intro⟩, step100184⟩, True.intro⟩, step100185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100186 : Forces 14 118 13 [1,3,0,6,0,11,9,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step100187 : Forces 14 118 13 [1,3,12,6,0,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165366 : Forces 14 118 15 [1,3,0,6,12,11,9,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step165367 : Forces 14 118 15 [1,3,14,6,12,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step165368 : Forces 14 118 15 [1,3,0,6,12,11,9,14,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step165369 : Forces 14 118 15 [1,3,0,6,12,11,9,0,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step140898 : Forces 14 118 14 [1,3,0,6,12,11,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165368⟩, True.intro⟩, step165369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100188 : Forces 14 118 13 [1,3,0,6,12,11,9,0,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140898
  decide +kernel

theorem step165370 : Forces 14 118 15 [1,3,0,6,0,11,9,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165371 : Forces 14 118 15 [1,3,14,6,0,11,9,12,10,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step165372 : Forces 14 118 15 [1,3,0,6,14,11,9,12,10,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165373 : Forces 14 118 15 [1,3,0,6,0,11,9,12,10,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step140899 : Forces 14 118 14 [1,3,0,6,0,11,9,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165371⟩, True.intro⟩, step165372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100189 : Forces 14 118 13 [1,3,0,6,0,11,9,12,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140899
  decide +kernel

theorem step100190 : Forces 14 118 13 [1,3,0,6,0,11,9,0,10,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step58449 : Forces 14 118 12 [1,3,0,6,0,11,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step100186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100187⟩, True.intro⟩, step100188⟩, True.intro⟩, True.intro⟩, step100189⟩, True.intro⟩, step100190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100191 : Forces 14 118 13 [1,3,0,6,0,0,9,11,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step100192 : Forces 14 118 13 [1,3,12,6,0,0,9,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165374 : Forces 14 118 15 [1,3,0,6,12,0,9,11,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165375 : Forces 14 118 15 [1,3,14,6,12,0,9,11,10,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step182031 : Forces 14 118 17 [1,3,0,6,12,14,9,11,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182032 : Forces 14 118 17 [1,3,16,6,12,14,9,11,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182033 : Forces 14 118 17 [1,3,0,6,12,14,9,11,10,16,8,5,2] [] Required := by
  refine collision 3 7 8 13 41 ?_
  decide +kernel

theorem step175887 : Forces 14 118 16 [1,3,0,6,12,14,9,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step182031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165376 : Forces 14 118 15 [1,3,0,6,12,14,9,11,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175887
  decide +kernel

theorem step165377 : Forces 14 118 15 [1,3,0,6,12,0,9,11,10,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step140900 : Forces 14 118 14 [1,3,0,6,12,0,9,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165375⟩, True.intro⟩, True.intro⟩, step165376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100193 : Forces 14 118 13 [1,3,0,6,12,0,9,11,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140900
  decide +kernel

theorem step100194 : Forces 14 118 13 [1,3,0,6,0,12,9,11,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step100195 : Forces 14 118 13 [1,3,0,6,0,0,9,11,10,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step58450 : Forces 14 118 12 [1,3,0,6,0,0,9,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step100191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100192⟩, True.intro⟩, step100193⟩, step100194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58451 : Forces 14 118 12 [1,3,0,6,0,0,9,0,10,11,8,5,2] [] Required := by
  refine priced 10000 [(175,p 0x5ca41c9a2414834518828c2),(351,p 0x5ca41c9a2394834518828c2),(176,p 0x54941c99e39482c518828c2),(351,p 0x54941c89e314824418820c2),(175,p 0x4c941c89a314824418820c2),(176,p 0x8420318c),(175,p 0x4210)] ?_
  decide +kernel

theorem step31705 : Forces 14 118 11 [1,3,0,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step58446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58447⟩, True.intro⟩, step58448⟩, step58449⟩, True.intro⟩, step58450⟩, True.intro⟩, step58451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31706 : Forces 14 118 11 [1,3,0,6,0,0,9,0,0,10,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x1b54941c89e39482c518828c2),(1,p 0x1b54941c89e39482c418820c2),(4,p 0x1754941c89e314824418820c2),(2,p 0x21081a294a),(2,p 0x8420294a)] ?_
  decide +kernel

theorem step17308 : Forces 14 118 10 [1,3,0,6,0,0,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step31700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31701⟩, True.intro⟩, step31702⟩, step31703⟩, True.intro⟩, step31704⟩, step31705⟩, step31706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
