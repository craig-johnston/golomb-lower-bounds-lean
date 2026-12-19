import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22511 : Forces 14 118 10 [3,1,0,0,0,8,6,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step22512 : Forces 14 118 10 [3,1,9,0,0,8,6,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0xdb6aaa4a0e21061e68841842082102),(1428,p 0x1755321081a2108)] ?_
  decide +kernel

theorem step42471 : Forces 14 118 11 [3,1,0,9,0,8,6,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step42472 : Forces 14 118 11 [3,1,10,9,0,8,6,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step42473 : Forces 14 118 11 [3,1,0,9,10,8,6,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x36db6a948389418420a2c518828c2),(357,p 0x1b6554c941c420c24418820c2),(358,p 0x1b6554c941c420c24318818c2)] ?_
  decide +kernel

theorem step42474 : Forces 14 118 11 [3,1,0,9,0,8,6,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(263,p 0x6db5ca4a0524e25262239482c518820c2),(526,p 0x6db5ca4a04a4e252622394824418820c2),(527,p 0x6db54a4a04a4e25261e314824418820c2),(263,p 0x36caa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step81132 : Forces 14 118 12 [3,1,0,9,0,8,6,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step81133 : Forces 14 118 12 [3,1,11,9,0,8,6,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(81,p 0x36d9aa49729071483131ca40c51862883142),(806,p 0x36d9aa495290712830f1ca40a51852882942),(323,p 0x6d52949264a0e21061a2948),(322,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step81134 : Forces 14 118 12 [3,1,0,9,11,8,6,0,10,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa4972907148309414420834618830c2),(1,p 0x36d9aa4952907128309414420834618830c2),(2,p 0x1b6cd524a928389418420a2c518820c2)] ?_
  decide +kernel

theorem step81135 : Forces 14 118 12 [3,1,0,9,0,8,6,11,10,0,0,5,2] [] Required := by
  refine priced 10002 [(111,p 0x36d9aa48c520528e294626414834618830c2),(556,p 0xdb65a92294822394824418820c2),(666,p 0xdb6529229481e314824418820c2),(223,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step81136 : Forces 14 118 12 [3,1,0,9,0,8,6,0,10,11,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692a520e25062239482c518828c2),(666,p 0x1b356a2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step81137 : Forces 14 118 12 [3,1,0,9,0,8,6,0,10,0,11,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1b2d492a4a0e250622394824418820c2),(555,p 0x1b2d49264a0e21061e394824418820c2),(556,p 0x1b2949264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step42475 : Forces 14 118 11 [3,1,0,9,0,8,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step81132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81133⟩, True.intro⟩, step81134⟩, True.intro⟩, True.intro⟩, step81135⟩, True.intro⟩, step81136⟩, step81137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42476 : Forces 14 118 11 [3,1,0,9,0,8,6,0,0,10,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8daa520e250622394834618828c2),(445,p 0x6cd5a8daa520e25062239482c518820c2),(666,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step42477 : Forces 14 118 11 [3,1,0,9,0,8,6,0,0,0,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x36aa64a0e21061e314824418820c2),(1666,p 0x154c8420294a)] ?_
  decide +kernel

theorem step22513 : Forces 14 118 10 [3,1,0,9,0,8,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42472⟩, True.intro⟩, step42473⟩, True.intro⟩, True.intro⟩, step42474⟩, step42475⟩, step42476⟩, step42477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42478 : Forces 14 118 11 [3,1,0,0,9,8,6,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step42479 : Forces 14 118 11 [3,1,10,0,9,8,6,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step42480 : Forces 14 118 11 [3,1,0,10,9,8,6,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x36db6a948389418420a2c518828c2),(357,p 0x1b6554c941c420c24418820c2),(358,p 0x1b6554c941c420c24318818c2)] ?_
  decide +kernel

theorem step42481 : Forces 14 118 11 [3,1,0,0,9,8,6,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(588,p 0x36dae5250292712930f2c518820c2),(588,p 0x1b6d5292812938d24418820c2),(589,p 0x1b5d5252812938b1c318818c2)] ?_
  decide +kernel

theorem step81138 : Forces 14 118 12 [3,1,0,0,9,8,6,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step81139 : Forces 14 118 12 [3,1,11,0,9,8,6,0,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084202108)] ?_
  decide +kernel

theorem step81140 : Forces 14 118 12 [3,1,0,11,9,8,6,0,10,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa4972907148309414420834618830c2),(1,p 0x36d9aa4952907128309414420834618830c2),(2,p 0x1b6cd524a928389418420a2c518820c2)] ?_
  decide +kernel

theorem step81141 : Forces 14 118 12 [3,1,0,0,9,8,6,11,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step81142 : Forces 14 118 12 [3,1,0,0,9,8,6,0,10,11,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e250610828f2c518828c2),(477,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step129250 : Forces 14 118 13 [3,1,0,0,9,8,6,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step129251 : Forces 14 118 13 [3,1,12,0,9,8,6,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step129252 : Forces 14 118 13 [3,1,0,12,9,8,6,0,10,0,11,5,2] [] Required := by
  refine priced 8 [(1,p 0x6cc524a928389418420a2c518820c2)] ?_
  decide +kernel

theorem step129253 : Forces 14 118 13 [3,1,0,0,9,8,6,12,10,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step129254 : Forces 14 118 13 [3,1,0,0,9,8,6,0,10,12,11,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step81143 : Forces 14 118 12 [3,1,0,0,9,8,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step129250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129251⟩, step129252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129253⟩, True.intro⟩, step129254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42482 : Forces 14 118 11 [3,1,0,0,9,8,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step81138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81139⟩, step81140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81141⟩, True.intro⟩, step81142⟩, step81143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81144 : Forces 14 118 12 [3,1,0,0,9,8,6,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step81145 : Forces 14 118 12 [3,1,11,0,9,8,6,0,0,10,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad46d7290712830841478c41862082902),(476,p 0x366ad45d5250710830841468a41852082902),(1905,p 0x2d6b264210)] ?_
  decide +kernel

theorem step81146 : Forces 14 118 12 [3,1,0,11,9,8,6,0,0,10,0,5,2] [] Required := by
  refine priced 10001 [(649,p 0x366ad46d5290712830841442082c518828c2),(260,p 0x1b356a36a928388418420a2c518828c2),(130,p 0x1b356a2ea928388418420a2c518820c2),(130,p 0x1b356a2e9928388418420a24418820c2)] ?_
  decide +kernel

theorem step81147 : Forces 14 118 12 [3,1,0,0,9,8,6,11,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step129255 : Forces 14 118 13 [3,1,0,0,9,8,6,0,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step129256 : Forces 14 118 13 [3,1,12,0,9,8,6,0,11,10,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x1b356a1ab495290712830941478c41862083102),(715,p 0x18b5884202108),(2142,p 0xb5ac4210)] ?_
  decide +kernel

theorem step129257 : Forces 14 118 13 [3,1,0,12,9,8,6,0,11,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step129258 : Forces 14 118 13 [3,1,0,0,9,8,6,12,11,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step129259 : Forces 14 118 13 [3,1,0,0,9,8,6,0,11,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step81148 : Forces 14 118 12 [3,1,0,0,9,8,6,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step129255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129256⟩, step129257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129258⟩, True.intro⟩, True.intro⟩, step129259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81149 : Forces 14 118 12 [3,1,0,0,9,8,6,0,0,10,11,5,2] [] Required := by
  refine priced 80 [(6,p 0xdaa520e250610828f2c518828c2),(1,p 0x553210710830d24418820c2),(1,p 0x553210710830b24418818c2),(4,p 0x553210710830b1c318818c2),(1,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step42483 : Forces 14 118 11 [3,1,0,0,9,8,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step81144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81145⟩, step81146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81147⟩, step81148⟩, True.intro⟩, step81149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42484 : Forces 14 118 11 [3,1,0,0,9,8,6,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step22514 : Forces 14 118 10 [3,1,0,0,9,8,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42479⟩, step42480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42481⟩, step42482⟩, step42483⟩, step42484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22515 : Forces 14 118 10 [3,1,0,0,0,8,6,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(345,p 0xdb6b94940a49c4a4c44f2c518820c2),(345,p 0xdb6b94940a49c4a4c44f24418820c2),(344,p 0xdb6a94940949c4a4c44d24418820c2),(345,p 0x6db54a4a04a4e3cd24418820c2),(345,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step42485 : Forces 14 118 11 [3,1,0,0,0,8,6,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step42486 : Forces 14 118 11 [3,1,10,0,0,8,6,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step81150 : Forces 14 118 12 [3,1,0,10,0,8,6,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step81151 : Forces 14 118 12 [3,1,11,10,0,8,6,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x36d9aa49529071283111ca40a51852882942),(715,p 0x6d92949264a0e21061e2948)] ?_
  decide +kernel

theorem step81152 : Forces 14 118 12 [3,1,0,10,11,8,6,0,9,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x1b6cc524a928389418420a2c518820c2)] ?_
  decide +kernel

theorem step81153 : Forces 14 118 12 [3,1,0,10,0,8,6,11,9,0,0,5,2] [] Required := by
  refine priced 10002 [(111,p 0x36d9aa48c520528e294626414834618830c2),(556,p 0xdb65a92294822394824418820c2),(666,p 0xdb6529229481e314824418820c2),(223,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step81154 : Forces 14 118 12 [3,1,0,10,0,8,6,0,9,11,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692a520e25062239482c518828c2),(666,p 0x1b356a2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step129260 : Forces 14 118 13 [3,1,0,10,0,8,6,0,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step129261 : Forces 14 118 13 [3,1,12,10,0,8,6,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step158766 : Forces 14 118 14 [3,1,0,10,12,8,6,0,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step158767 : Forces 14 118 14 [3,1,13,10,12,8,6,0,9,0,11,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step158768 : Forces 14 118 14 [3,1,0,10,12,8,6,13,9,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step158769 : Forces 14 118 14 [3,1,0,10,12,8,6,0,9,13,11,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step129262 : Forces 14 118 13 [3,1,0,10,12,8,6,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step158766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158768⟩, True.intro⟩, step158769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129263 : Forces 14 118 13 [3,1,0,10,0,8,6,12,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step129264 : Forces 14 118 13 [3,1,0,10,0,8,6,0,9,12,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step81155 : Forces 14 118 12 [3,1,0,10,0,8,6,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step129260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129261⟩, True.intro⟩, step129262⟩, True.intro⟩, True.intro⟩, step129263⟩, True.intro⟩, step129264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42487 : Forces 14 118 11 [3,1,0,10,0,8,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step81150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81151⟩, True.intro⟩, step81152⟩, True.intro⟩, True.intro⟩, step81153⟩, True.intro⟩, step81154⟩, step81155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81156 : Forces 14 118 12 [3,1,0,0,10,8,6,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step81157 : Forces 14 118 12 [3,1,11,0,10,8,6,0,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084202108)] ?_
  decide +kernel

theorem step81158 : Forces 14 118 12 [3,1,0,11,10,8,6,0,9,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x1b6cc524a928389418420a2c518820c2)] ?_
  decide +kernel

theorem step81159 : Forces 14 118 12 [3,1,0,0,10,8,6,11,9,0,0,5,2] [] Required := by
  refine priced 10004 [(179,p 0x1b6cd5246290294714a3113c718830c2),(178,p 0x1b6cd5246290294714a31134618830c2),(179,p 0x1b6cd5245a90294714a31134618830c2),(1071,p 0x36b94a48b1c318818c2)] ?_
  decide +kernel

theorem step81160 : Forces 14 118 12 [3,1,0,0,10,8,6,0,9,11,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e250610828f2c518828c2),(477,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step81161 : Forces 14 118 12 [3,1,0,0,10,8,6,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step42488 : Forces 14 118 11 [3,1,0,0,10,8,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step81156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81157⟩, step81158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81159⟩, True.intro⟩, step81160⟩, step81161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42489 : Forces 14 118 11 [3,1,0,0,0,8,6,10,9,0,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x1b6cb524529044d24418820c2),(834,p 0x1b64a524529044d24418820c2)] ?_
  decide +kernel

theorem step81162 : Forces 14 118 12 [3,1,0,0,0,8,6,0,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step81163 : Forces 14 118 12 [3,1,11,0,0,8,6,0,9,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step81164 : Forces 14 118 12 [3,1,0,11,0,8,6,0,9,10,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x366ad435692a520e290622394834618828c2),(312,p 0x366ad435692a520e25062239482c518828c2),(312,p 0x366ad42d692a4a0e25061e314824418820c2),(313,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step81165 : Forces 14 118 12 [3,1,0,0,11,8,6,0,9,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step81166 : Forces 14 118 12 [3,1,0,0,0,8,6,11,9,10,0,5,2] [] Required := by
  refine priced 10000 [(465,p 0xd9ab50d5a45ad04cf34618828c2),(698,p 0x6cd5a85ad23cd24418820c2),(116,p 0x6ad63491c318818c2),(116,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step81167 : Forces 14 118 12 [3,1,0,0,0,8,6,0,9,10,11,5,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c4a0c44f2c518828c2),(422,p 0x54a41c4a0c44f2c518828c2),(94,p 0x4c941c420c3cd24418820c2),(235,p 0x4c941c420c3cb24418820c2),(141,p 0x4c841c420c3c91c318818c2),(47,p 0x26420e3491c318818c2),(93,p 0x42102c91c318818c2)] ?_
  decide +kernel

theorem step42490 : Forces 14 118 11 [3,1,0,0,0,8,6,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step81162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81163⟩, step81164⟩, step81165⟩, True.intro⟩, True.intro⟩, step81166⟩, True.intro⟩, True.intro⟩, step81167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81168 : Forces 14 118 12 [3,1,0,0,0,8,6,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step81169 : Forces 14 118 12 [3,1,11,0,0,8,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step129265 : Forces 14 118 13 [3,1,0,11,0,8,6,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step129266 : Forces 14 118 13 [3,1,12,11,0,8,6,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(769,p 0x366a9254941c4a0c3c72902946),(1539,p 0x2a52924c841c314a),(1538,p 0x294a)] ?_
  decide +kernel

theorem step158770 : Forces 14 118 14 [3,1,0,11,12,8,6,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step158771 : Forces 14 118 14 [3,1,13,11,12,8,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step184654 : Forces 14 118 17 [3,1,0,11,12,8,6,13,9,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184655 : Forces 14 118 17 [3,1,16,11,12,8,6,13,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step184656 : Forces 14 118 17 [3,1,0,11,12,8,6,13,9,16,10,5,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step180332 : Forces 14 118 16 [3,1,0,11,12,8,6,13,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step184654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172728 : Forces 14 118 15 [3,1,0,11,12,8,6,13,9,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step180332
  decide +kernel

theorem step158772 : Forces 14 118 14 [3,1,0,11,12,8,6,13,9,0,10,5,2] [] Required := by
  refine advance 5 7 ?_ step172728
  decide +kernel

theorem step158773 : Forces 14 118 14 [3,1,0,11,12,8,6,0,9,13,10,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step129267 : Forces 14 118 13 [3,1,0,11,12,8,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step158770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158772⟩, True.intro⟩, step158773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129268 : Forces 14 118 13 [3,1,0,11,0,8,6,12,9,0,10,5,2] [] Required := by
  refine priced 10002 [(833,p 0x365a92294822394824418820c2),(834,p 0x1b29491e314824418820c2)] ?_
  decide +kernel

theorem step129269 : Forces 14 118 13 [3,1,0,11,0,8,6,0,9,12,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step81170 : Forces 14 118 12 [3,1,0,11,0,8,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step129265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129266⟩, True.intro⟩, step129267⟩, True.intro⟩, True.intro⟩, step129268⟩, True.intro⟩, step129269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129270 : Forces 14 118 13 [3,1,0,0,11,8,6,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step129271 : Forces 14 118 13 [3,1,12,0,11,8,6,0,9,0,10,5,2] [] Required := by
  refine priced 2 [(2,p 0xa5282108)] ?_
  decide +kernel

theorem step158774 : Forces 14 118 14 [3,1,0,12,11,8,6,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step158775 : Forces 14 118 14 [3,1,13,12,11,8,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158776 : Forces 14 118 14 [3,1,0,12,11,8,6,13,9,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step158777 : Forces 14 118 14 [3,1,0,12,11,8,6,0,9,13,10,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step129272 : Forces 14 118 13 [3,1,0,12,11,8,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step158774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158776⟩, True.intro⟩, step158777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129273 : Forces 14 118 13 [3,1,0,0,11,8,6,12,9,0,10,5,2] [] Required := by
  refine priced 10003 [(667,p 0x366a922d4814a38f2c518828c2),(1333,p 0xa94a48b1c318818c2),(667,p 0x2108)] ?_
  decide +kernel

theorem step129274 : Forces 14 118 13 [3,1,0,0,11,8,6,0,9,12,10,5,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e250610828f2c518820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step81171 : Forces 14 118 12 [3,1,0,0,11,8,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step129270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129271⟩, step129272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129273⟩, True.intro⟩, step129274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81172 : Forces 14 118 12 [3,1,0,0,0,8,6,11,9,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step81173 : Forces 14 118 12 [3,1,0,0,0,8,6,0,9,11,10,5,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c4a0c44f2c518828c2),(422,p 0x54a41c4a0c44f2c518828c2),(94,p 0x4c941c420c3cd24418820c2),(235,p 0x4c941c420c3cb24418820c2),(141,p 0x4c841c420c3c91c318818c2),(47,p 0x26420e3491c318818c2),(93,p 0x42102c91c318818c2)] ?_
  decide +kernel

theorem step42491 : Forces 14 118 11 [3,1,0,0,0,8,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step81168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81169⟩, step81170⟩, step81171⟩, True.intro⟩, True.intro⟩, step81172⟩, True.intro⟩, step81173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22516 : Forces 14 118 10 [3,1,0,0,0,8,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step42485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42486⟩, step42487⟩, step42488⟩, True.intro⟩, True.intro⟩, step42489⟩, True.intro⟩, step42490⟩, step42491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42492 : Forces 14 118 11 [3,1,0,0,0,8,6,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step42493 : Forces 14 118 11 [3,1,10,0,0,8,6,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step42494 : Forces 14 118 11 [3,1,0,10,0,8,6,0,0,9,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8daa520e250622394834618828c2),(445,p 0x6cd5a8daa520e25062239482c518820c2),(666,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step81174 : Forces 14 118 12 [3,1,0,0,10,8,6,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step81175 : Forces 14 118 12 [3,1,11,0,10,8,6,0,0,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step81176 : Forces 14 118 12 [3,1,0,11,10,8,6,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(649,p 0x366ad46d5290712830841442082c518828c2),(260,p 0x1b356a36a928388418420a2c518828c2),(130,p 0x1b356a2ea928388418420a2c518820c2),(130,p 0x1b356a2e9928388418420a24418820c2)] ?_
  decide +kernel

theorem step129275 : Forces 14 118 13 [3,1,0,0,10,8,6,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129276 : Forces 14 118 13 [3,1,12,0,10,8,6,11,0,9,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x1b356a365a50292714930949478c41862083102),(967,p 0x6cd5a8a94940949c68841842082102),(968,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step129277 : Forces 14 118 13 [3,1,0,12,10,8,6,11,0,9,0,5,2] [] Required := by
  refine priced 4998 [(156,p 0xd9ab51b352816938a498524a3c718830c2),(469,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129278 : Forces 14 118 13 [3,1,0,0,10,8,6,11,12,9,0,5,2] [] Required := by
  refine priced 9999 [(408,p 0x366ad4356916b40f34618828c2),(816,p 0x1b356a16b48d24418820c2),(205,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step129279 : Forces 14 118 13 [3,1,0,0,10,8,6,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step81177 : Forces 14 118 12 [3,1,0,0,10,8,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step129275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129276⟩, step129277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129278⟩, True.intro⟩, step129279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129280 : Forces 14 118 13 [3,1,0,0,10,8,6,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step129281 : Forces 14 118 13 [3,1,12,0,10,8,6,0,11,9,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab495290712830841478a41852082902),(1,p 0x62d644841c2108)] ?_
  decide +kernel

theorem step129282 : Forces 14 118 13 [3,1,0,12,10,8,6,0,11,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step129283 : Forces 14 118 13 [3,1,0,0,10,8,6,12,11,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step129284 : Forces 14 118 13 [3,1,0,0,10,8,6,0,11,9,12,5,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e250610828f2c518820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step81178 : Forces 14 118 12 [3,1,0,0,10,8,6,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step129280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129281⟩, step129282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129283⟩, True.intro⟩, True.intro⟩, step129284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81179 : Forces 14 118 12 [3,1,0,0,10,8,6,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step42495 : Forces 14 118 11 [3,1,0,0,10,8,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step81174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81175⟩, step81176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81177⟩, step81178⟩, True.intro⟩, step81179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42496 : Forces 14 118 11 [3,1,0,0,0,8,6,10,0,9,0,5,2] [] Required := by
  refine priced 9996 [(123,p 0x6cd5a8d96940a49c524c4d134618830c2),(494,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(618,p 0x366ad454a4a04a4e44d24418820c2),(246,p 0x366ad454a4a04a4e3cd24418820c2),(124,p 0xb5ac4a523491c318818c2)] ?_
  decide +kernel

theorem step81180 : Forces 14 118 12 [3,1,0,0,0,8,6,0,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step81181 : Forces 14 118 12 [3,1,11,0,0,8,6,0,10,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step81182 : Forces 14 118 12 [3,1,0,11,0,8,6,0,10,9,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x366ad435692a520e290622394834618828c2),(312,p 0x366ad435692a520e25062239482c518828c2),(312,p 0x366ad42d692a4a0e25061e314824418820c2),(313,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step81183 : Forces 14 118 12 [3,1,0,0,11,8,6,0,10,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step81184 : Forces 14 118 12 [3,1,0,0,0,8,6,11,10,9,0,5,2] [] Required := by
  refine priced 10000 [(465,p 0xd9ab50d5a45ad04cf34618828c2),(698,p 0x6cd5a85ad23cd24418820c2),(116,p 0x6ad63491c318818c2),(116,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step81185 : Forces 14 118 12 [3,1,0,0,0,8,6,0,10,9,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step42497 : Forces 14 118 11 [3,1,0,0,0,8,6,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step81180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81181⟩, step81182⟩, step81183⟩, True.intro⟩, True.intro⟩, step81184⟩, True.intro⟩, True.intro⟩, step81185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42498 : Forces 14 118 11 [3,1,0,0,0,8,6,0,0,9,10,5,2] [] Required := by
  refine priced 9999 [(333,p 0x1b5ca41c4a0c44f24418820c2),(1000,p 0x174c841c420c3cd24418820c2),(667,p 0x154c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step22517 : Forces 14 118 10 [3,1,0,0,0,8,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step42492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42493⟩, step42494⟩, step42495⟩, True.intro⟩, True.intro⟩, step42496⟩, step42497⟩, True.intro⟩, step42498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22518 : Forces 14 118 10 [3,1,0,0,0,8,6,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step12144 : Forces 14 118 9 [3,1,0,0,0,8,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22512⟩, step22513⟩, step22514⟩, True.intro⟩, True.intro⟩, step22515⟩, step22516⟩, step22517⟩, step22518⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
