import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33051 : Forces 14 118 11 [1,3,0,0,0,0,9,0,6,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step33052 : Forces 14 118 11 [1,3,10,0,0,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step63048 : Forces 14 118 12 [1,3,0,10,0,0,9,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step63049 : Forces 14 118 12 [1,3,11,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step109508 : Forces 14 118 13 [1,3,0,10,11,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step109509 : Forces 14 118 13 [1,3,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step109510 : Forces 14 118 13 [1,3,0,10,11,12,9,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step109511 : Forces 14 118 13 [1,3,0,10,11,0,9,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step109512 : Forces 14 118 13 [1,3,0,10,11,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step63050 : Forces 14 118 12 [1,3,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109509⟩, True.intro⟩, True.intro⟩, step109510⟩, True.intro⟩, step109511⟩, True.intro⟩, step109512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109513 : Forces 14 118 13 [1,3,0,10,0,11,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step109514 : Forces 14 118 13 [1,3,12,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167323 : Forces 14 118 15 [1,3,0,10,12,11,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step182957 : Forces 14 118 17 [1,3,14,10,12,11,9,0,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step182958 : Forces 14 118 17 [1,3,14,10,12,11,9,16,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step182959 : Forces 14 118 17 [1,3,14,10,12,11,9,0,6,16,8,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step177157 : Forces 14 118 16 [1,3,14,10,12,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182958⟩, True.intro⟩, step182959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167324 : Forces 14 118 15 [1,3,14,10,12,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177157
  decide +kernel

theorem step167325 : Forces 14 118 15 [1,3,0,10,12,11,9,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step167326 : Forces 14 118 15 [1,3,0,10,12,11,9,0,6,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step148497 : Forces 14 118 14 [1,3,0,10,12,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167325⟩, True.intro⟩, step167326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109515 : Forces 14 118 13 [1,3,0,10,12,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148497
  decide +kernel

theorem step167327 : Forces 14 118 15 [1,3,0,10,0,11,9,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167328 : Forces 14 118 15 [1,3,14,10,0,11,9,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182960 : Forces 14 118 17 [1,3,0,10,14,11,9,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182961 : Forces 14 118 17 [1,3,16,10,14,11,9,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step182962 : Forces 14 118 17 [1,3,0,10,14,11,9,12,6,16,8,5,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step177158 : Forces 14 118 16 [1,3,0,10,14,11,9,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167329 : Forces 14 118 15 [1,3,0,10,14,11,9,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177158
  decide +kernel

theorem step167330 : Forces 14 118 15 [1,3,0,10,0,11,9,12,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step148498 : Forces 14 118 14 [1,3,0,10,0,11,9,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167328⟩, True.intro⟩, step167329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109516 : Forces 14 118 13 [1,3,0,10,0,11,9,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148498
  decide +kernel

theorem step109517 : Forces 14 118 13 [1,3,0,10,0,11,9,0,6,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step63051 : Forces 14 118 12 [1,3,0,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109514⟩, True.intro⟩, step109515⟩, True.intro⟩, True.intro⟩, step109516⟩, True.intro⟩, step109517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109518 : Forces 14 118 13 [1,3,0,10,0,0,9,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step109519 : Forces 14 118 13 [1,3,12,10,0,0,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167331 : Forces 14 118 15 [1,3,0,10,12,0,9,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step167332 : Forces 14 118 15 [1,3,14,10,12,0,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step167333 : Forces 14 118 15 [1,3,0,10,12,14,9,11,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step167334 : Forces 14 118 15 [1,3,0,10,12,0,9,11,6,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step148499 : Forces 14 118 14 [1,3,0,10,12,0,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167332⟩, True.intro⟩, True.intro⟩, step167333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109520 : Forces 14 118 13 [1,3,0,10,12,0,9,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148499
  decide +kernel

theorem step167335 : Forces 14 118 15 [1,3,0,10,0,12,9,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167336 : Forces 14 118 15 [1,3,14,10,0,12,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step167337 : Forces 14 118 15 [1,3,0,10,14,12,9,11,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step167338 : Forces 14 118 15 [1,3,0,10,0,12,9,11,6,14,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step148500 : Forces 14 118 14 [1,3,0,10,0,12,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167336⟩, True.intro⟩, step167337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109521 : Forces 14 118 13 [1,3,0,10,0,12,9,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148500
  decide +kernel

theorem step109522 : Forces 14 118 13 [1,3,0,10,0,0,9,11,6,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step63052 : Forces 14 118 12 [1,3,0,10,0,0,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109519⟩, True.intro⟩, step109520⟩, step109521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63053 : Forces 14 118 12 [1,3,0,10,0,0,9,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step33053 : Forces 14 118 11 [1,3,0,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step63048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63049⟩, True.intro⟩, step63050⟩, step63051⟩, True.intro⟩, step63052⟩, True.intro⟩, step63053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63054 : Forces 14 118 12 [1,3,0,0,10,0,9,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step63055 : Forces 14 118 12 [1,3,11,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step109523 : Forces 14 118 13 [1,3,0,11,10,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step109524 : Forces 14 118 13 [1,3,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step109525 : Forces 14 118 13 [1,3,0,11,10,12,9,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step109526 : Forces 14 118 13 [1,3,0,11,10,0,9,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step109527 : Forces 14 118 13 [1,3,0,11,10,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step63056 : Forces 14 118 12 [1,3,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109524⟩, True.intro⟩, True.intro⟩, step109525⟩, True.intro⟩, step109526⟩, True.intro⟩, step109527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109528 : Forces 14 118 13 [1,3,0,0,10,11,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step109529 : Forces 14 118 13 [1,3,12,0,10,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167339 : Forces 14 118 15 [1,3,0,12,10,11,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step167340 : Forces 14 118 15 [1,3,14,12,10,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step167341 : Forces 14 118 15 [1,3,0,12,10,11,9,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step167342 : Forces 14 118 15 [1,3,0,12,10,11,9,0,6,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step148501 : Forces 14 118 14 [1,3,0,12,10,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167341⟩, True.intro⟩, step167342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109530 : Forces 14 118 13 [1,3,0,12,10,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148501
  decide +kernel

theorem step109531 : Forces 14 118 13 [1,3,0,0,10,11,9,12,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step109532 : Forces 14 118 13 [1,3,0,0,10,11,9,0,6,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step63057 : Forces 14 118 12 [1,3,0,0,10,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109529⟩, step109530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109531⟩, True.intro⟩, step109532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109533 : Forces 14 118 13 [1,3,0,0,10,0,9,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step109534 : Forces 14 118 13 [1,3,12,0,10,0,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167343 : Forces 14 118 15 [1,3,0,12,10,0,9,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step167344 : Forces 14 118 15 [1,3,14,12,10,0,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step182963 : Forces 14 118 17 [1,3,0,12,10,14,9,11,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182964 : Forces 14 118 17 [1,3,16,12,10,14,9,11,6,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182965 : Forces 14 118 17 [1,3,0,12,10,14,9,11,6,16,8,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step177159 : Forces 14 118 16 [1,3,0,12,10,14,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167345 : Forces 14 118 15 [1,3,0,12,10,14,9,11,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177159
  decide +kernel

theorem step167346 : Forces 14 118 15 [1,3,0,12,10,0,9,11,6,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step148502 : Forces 14 118 14 [1,3,0,12,10,0,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167344⟩, True.intro⟩, True.intro⟩, step167345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109535 : Forces 14 118 13 [1,3,0,12,10,0,9,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148502
  decide +kernel

theorem step167347 : Forces 14 118 15 [1,3,0,0,10,12,9,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step167348 : Forces 14 118 15 [1,3,14,0,10,12,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step182966 : Forces 14 118 17 [1,3,0,14,10,12,9,11,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182967 : Forces 14 118 17 [1,3,16,14,10,12,9,11,6,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182968 : Forces 14 118 17 [1,3,0,14,10,12,9,11,6,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step177160 : Forces 14 118 16 [1,3,0,14,10,12,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167349 : Forces 14 118 15 [1,3,0,14,10,12,9,11,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177160
  decide +kernel

theorem step167350 : Forces 14 118 15 [1,3,0,0,10,12,9,11,6,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step148503 : Forces 14 118 14 [1,3,0,0,10,12,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167348⟩, step167349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109536 : Forces 14 118 13 [1,3,0,0,10,12,9,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148503
  decide +kernel

theorem step109537 : Forces 14 118 13 [1,3,0,0,10,0,9,11,6,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step63058 : Forces 14 118 12 [1,3,0,0,10,0,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109534⟩, step109535⟩, True.intro⟩, step109536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63059 : Forces 14 118 12 [1,3,0,0,10,0,9,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step33054 : Forces 14 118 11 [1,3,0,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step63054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63055⟩, step63056⟩, True.intro⟩, step63057⟩, True.intro⟩, step63058⟩, True.intro⟩, step63059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63060 : Forces 14 118 12 [1,3,0,0,0,10,9,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step63061 : Forces 14 118 12 [1,3,11,0,0,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step109538 : Forces 14 118 13 [1,3,0,11,0,10,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step109539 : Forces 14 118 13 [1,3,12,11,0,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167351 : Forces 14 118 15 [1,3,0,11,12,10,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step182969 : Forces 14 118 17 [1,3,14,11,12,10,9,0,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step182970 : Forces 14 118 17 [1,3,14,11,12,10,9,16,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step182971 : Forces 14 118 17 [1,3,14,11,12,10,9,0,6,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step177161 : Forces 14 118 16 [1,3,14,11,12,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182970⟩, True.intro⟩, step182971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167352 : Forces 14 118 15 [1,3,14,11,12,10,9,0,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177161
  decide +kernel

theorem step167353 : Forces 14 118 15 [1,3,0,11,12,10,9,14,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step167354 : Forces 14 118 15 [1,3,0,11,12,10,9,0,6,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step148504 : Forces 14 118 14 [1,3,0,11,12,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167353⟩, True.intro⟩, step167354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109540 : Forces 14 118 13 [1,3,0,11,12,10,9,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148504
  decide +kernel

theorem step167355 : Forces 14 118 15 [1,3,0,11,0,10,9,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167356 : Forces 14 118 15 [1,3,14,11,0,10,9,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182972 : Forces 14 118 17 [1,3,0,11,14,10,9,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182973 : Forces 14 118 17 [1,3,16,11,14,10,9,12,6,0,8,5,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step182974 : Forces 14 118 17 [1,3,0,11,14,10,9,12,6,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step177162 : Forces 14 118 16 [1,3,0,11,14,10,9,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167357 : Forces 14 118 15 [1,3,0,11,14,10,9,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177162
  decide +kernel

theorem step167358 : Forces 14 118 15 [1,3,0,11,0,10,9,12,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step148505 : Forces 14 118 14 [1,3,0,11,0,10,9,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167356⟩, True.intro⟩, step167357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109541 : Forces 14 118 13 [1,3,0,11,0,10,9,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148505
  decide +kernel

theorem step109542 : Forces 14 118 13 [1,3,0,11,0,10,9,0,6,12,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step63062 : Forces 14 118 12 [1,3,0,11,0,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109539⟩, True.intro⟩, step109540⟩, True.intro⟩, True.intro⟩, step109541⟩, True.intro⟩, step109542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109543 : Forces 14 118 13 [1,3,0,0,11,10,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step109544 : Forces 14 118 13 [1,3,12,0,11,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167359 : Forces 14 118 15 [1,3,0,12,11,10,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step167360 : Forces 14 118 15 [1,3,14,12,11,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step167361 : Forces 14 118 15 [1,3,0,12,11,10,9,14,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step167362 : Forces 14 118 15 [1,3,0,12,11,10,9,0,6,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step148506 : Forces 14 118 14 [1,3,0,12,11,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167361⟩, True.intro⟩, step167362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109545 : Forces 14 118 13 [1,3,0,12,11,10,9,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148506
  decide +kernel

theorem step109546 : Forces 14 118 13 [1,3,0,0,11,10,9,12,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step109547 : Forces 14 118 13 [1,3,0,0,11,10,9,0,6,12,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step63063 : Forces 14 118 12 [1,3,0,0,11,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109544⟩, step109545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109546⟩, True.intro⟩, step109547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109548 : Forces 14 118 13 [1,3,0,0,0,10,9,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step109549 : Forces 14 118 13 [1,3,12,0,0,10,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167363 : Forces 14 118 15 [1,3,0,12,0,10,9,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167364 : Forces 14 118 15 [1,3,14,12,0,10,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step167365 : Forces 14 118 15 [1,3,0,12,14,10,9,11,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step167366 : Forces 14 118 15 [1,3,0,12,0,10,9,11,6,14,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step148507 : Forces 14 118 14 [1,3,0,12,0,10,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167364⟩, True.intro⟩, step167365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109550 : Forces 14 118 13 [1,3,0,12,0,10,9,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148507
  decide +kernel

theorem step167367 : Forces 14 118 15 [1,3,0,0,12,10,9,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step167368 : Forces 14 118 15 [1,3,14,0,12,10,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step167369 : Forces 14 118 15 [1,3,0,14,12,10,9,11,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step167370 : Forces 14 118 15 [1,3,0,0,12,10,9,11,6,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step148508 : Forces 14 118 14 [1,3,0,0,12,10,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167368⟩, step167369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109551 : Forces 14 118 13 [1,3,0,0,12,10,9,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148508
  decide +kernel

theorem step109552 : Forces 14 118 13 [1,3,0,0,0,10,9,11,6,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step63064 : Forces 14 118 12 [1,3,0,0,0,10,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109549⟩, step109550⟩, step109551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63065 : Forces 14 118 12 [1,3,0,0,0,10,9,0,6,11,8,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step33055 : Forces 14 118 11 [1,3,0,0,0,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step63060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63061⟩, step63062⟩, step63063⟩, True.intro⟩, True.intro⟩, step63064⟩, True.intro⟩, step63065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63066 : Forces 14 118 12 [1,3,0,0,0,0,9,10,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d4814a39344f34518828c2),(2,p 0x1b294914a4113cd24418820c2),(2,p 0x14a50f3491c318818c2)] ?_
  decide +kernel

theorem step63067 : Forces 14 118 12 [1,3,11,0,0,0,9,10,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step109553 : Forces 14 118 13 [1,3,0,11,0,0,9,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step109554 : Forces 14 118 13 [1,3,12,11,0,0,9,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167371 : Forces 14 118 15 [1,3,0,11,12,0,9,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step167372 : Forces 14 118 15 [1,3,14,11,12,0,9,10,6,0,8,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step167373 : Forces 14 118 15 [1,3,0,11,12,14,9,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step167374 : Forces 14 118 15 [1,3,0,11,12,0,9,10,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step148509 : Forces 14 118 14 [1,3,0,11,12,0,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167372⟩, True.intro⟩, True.intro⟩, step167373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109555 : Forces 14 118 13 [1,3,0,11,12,0,9,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148509
  decide +kernel

theorem step167375 : Forces 14 118 15 [1,3,0,11,0,12,9,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167376 : Forces 14 118 15 [1,3,14,11,0,12,9,10,6,0,8,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step167377 : Forces 14 118 15 [1,3,0,11,14,12,9,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step167378 : Forces 14 118 15 [1,3,0,11,0,12,9,10,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step148510 : Forces 14 118 14 [1,3,0,11,0,12,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167376⟩, True.intro⟩, step167377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109556 : Forces 14 118 13 [1,3,0,11,0,12,9,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148510
  decide +kernel

theorem step109557 : Forces 14 118 13 [1,3,0,11,0,0,9,10,6,12,8,5,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step63068 : Forces 14 118 12 [1,3,0,11,0,0,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109554⟩, True.intro⟩, step109555⟩, step109556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109558 : Forces 14 118 13 [1,3,0,0,11,0,9,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step109559 : Forces 14 118 13 [1,3,12,0,11,0,9,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167379 : Forces 14 118 15 [1,3,0,12,11,0,9,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step167380 : Forces 14 118 15 [1,3,14,12,11,0,9,10,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step167381 : Forces 14 118 15 [1,3,0,12,11,14,9,10,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step167382 : Forces 14 118 15 [1,3,0,12,11,0,9,10,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step148511 : Forces 14 118 14 [1,3,0,12,11,0,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167380⟩, True.intro⟩, True.intro⟩, step167381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109560 : Forces 14 118 13 [1,3,0,12,11,0,9,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148511
  decide +kernel

theorem step167383 : Forces 14 118 15 [1,3,0,0,11,12,9,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step167384 : Forces 14 118 15 [1,3,14,0,11,12,9,10,6,0,8,5,2] [] Required := by
  refine priced 5 [(2,p 0xb5282108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step167385 : Forces 14 118 15 [1,3,0,14,11,12,9,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step167386 : Forces 14 118 15 [1,3,0,0,11,12,9,10,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xf34518828c2),(2,p 0xd24418820c2),(2,p 0x91c318818c2)] ?_
  decide +kernel

theorem step148512 : Forces 14 118 14 [1,3,0,0,11,12,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167384⟩, step167385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109561 : Forces 14 118 13 [1,3,0,0,11,12,9,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148512
  decide +kernel

theorem step109562 : Forces 14 118 13 [1,3,0,0,11,0,9,10,6,12,8,5,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step63069 : Forces 14 118 12 [1,3,0,0,11,0,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109559⟩, step109560⟩, True.intro⟩, step109561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109563 : Forces 14 118 13 [1,3,0,0,0,11,9,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step109564 : Forces 14 118 13 [1,3,12,0,0,11,9,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167387 : Forces 14 118 15 [1,3,0,12,0,11,9,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167388 : Forces 14 118 15 [1,3,14,12,0,11,9,10,6,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step167389 : Forces 14 118 15 [1,3,0,12,14,11,9,10,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step167390 : Forces 14 118 15 [1,3,0,12,0,11,9,10,6,14,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step148513 : Forces 14 118 14 [1,3,0,12,0,11,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167388⟩, True.intro⟩, step167389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109565 : Forces 14 118 13 [1,3,0,12,0,11,9,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148513
  decide +kernel

theorem step167391 : Forces 14 118 15 [1,3,0,0,12,11,9,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step167392 : Forces 14 118 15 [1,3,14,0,12,11,9,10,6,0,8,5,2] [] Required := by
  refine priced 5 [(2,p 0xb5282108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step185652 : Forces 14 118 18 [1,3,0,14,12,11,9,10,6,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185653 : Forces 14 118 18 [1,3,17,14,12,11,9,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step185654 : Forces 14 118 18 [1,3,0,14,12,11,9,10,6,17,8,5,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step182975 : Forces 14 118 17 [1,3,0,14,12,11,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step185652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177163 : Forces 14 118 16 [1,3,0,14,12,11,9,10,6,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step182975
  decide +kernel

theorem step167393 : Forces 14 118 15 [1,3,0,14,12,11,9,10,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177163
  decide +kernel

theorem step167394 : Forces 14 118 15 [1,3,0,0,12,11,9,10,6,14,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step148514 : Forces 14 118 14 [1,3,0,0,12,11,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167392⟩, step167393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109566 : Forces 14 118 13 [1,3,0,0,12,11,9,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148514
  decide +kernel

theorem step109567 : Forces 14 118 13 [1,3,0,0,0,11,9,10,6,12,8,5,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step63070 : Forces 14 118 12 [1,3,0,0,0,11,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109564⟩, step109565⟩, step109566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63071 : Forces 14 118 12 [1,3,0,0,0,0,9,10,6,11,8,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step33056 : Forces 14 118 11 [1,3,0,0,0,0,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step63066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63067⟩, step63068⟩, step63069⟩, step63070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33057 : Forces 14 118 11 [1,3,0,0,0,0,9,0,6,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step17589 : Forces 14 118 10 [1,3,0,0,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step33051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33052⟩, step33053⟩, step33054⟩, step33055⟩, True.intro⟩, step33056⟩, True.intro⟩, step33057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17590 : Forces 14 118 10 [1,3,0,0,0,0,0,9,6,0,8,5,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step17591 : Forces 14 118 10 [1,3,0,0,0,0,0,0,6,9,8,5,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step8415 : Forces 14 118 9 [1,3,0,0,0,0,0,0,0,6,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x366ad46d755344f34518828c2),(2,p 0x366ad45554d13cd24418820c2),(2,p 0x6ad64d344f3491c318818c2)] ?_
  decide +kernel

theorem step8416 : Forces 14 118 9 [1,3,8,0,0,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1b356a36aa689e68a41852082902),(2,p 0x1b356a2aaa289e58841842082102),(2,p 0x1b356a2a9a279a58841842082102),(4,p 0x2689e6962108),(7,p 0x9a279a294a)] ?_
  decide +kernel

theorem step17592 : Forces 14 118 10 [1,3,0,8,0,0,0,0,0,6,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa9a2394834518828c2),(2,p 0x1b356a2aaa689e314824418820c2),(2,p 0xd5ac9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step17593 : Forces 14 118 10 [1,3,9,8,0,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab51755544d18a40a51852882942)] ?_
  decide +kernel

theorem step33058 : Forces 14 118 11 [1,3,0,8,9,0,0,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c8314398834518828c2),(2,p 0xd9ab515553447314318824418820c2),(2,p 0xd5ac9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step33059 : Forces 14 118 11 [1,3,10,8,9,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step63072 : Forces 14 118 12 [1,3,0,8,9,10,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step63073 : Forces 14 118 12 [1,3,11,8,9,10,0,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step63074 : Forces 14 118 12 [1,3,0,8,9,10,11,0,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a36a948388418420a2c518828c2)] ?_
  decide +kernel

theorem step109568 : Forces 14 118 13 [1,3,0,8,9,10,0,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step109569 : Forces 14 118 13 [1,3,12,8,9,10,0,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step148515 : Forces 14 118 14 [1,3,0,8,9,10,12,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148516 : Forces 14 118 14 [1,3,13,8,9,10,12,11,0,6,0,5,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step148517 : Forces 14 118 14 [1,3,0,8,9,10,12,11,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step148518 : Forces 14 118 14 [1,3,0,8,9,10,12,11,0,6,13,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step109570 : Forces 14 118 13 [1,3,0,8,9,10,12,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148517⟩, True.intro⟩, step148518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109571 : Forces 14 118 13 [1,3,0,8,9,10,0,11,12,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step109572 : Forces 14 118 13 [1,3,0,8,9,10,0,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63075 : Forces 14 118 12 [1,3,0,8,9,10,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109570⟩, True.intro⟩, step109571⟩, True.intro⟩, step109572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63076 : Forces 14 118 12 [1,3,0,8,9,10,0,0,11,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step63077 : Forces 14 118 12 [1,3,0,8,9,10,0,0,0,6,11,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step33060 : Forces 14 118 11 [1,3,0,8,9,10,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63074⟩, step63075⟩, step63076⟩, True.intro⟩, step63077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33061 : Forces 14 118 11 [1,3,0,8,9,0,10,0,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step63078 : Forces 14 118 12 [1,3,0,8,9,0,0,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step63079 : Forces 14 118 12 [1,3,11,8,9,0,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step109573 : Forces 14 118 13 [1,3,0,8,9,11,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step109574 : Forces 14 118 13 [1,3,12,8,9,11,0,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step148519 : Forces 14 118 14 [1,3,0,8,9,11,12,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148520 : Forces 14 118 14 [1,3,13,8,9,11,12,10,0,6,0,5,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step148521 : Forces 14 118 14 [1,3,0,8,9,11,12,10,13,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step148522 : Forces 14 118 14 [1,3,0,8,9,11,12,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step109575 : Forces 14 118 13 [1,3,0,8,9,11,12,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148521⟩, True.intro⟩, step148522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109576 : Forces 14 118 13 [1,3,0,8,9,11,0,10,12,6,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step109577 : Forces 14 118 13 [1,3,0,8,9,11,0,10,0,6,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step63080 : Forces 14 118 12 [1,3,0,8,9,11,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109575⟩, True.intro⟩, step109576⟩, True.intro⟩, step109577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63081 : Forces 14 118 12 [1,3,0,8,9,0,11,10,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step63082 : Forces 14 118 12 [1,3,0,8,9,0,0,10,11,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step63083 : Forces 14 118 12 [1,3,0,8,9,0,0,10,0,6,11,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step33062 : Forces 14 118 11 [1,3,0,8,9,0,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63079⟩, True.intro⟩, True.intro⟩, step63080⟩, step63081⟩, True.intro⟩, step63082⟩, True.intro⟩, step63083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33063 : Forces 14 118 11 [1,3,0,8,9,0,0,0,10,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step33064 : Forces 14 118 11 [1,3,0,8,9,0,0,0,0,6,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step17594 : Forces 14 118 10 [1,3,0,8,9,0,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33059⟩, True.intro⟩, True.intro⟩, step33060⟩, step33061⟩, step33062⟩, step33063⟩, True.intro⟩, step33064⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
