import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step230172 : Forces 13 101 12 [1,7,0,0,0,4,6,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step324165 : Forces 13 101 13 [1,7,11,0,0,4,6,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step391175 : Forces 13 101 14 [1,7,11,12,0,4,6,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391176 : Forces 13 101 14 [1,7,11,12,13,4,6,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step391177 : Forces 13 101 14 [1,7,11,12,0,4,6,13,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step391178 : Forces 13 101 14 [1,7,11,12,0,4,6,0,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324166 : Forces 13 101 13 [1,7,11,12,0,4,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step391175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391176⟩, True.intro⟩, True.intro⟩, step391177⟩, True.intro⟩, step391178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391179 : Forces 13 101 14 [1,7,11,0,12,4,6,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426534 : Forces 13 101 15 [1,7,11,13,12,4,6,0,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426535 : Forces 13 101 15 [1,7,11,13,12,4,6,14,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step426536 : Forces 13 101 15 [1,7,11,13,12,4,6,0,9,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step391180 : Forces 13 101 14 [1,7,11,13,12,4,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step426534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426535⟩, True.intro⟩, step426536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391181 : Forces 13 101 14 [1,7,11,0,12,4,6,13,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step391182 : Forces 13 101 14 [1,7,11,0,12,4,6,0,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324167 : Forces 13 101 13 [1,7,11,0,12,4,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step391179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391181⟩, True.intro⟩, step391182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324168 : Forces 13 101 13 [1,7,11,0,0,4,6,12,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step391183 : Forces 13 101 14 [1,7,11,0,0,4,6,0,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step391184 : Forces 13 101 14 [1,7,11,13,0,4,6,0,9,12,3,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step391185 : Forces 13 101 14 [1,7,11,0,13,4,6,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step391186 : Forces 13 101 14 [1,7,11,0,0,4,6,13,9,12,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step324169 : Forces 13 101 13 [1,7,11,0,0,4,6,0,9,12,3,2] [] Required := by
  refine splitGap ?_ step391183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391184⟩, step391185⟩, True.intro⟩, True.intro⟩, step391186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230173 : Forces 13 101 12 [1,7,11,0,0,4,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step324165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324166⟩, step324167⟩, True.intro⟩, True.intro⟩, step324168⟩, True.intro⟩, step324169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324170 : Forces 13 101 13 [1,7,0,11,0,4,6,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step391187 : Forces 13 101 14 [1,7,12,11,0,4,6,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391188 : Forces 13 101 14 [1,7,12,11,13,4,6,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step391189 : Forces 13 101 14 [1,7,12,11,0,4,6,13,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step426537 : Forces 13 101 15 [1,7,12,11,0,4,6,0,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1925071283111ca40a51852882942),(1,p 0x264a0e21061e3148),(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step426538 : Forces 13 101 15 [1,7,12,11,14,4,6,0,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step426539 : Forces 13 101 15 [1,7,12,11,0,4,6,14,9,13,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step391190 : Forces 13 101 14 [1,7,12,11,0,4,6,0,9,13,3,2] [] Required := by
  refine splitGap ?_ step426537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426538⟩, True.intro⟩, True.intro⟩, step426539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324171 : Forces 13 101 13 [1,7,12,11,0,4,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step391187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391188⟩, True.intro⟩, True.intro⟩, step391189⟩, True.intro⟩, step391190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391191 : Forces 13 101 14 [1,7,0,11,12,4,6,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step426540 : Forces 13 101 15 [1,7,13,11,12,4,6,0,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426541 : Forces 13 101 15 [1,7,13,11,12,4,6,14,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step426542 : Forces 13 101 15 [1,7,13,11,12,4,6,0,9,14,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step391192 : Forces 13 101 14 [1,7,13,11,12,4,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step426540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426541⟩, True.intro⟩, step426542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391193 : Forces 13 101 14 [1,7,0,11,12,4,6,13,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step391194 : Forces 13 101 14 [1,7,0,11,12,4,6,0,9,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step324172 : Forces 13 101 13 [1,7,0,11,12,4,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step391191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391193⟩, True.intro⟩, step391194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391195 : Forces 13 101 14 [1,7,0,11,0,4,6,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391196 : Forces 13 101 14 [1,7,13,11,0,4,6,12,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step426543 : Forces 13 101 15 [1,7,0,11,13,4,6,12,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426544 : Forces 13 101 15 [1,7,14,11,13,4,6,12,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step426545 : Forces 13 101 15 [1,7,0,11,13,4,6,12,9,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step391197 : Forces 13 101 14 [1,7,0,11,13,4,6,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step426543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391198 : Forces 13 101 14 [1,7,0,11,0,4,6,12,9,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step324173 : Forces 13 101 13 [1,7,0,11,0,4,6,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step391195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391196⟩, True.intro⟩, step391197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391199 : Forces 13 101 14 [1,7,0,11,0,4,6,0,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step391200 : Forces 13 101 14 [1,7,13,11,0,4,6,0,9,12,3,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step391201 : Forces 13 101 14 [1,7,0,11,13,4,6,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step426546 : Forces 13 101 15 [1,7,0,11,0,4,6,13,9,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step426547 : Forces 13 101 15 [1,7,14,11,0,4,6,13,9,12,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step426548 : Forces 13 101 15 [1,7,0,11,14,4,6,13,9,12,3,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step391202 : Forces 13 101 14 [1,7,0,11,0,4,6,13,9,12,3,2] [] Required := by
  refine splitGap ?_ step426546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426547⟩, True.intro⟩, step426548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324174 : Forces 13 101 13 [1,7,0,11,0,4,6,0,9,12,3,2] [] Required := by
  refine splitGap ?_ step391199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391200⟩, True.intro⟩, step391201⟩, True.intro⟩, True.intro⟩, step391202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230174 : Forces 13 101 12 [1,7,0,11,0,4,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step324170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324171⟩, True.intro⟩, step324172⟩, True.intro⟩, True.intro⟩, step324173⟩, True.intro⟩, step324174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324175 : Forces 13 101 13 [1,7,0,0,11,4,6,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step391203 : Forces 13 101 14 [1,7,12,0,11,4,6,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426549 : Forces 13 101 15 [1,7,12,13,11,4,6,0,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426550 : Forces 13 101 15 [1,7,12,13,11,4,6,14,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step426551 : Forces 13 101 15 [1,7,12,13,11,4,6,0,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step391204 : Forces 13 101 14 [1,7,12,13,11,4,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step426549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426550⟩, True.intro⟩, step426551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391205 : Forces 13 101 14 [1,7,12,0,11,4,6,13,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step426552 : Forces 13 101 15 [1,7,12,0,11,4,6,0,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step426553 : Forces 13 101 15 [1,7,12,14,11,4,6,0,9,13,3,2] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step426554 : Forces 13 101 15 [1,7,12,0,11,4,6,14,9,13,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step391206 : Forces 13 101 14 [1,7,12,0,11,4,6,0,9,13,3,2] [] Required := by
  refine splitGap ?_ step426552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324176 : Forces 13 101 13 [1,7,12,0,11,4,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step391203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391205⟩, True.intro⟩, step391206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391207 : Forces 13 101 14 [1,7,0,12,11,4,6,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391208 : Forces 13 101 14 [1,7,13,12,11,4,6,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step391209 : Forces 13 101 14 [1,7,0,12,11,4,6,13,9,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step391210 : Forces 13 101 14 [1,7,0,12,11,4,6,0,9,13,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step324177 : Forces 13 101 13 [1,7,0,12,11,4,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step391207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391209⟩, True.intro⟩, step391210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324178 : Forces 13 101 13 [1,7,0,0,11,4,6,12,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step324179 : Forces 13 101 13 [1,7,0,0,11,4,6,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230175 : Forces 13 101 12 [1,7,0,0,11,4,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step324175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324176⟩, step324177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324178⟩, True.intro⟩, step324179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324180 : Forces 13 101 13 [1,7,0,0,0,4,6,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step324181 : Forces 13 101 13 [1,7,12,0,0,4,6,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step391211 : Forces 13 101 14 [1,7,0,12,0,4,6,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391212 : Forces 13 101 14 [1,7,13,12,0,4,6,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step391213 : Forces 13 101 14 [1,7,0,12,13,4,6,11,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step391214 : Forces 13 101 14 [1,7,0,12,0,4,6,11,9,13,3,2] [] Required := by
  refine priced 10 [(1,p 0x1e314824418820c2),(1,p 0x1e314824318818c2)] ?_
  decide +kernel

theorem step324182 : Forces 13 101 13 [1,7,0,12,0,4,6,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step391211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391212⟩, True.intro⟩, step391213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391215 : Forces 13 101 14 [1,7,0,0,12,4,6,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step391216 : Forces 13 101 14 [1,7,13,0,12,4,6,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step426555 : Forces 13 101 15 [1,7,0,13,12,4,6,11,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426556 : Forces 13 101 15 [1,7,14,13,12,4,6,11,9,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step426557 : Forces 13 101 15 [1,7,0,13,12,4,6,11,9,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step391217 : Forces 13 101 14 [1,7,0,13,12,4,6,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step426555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391218 : Forces 13 101 14 [1,7,0,0,12,4,6,11,9,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step324183 : Forces 13 101 13 [1,7,0,0,12,4,6,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step391215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391216⟩, step391217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324184 : Forces 13 101 13 [1,7,0,0,0,4,6,11,9,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230176 : Forces 13 101 12 [1,7,0,0,0,4,6,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step324180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324181⟩, step324182⟩, step324183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230177 : Forces 13 101 12 [1,7,0,0,0,4,6,0,9,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c420c3cb24318818c2)] ?_
  decide +kernel

theorem step150736 : Forces 13 101 11 [1,7,0,0,0,4,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step230172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230173⟩, step230174⟩, step230175⟩, True.intro⟩, True.intro⟩, step230176⟩, True.intro⟩, step230177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88393 : Forces 13 101 10 [1,7,0,0,0,4,6,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150736
  decide +kernel

theorem step88394 : Forces 13 101 10 [1,7,0,0,0,4,6,0,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x194c941c420c3cd24418820c2),(1,p 0x1344841c69218c6),(1,p 0x4c842069218c6),(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step42650 : Forces 13 101 9 [1,0,7,0,0,4,6,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step230178 : Forces 13 101 12 [1,8,7,0,0,4,6,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step324185 : Forces 13 101 13 [1,8,7,11,0,4,6,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step324186 : Forces 13 101 13 [1,8,7,11,12,4,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step324187 : Forces 13 101 13 [1,8,7,11,0,4,6,12,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step391219 : Forces 13 101 14 [1,8,7,11,0,4,6,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step426558 : Forces 13 101 15 [1,8,7,11,13,4,6,0,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426559 : Forces 13 101 15 [1,8,7,11,13,4,6,14,12,0,3,2] [] Required := by
  refine collision 1 4 7 9 26 ?_
  decide +kernel

theorem step426560 : Forces 13 101 15 [1,8,7,11,13,4,6,0,12,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step391220 : Forces 13 101 14 [1,8,7,11,13,4,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step426558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426559⟩, True.intro⟩, step426560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426561 : Forces 13 101 15 [1,8,7,11,0,4,6,13,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step426562 : Forces 13 101 15 [1,8,7,11,14,4,6,13,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step426563 : Forces 13 101 15 [1,8,7,11,0,4,6,13,12,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step391221 : Forces 13 101 14 [1,8,7,11,0,4,6,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step426561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391222 : Forces 13 101 14 [1,8,7,11,0,4,6,0,12,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step324188 : Forces 13 101 13 [1,8,7,11,0,4,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step391219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391220⟩, True.intro⟩, True.intro⟩, step391221⟩, True.intro⟩, step391222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324189 : Forces 13 101 13 [1,8,7,11,0,4,6,0,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step230179 : Forces 13 101 12 [1,8,7,11,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step324185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324186⟩, True.intro⟩, True.intro⟩, step324187⟩, step324188⟩, step324189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230180 : Forces 13 101 12 [1,8,7,0,11,4,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step230181 : Forces 13 101 12 [1,8,7,0,0,4,6,11,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a07922106),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step324190 : Forces 13 101 13 [1,8,7,0,0,4,6,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step391223 : Forces 13 101 14 [1,8,7,12,0,4,6,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step426564 : Forces 13 101 15 [1,8,7,12,13,4,6,0,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426565 : Forces 13 101 15 [1,8,7,12,13,4,6,14,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step426566 : Forces 13 101 15 [1,8,7,12,13,4,6,0,11,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step391224 : Forces 13 101 14 [1,8,7,12,13,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step426564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426565⟩, True.intro⟩, step426566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391225 : Forces 13 101 14 [1,8,7,12,0,4,6,13,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step391226 : Forces 13 101 14 [1,8,7,12,0,4,6,0,11,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step324191 : Forces 13 101 13 [1,8,7,12,0,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step391223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391224⟩, True.intro⟩, True.intro⟩, step391225⟩, True.intro⟩, step391226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324192 : Forces 13 101 13 [1,8,7,0,12,4,6,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step391227 : Forces 13 101 14 [1,8,7,0,0,4,6,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step391228 : Forces 13 101 14 [1,8,7,13,0,4,6,12,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step391229 : Forces 13 101 14 [1,8,7,0,13,4,6,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step391230 : Forces 13 101 14 [1,8,7,0,0,4,6,12,11,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step324193 : Forces 13 101 13 [1,8,7,0,0,4,6,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step391227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391228⟩, step391229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324194 : Forces 13 101 13 [1,8,7,0,0,4,6,0,11,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step230182 : Forces 13 101 12 [1,8,7,0,0,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step324190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324191⟩, step324192⟩, True.intro⟩, True.intro⟩, step324193⟩, True.intro⟩, step324194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230183 : Forces 13 101 12 [1,8,7,0,0,4,6,0,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150737 : Forces 13 101 11 [1,8,7,0,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230179⟩, step230180⟩, True.intro⟩, True.intro⟩, step230181⟩, step230182⟩, step230183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88395 : Forces 13 101 10 [1,8,7,0,0,4,6,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150737
  decide +kernel

theorem step42651 : Forces 13 101 9 [1,8,7,0,0,4,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88395
  decide +kernel

theorem step88396 : Forces 13 101 10 [1,0,7,8,0,4,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step88397 : Forces 13 101 10 [1,9,7,8,0,4,6,0,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step88398 : Forces 13 101 10 [1,0,7,8,9,4,6,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step88399 : Forces 13 101 10 [1,0,7,8,0,4,6,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step88400 : Forces 13 101 10 [1,0,7,8,0,4,6,0,9,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x193149264a0e25061e394818a3122082),(1111,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step230184 : Forces 13 101 12 [1,0,7,8,0,4,6,0,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250622394814a3162882),(1,p 0x653250710830f18a4122082),(1,p 0x26990838d14a40e1882)] ?_
  decide +kernel

theorem step230185 : Forces 13 101 12 [1,11,7,8,0,4,6,0,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step230186 : Forces 13 101 12 [1,0,7,8,11,4,6,0,0,9,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step230187 : Forces 13 101 12 [1,0,7,8,0,4,6,11,0,9,3,2] [] Required := by
  refine priced 10007 [(455,p 0x64c4a0624e312622414820a31a3082),(2727,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step230188 : Forces 13 101 12 [1,0,7,8,0,4,6,0,11,9,3,2] [] Required := by
  refine priced 10003 [(278,p 0x32520e25062239481ca3122082),(92,p 0x264a0e21061e394818a3122082),(1297,p 0x13250710830f18a4122082)] ?_
  decide +kernel

theorem step150738 : Forces 13 101 11 [1,0,7,8,0,4,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step230184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230185⟩, True.intro⟩, True.intro⟩, step230186⟩, True.intro⟩, True.intro⟩, step230187⟩, step230188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88401 : Forces 13 101 10 [1,0,7,8,0,4,6,0,0,9,3,2] [] Required := by
  refine advance 5 7 ?_ step150738
  decide +kernel

theorem step42652 : Forces 13 101 9 [1,0,7,8,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88397⟩, True.intro⟩, True.intro⟩, step88398⟩, True.intro⟩, True.intro⟩, step88399⟩, step88400⟩, step88401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88402 : Forces 13 101 10 [1,0,7,0,8,4,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step88403 : Forces 13 101 10 [1,9,7,0,8,4,6,0,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step88404 : Forces 13 101 10 [1,0,7,9,8,4,6,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step88405 : Forces 13 101 10 [1,0,7,0,8,4,6,9,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step230189 : Forces 13 101 12 [1,0,7,0,8,4,6,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step230190 : Forces 13 101 12 [1,11,7,0,8,4,6,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step230191 : Forces 13 101 12 [1,0,7,11,8,4,6,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step230192 : Forces 13 101 12 [1,0,7,0,8,4,6,11,9,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x19314918a40f1883162882),(953,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step230193 : Forces 13 101 12 [1,0,7,0,8,4,6,0,9,11,3,2] [] Required := by
  refine priced 80 [(3,p 0x2a4a0e250610828f18830e1882),(5,p 0x13210710830f18830e1882),(12,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step150739 : Forces 13 101 11 [1,0,7,0,8,4,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step230189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230190⟩, True.intro⟩, step230191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230192⟩, True.intro⟩, step230193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88406 : Forces 13 101 10 [1,0,7,0,8,4,6,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150739
  decide +kernel

theorem step88407 : Forces 13 101 10 [1,0,7,0,8,4,6,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42653 : Forces 13 101 9 [1,0,7,0,8,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88403⟩, True.intro⟩, step88404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88405⟩, step88406⟩, step88407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88408 : Forces 13 101 10 [1,0,7,0,0,4,6,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step88409 : Forces 13 101 10 [1,9,7,0,0,4,6,8,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step230194 : Forces 13 101 12 [1,0,7,9,0,4,6,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step230195 : Forces 13 101 12 [1,11,7,9,0,4,6,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step230196 : Forces 13 101 12 [1,0,7,9,11,4,6,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step324195 : Forces 13 101 13 [1,0,7,9,0,4,6,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step324196 : Forces 13 101 13 [1,12,7,9,0,4,6,8,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step324197 : Forces 13 101 13 [1,0,7,9,12,4,6,8,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step324198 : Forces 13 101 13 [1,0,7,9,0,4,6,8,11,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step230197 : Forces 13 101 12 [1,0,7,9,0,4,6,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step324195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step324196⟩, True.intro⟩, True.intro⟩, step324197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230198 : Forces 13 101 12 [1,0,7,9,0,4,6,8,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step150740 : Forces 13 101 11 [1,0,7,9,0,4,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step230194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230195⟩, True.intro⟩, True.intro⟩, step230196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230197⟩, step230198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88410 : Forces 13 101 10 [1,0,7,9,0,4,6,8,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150740
  decide +kernel

theorem step88411 : Forces 13 101 10 [1,0,7,0,9,4,6,8,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step88412 : Forces 13 101 10 [1,0,7,0,0,4,6,8,9,0,3,2] [] Required := by
  refine priced 10004 [(269,p 0x19314918a40c51c628c4d320831e3882),(54,p 0x19314918a40c51c628c4d11c831a3082),(322,p 0x3262923cd1083122082),(1075,p 0x629434910830e1882)] ?_
  decide +kernel

theorem step88413 : Forces 13 101 10 [1,0,7,0,0,4,6,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step42654 : Forces 13 101 9 [1,0,7,0,0,4,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step88408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88409⟩, True.intro⟩, step88410⟩, step88411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88412⟩, step88413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88414 : Forces 13 101 10 [1,0,7,0,0,4,6,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step88415 : Forces 13 101 10 [1,9,7,0,0,4,6,0,8,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step88416 : Forces 13 101 10 [1,0,7,9,0,4,6,0,8,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x193149264a0e25061e394818a3122082),(1111,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step230199 : Forces 13 101 12 [1,0,7,0,9,4,6,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step230200 : Forces 13 101 12 [1,11,7,0,9,4,6,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step230201 : Forces 13 101 12 [1,0,7,11,9,4,6,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step230202 : Forces 13 101 12 [1,0,7,0,9,4,6,11,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step230203 : Forces 13 101 12 [1,0,7,0,9,4,6,0,8,11,3,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step150741 : Forces 13 101 11 [1,0,7,0,9,4,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step230199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230200⟩, True.intro⟩, step230201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230202⟩, True.intro⟩, step230203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88417 : Forces 13 101 10 [1,0,7,0,9,4,6,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150741
  decide +kernel

theorem step230204 : Forces 13 101 12 [1,0,7,0,0,4,6,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step230205 : Forces 13 101 12 [1,11,7,0,0,4,6,9,8,0,3,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step230206 : Forces 13 101 12 [1,0,7,11,0,4,6,9,8,0,3,2] [] Required := by
  refine priced 10002 [(196,p 0xc98a48c520628e314626494824a31e3882),(1177,p 0xc98a48f18a4122082)] ?_
  decide +kernel

theorem step230207 : Forces 13 101 12 [1,0,7,0,11,4,6,9,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step230208 : Forces 13 101 12 [1,0,7,0,0,4,6,9,8,11,3,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step150742 : Forces 13 101 11 [1,0,7,0,0,4,6,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step230204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230205⟩, True.intro⟩, step230206⟩, step230207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88418 : Forces 13 101 10 [1,0,7,0,0,4,6,9,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150742
  decide +kernel

theorem step88419 : Forces 13 101 10 [1,0,7,0,0,4,6,0,8,9,3,2] [] Required := by
  refine priced 10001 [(114,p 0x64c41c620c4cf1c83122082),(113,p 0x64941c4a0c44f1883122082),(909,p 0x4c941c420c3cd1083122082),(796,p 0x26420e3cb10830e1882)] ?_
  decide +kernel

theorem step42655 : Forces 13 101 9 [1,0,7,0,0,4,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step88414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88415⟩, True.intro⟩, step88416⟩, step88417⟩, True.intro⟩, True.intro⟩, step88418⟩, True.intro⟩, step88419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88420 : Forces 13 101 10 [1,0,7,0,0,4,6,0,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step88421 : Forces 13 101 10 [1,9,7,0,0,4,6,0,0,8,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step324199 : Forces 13 101 13 [1,0,7,9,0,4,6,0,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e250622394814a3162882),(1,p 0x653250710830f18a4122082),(1,p 0x26990838d14a40e1882)] ?_
  decide +kernel

theorem step324200 : Forces 13 101 13 [1,12,7,9,0,4,6,0,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step324201 : Forces 13 101 13 [1,0,7,9,12,4,6,0,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step324202 : Forces 13 101 13 [1,0,7,9,0,4,6,12,0,8,3,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0524e25262239481ca3122082),(1,p 0x4a5218a50a1082),(4,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step324203 : Forces 13 101 13 [1,0,7,9,0,4,6,0,12,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x13210710830f14a40e1882)] ?_
  decide +kernel

theorem step230209 : Forces 13 101 12 [1,0,7,9,0,4,6,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step324199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step324200⟩, True.intro⟩, True.intro⟩, step324201⟩, True.intro⟩, True.intro⟩, step324202⟩, step324203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150743 : Forces 13 101 11 [1,0,7,9,0,4,6,0,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step230209
  decide +kernel

theorem step88422 : Forces 13 101 10 [1,0,7,9,0,4,6,0,0,8,3,2] [] Required := by
  refine advance 5 7 ?_ step150743
  decide +kernel

theorem step88423 : Forces 13 101 10 [1,0,7,0,9,4,6,0,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step88424 : Forces 13 101 10 [1,0,7,0,0,4,6,9,0,8,3,2] [] Required := by
  refine priced 3335 [(31,p 0xc98940c49c624c4d120831a3082),(216,p 0xc98940a49c4a4c44f1883122082),(432,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step88425 : Forces 13 101 10 [1,0,7,0,0,4,6,0,9,8,3,2] [] Required := by
  refine priced 10001 [(114,p 0x64c41c620c4cf1c83122082),(113,p 0x64941c4a0c44f1883122082),(909,p 0x4c941c420c3cd1083122082),(796,p 0x26420e3cb10830e1882)] ?_
  decide +kernel

theorem step42656 : Forces 13 101 9 [1,0,7,0,0,4,6,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step88420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88421⟩, True.intro⟩, step88422⟩, step88423⟩, True.intro⟩, True.intro⟩, step88424⟩, step88425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19214 : Forces 13 101 8 [1,0,7,0,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42651⟩, True.intro⟩, step42652⟩, step42653⟩, True.intro⟩, True.intro⟩, step42654⟩, step42655⟩, step42656⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
