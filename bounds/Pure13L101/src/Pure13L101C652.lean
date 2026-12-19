import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step64720 : Forces 13 101 10 [1,7,0,4,0,0,6,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step64721 : Forces 13 101 10 [1,7,9,4,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step119211 : Forces 13 101 11 [1,7,0,4,9,0,6,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step119212 : Forces 13 101 11 [1,7,10,4,9,0,6,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step189537 : Forces 13 101 12 [1,7,0,4,9,10,6,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step189538 : Forces 13 101 12 [1,7,11,4,9,10,6,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step277169 : Forces 13 101 13 [1,7,0,4,9,10,6,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277170 : Forces 13 101 13 [1,7,12,4,9,10,6,11,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step277171 : Forces 13 101 13 [1,7,0,4,9,10,6,11,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step277172 : Forces 13 101 13 [1,7,0,4,9,10,6,11,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189539 : Forces 13 101 12 [1,7,0,4,9,10,6,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step277169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277171⟩, step277172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277173 : Forces 13 101 13 [1,7,0,4,9,10,6,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277174 : Forces 13 101 13 [1,7,12,4,9,10,6,0,11,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step277175 : Forces 13 101 13 [1,7,0,4,9,10,6,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step277176 : Forces 13 101 13 [1,7,0,4,9,10,6,0,11,12,2,3] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step189540 : Forces 13 101 12 [1,7,0,4,9,10,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step277173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277175⟩, True.intro⟩, step277176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189541 : Forces 13 101 12 [1,7,0,4,9,10,6,0,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step119213 : Forces 13 101 11 [1,7,0,4,9,10,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step189537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189539⟩, step189540⟩, step189541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189542 : Forces 13 101 12 [1,7,0,4,9,0,6,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step189543 : Forces 13 101 12 [1,7,11,4,9,0,6,10,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step277177 : Forces 13 101 13 [1,7,0,4,9,11,6,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277178 : Forces 13 101 13 [1,7,12,4,9,11,6,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step410617 : Forces 13 101 15 [1,7,0,4,9,11,6,10,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410618 : Forces 13 101 15 [1,7,14,4,9,11,6,10,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step410619 : Forces 13 101 15 [1,7,0,4,9,11,6,10,12,14,2,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step362084 : Forces 13 101 14 [1,7,0,4,9,11,6,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step410617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277179 : Forces 13 101 13 [1,7,0,4,9,11,6,10,12,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362084
  decide +kernel

theorem step277180 : Forces 13 101 13 [1,7,0,4,9,11,6,10,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189544 : Forces 13 101 12 [1,7,0,4,9,11,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step277177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277179⟩, step277180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277181 : Forces 13 101 13 [1,7,0,4,9,0,6,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277182 : Forces 13 101 13 [1,7,12,4,9,0,6,10,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step277183 : Forces 13 101 13 [1,7,0,4,9,12,6,10,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step277184 : Forces 13 101 13 [1,7,0,4,9,0,6,10,11,12,2,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step189545 : Forces 13 101 12 [1,7,0,4,9,0,6,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step277181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277182⟩, True.intro⟩, True.intro⟩, step277183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189546 : Forces 13 101 12 [1,7,0,4,9,0,6,10,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119214 : Forces 13 101 11 [1,7,0,4,9,0,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step189542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189543⟩, True.intro⟩, True.intro⟩, step189544⟩, True.intro⟩, True.intro⟩, step189545⟩, step189546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189547 : Forces 13 101 12 [1,7,0,4,9,0,6,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189548 : Forces 13 101 12 [1,7,11,4,9,0,6,0,10,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step277185 : Forces 13 101 13 [1,7,0,4,9,11,6,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277186 : Forces 13 101 13 [1,7,12,4,9,11,6,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step410620 : Forces 13 101 15 [1,7,0,4,9,11,6,12,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410621 : Forces 13 101 15 [1,7,14,4,9,11,6,12,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step410622 : Forces 13 101 15 [1,7,0,4,9,11,6,12,10,14,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step362085 : Forces 13 101 14 [1,7,0,4,9,11,6,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step410620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277187 : Forces 13 101 13 [1,7,0,4,9,11,6,12,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362085
  decide +kernel

theorem step277188 : Forces 13 101 13 [1,7,0,4,9,11,6,0,10,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189549 : Forces 13 101 12 [1,7,0,4,9,11,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step277185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277187⟩, True.intro⟩, step277188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277189 : Forces 13 101 13 [1,7,0,4,9,0,6,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277190 : Forces 13 101 13 [1,7,12,4,9,0,6,11,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step277191 : Forces 13 101 13 [1,7,0,4,9,12,6,11,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step277192 : Forces 13 101 13 [1,7,0,4,9,0,6,11,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189550 : Forces 13 101 12 [1,7,0,4,9,0,6,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step277189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277190⟩, True.intro⟩, True.intro⟩, step277191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189551 : Forces 13 101 12 [1,7,0,4,9,0,6,0,10,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119215 : Forces 13 101 11 [1,7,0,4,9,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step189547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189548⟩, True.intro⟩, True.intro⟩, step189549⟩, True.intro⟩, step189550⟩, True.intro⟩, step189551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189552 : Forces 13 101 12 [1,7,0,4,9,0,6,0,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189553 : Forces 13 101 12 [1,7,11,4,9,0,6,0,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189554 : Forces 13 101 12 [1,7,0,4,9,11,6,0,0,10,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x194c841c420c2c418820c2),(2857,p 0x264210),(1428,p 0x4210)] ?_
  decide +kernel

theorem step189555 : Forces 13 101 12 [1,7,0,4,9,0,6,11,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step410623 : Forces 13 101 15 [1,7,0,4,9,0,6,0,11,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step410624 : Forces 13 101 15 [1,7,14,4,9,0,6,0,11,10,2,3] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step410625 : Forces 13 101 15 [1,7,0,4,9,14,6,0,11,10,2,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step445553 : Forces 13 101 17 [1,7,0,4,9,0,6,14,11,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step445554 : Forces 13 101 17 [1,7,16,4,9,0,6,14,11,10,2,3] [] Required := by
  refine collision 1 3 8 11 23 ?_
  decide +kernel

theorem step445555 : Forces 13 101 17 [1,7,0,4,9,16,6,14,11,10,2,3] [] Required := by
  refine collision 3 7 7 10 35 ?_
  decide +kernel

theorem step435140 : Forces 13 101 16 [1,7,0,4,9,0,6,14,11,10,2,3] [] Required := by
  refine splitGap ?_ step445553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445554⟩, True.intro⟩, True.intro⟩, step445555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410626 : Forces 13 101 15 [1,7,0,4,9,0,6,14,11,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435140
  decide +kernel

theorem step362086 : Forces 13 101 14 [1,7,0,4,9,0,6,0,11,10,2,3] [] Required := by
  refine splitGap ?_ step410623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410624⟩, True.intro⟩, True.intro⟩, step410625⟩, True.intro⟩, step410626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277193 : Forces 13 101 13 [1,7,0,4,9,0,6,0,11,10,2,3] [] Required := by
  refine advance 3 5 ?_ step362086
  decide +kernel

theorem step189556 : Forces 13 101 12 [1,7,0,4,9,0,6,0,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step277193
  decide +kernel

theorem step119216 : Forces 13 101 11 [1,7,0,4,9,0,6,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step189552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189553⟩, True.intro⟩, True.intro⟩, step189554⟩, True.intro⟩, step189555⟩, step189556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64722 : Forces 13 101 10 [1,7,0,4,9,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119212⟩, True.intro⟩, True.intro⟩, step119213⟩, True.intro⟩, step119214⟩, step119215⟩, step119216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119217 : Forces 13 101 11 [1,7,0,4,0,9,6,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step119218 : Forces 13 101 11 [1,7,10,4,0,9,6,0,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0x6594c941c420c3c62902946),(667,p 0x329a6420e21061a2948),(667,p 0x264210)] ?_
  decide +kernel

theorem step189557 : Forces 13 101 12 [1,7,0,4,10,9,6,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step189558 : Forces 13 101 12 [1,7,11,4,10,9,6,0,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step277194 : Forces 13 101 13 [1,7,0,4,10,9,6,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277195 : Forces 13 101 13 [1,7,12,4,10,9,6,11,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step277196 : Forces 13 101 13 [1,7,0,4,10,9,6,11,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step277197 : Forces 13 101 13 [1,7,0,4,10,9,6,11,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189559 : Forces 13 101 12 [1,7,0,4,10,9,6,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step277194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277196⟩, step277197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277198 : Forces 13 101 13 [1,7,0,4,10,9,6,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277199 : Forces 13 101 13 [1,7,12,4,10,9,6,0,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step277200 : Forces 13 101 13 [1,7,0,4,10,9,6,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step277201 : Forces 13 101 13 [1,7,0,4,10,9,6,0,11,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189560 : Forces 13 101 12 [1,7,0,4,10,9,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step277198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277200⟩, True.intro⟩, step277201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189561 : Forces 13 101 12 [1,7,0,4,10,9,6,0,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x194c941c420c2c418820c2),(1,p 0x1344841c18c6),(1,p 0x264210)] ?_
  decide +kernel

theorem step119219 : Forces 13 101 11 [1,7,0,4,10,9,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step189557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189559⟩, step189560⟩, step189561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189562 : Forces 13 101 12 [1,7,0,4,0,9,6,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189563 : Forces 13 101 12 [1,7,11,4,0,9,6,10,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step189564 : Forces 13 101 12 [1,7,0,4,11,9,6,10,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step277202 : Forces 13 101 13 [1,7,0,4,0,9,6,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277203 : Forces 13 101 13 [1,7,12,4,0,9,6,10,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step277204 : Forces 13 101 13 [1,7,0,4,12,9,6,10,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step277205 : Forces 13 101 13 [1,7,0,4,0,9,6,10,11,12,2,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step189565 : Forces 13 101 12 [1,7,0,4,0,9,6,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step277202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277203⟩, True.intro⟩, step277204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189566 : Forces 13 101 12 [1,7,0,4,0,9,6,10,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119220 : Forces 13 101 11 [1,7,0,4,0,9,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step189562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189563⟩, True.intro⟩, step189564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189565⟩, step189566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189567 : Forces 13 101 12 [1,7,0,4,0,9,6,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step189568 : Forces 13 101 12 [1,7,11,4,0,9,6,0,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step189569 : Forces 13 101 12 [1,7,0,4,11,9,6,0,10,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step277206 : Forces 13 101 13 [1,7,0,4,0,9,6,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step362087 : Forces 13 101 14 [1,7,12,4,0,9,6,11,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step362088 : Forces 13 101 14 [1,7,12,4,13,9,6,11,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step362089 : Forces 13 101 14 [1,7,12,4,0,9,6,11,10,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step277207 : Forces 13 101 13 [1,7,12,4,0,9,6,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step362087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277208 : Forces 13 101 13 [1,7,0,4,12,9,6,11,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step277209 : Forces 13 101 13 [1,7,0,4,0,9,6,11,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189570 : Forces 13 101 12 [1,7,0,4,0,9,6,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step277206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277207⟩, True.intro⟩, step277208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277210 : Forces 13 101 13 [1,7,0,4,0,9,6,0,10,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step277211 : Forces 13 101 13 [1,7,12,4,0,9,6,0,10,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step277212 : Forces 13 101 13 [1,7,0,4,12,9,6,0,10,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step410627 : Forces 13 101 15 [1,7,0,4,0,9,6,12,10,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step410628 : Forces 13 101 15 [1,7,14,4,0,9,6,12,10,11,2,3] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step410629 : Forces 13 101 15 [1,7,0,4,14,9,6,12,10,11,2,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step362090 : Forces 13 101 14 [1,7,0,4,0,9,6,12,10,11,2,3] [] Required := by
  refine splitGap ?_ step410627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410628⟩, True.intro⟩, step410629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277213 : Forces 13 101 13 [1,7,0,4,0,9,6,12,10,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362090
  decide +kernel

theorem step189571 : Forces 13 101 12 [1,7,0,4,0,9,6,0,10,11,2,3] [] Required := by
  refine splitGap ?_ step277210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277211⟩, True.intro⟩, step277212⟩, True.intro⟩, True.intro⟩, step277213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119221 : Forces 13 101 11 [1,7,0,4,0,9,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step189567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189568⟩, True.intro⟩, step189569⟩, True.intro⟩, True.intro⟩, step189570⟩, True.intro⟩, step189571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119222 : Forces 13 101 11 [1,7,0,4,0,9,6,0,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64723 : Forces 13 101 10 [1,7,0,4,0,9,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119218⟩, True.intro⟩, step119219⟩, True.intro⟩, True.intro⟩, step119220⟩, step119221⟩, step119222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119223 : Forces 13 101 11 [1,7,0,4,0,0,6,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step119224 : Forces 13 101 11 [1,7,10,4,0,0,6,9,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x65325281293913452902946),(1666,p 0x194c94a07962948)] ?_
  decide +kernel

theorem step189572 : Forces 13 101 12 [1,7,0,4,10,0,6,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step189573 : Forces 13 101 12 [1,7,11,4,10,0,6,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step277214 : Forces 13 101 13 [1,7,0,4,10,11,6,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277215 : Forces 13 101 13 [1,7,12,4,10,11,6,9,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step277216 : Forces 13 101 13 [1,7,0,4,10,11,6,9,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step277217 : Forces 13 101 13 [1,7,0,4,10,11,6,9,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189574 : Forces 13 101 12 [1,7,0,4,10,11,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step277214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277216⟩, step277217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277218 : Forces 13 101 13 [1,7,0,4,10,0,6,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277219 : Forces 13 101 13 [1,7,12,4,10,0,6,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step277220 : Forces 13 101 13 [1,7,0,4,10,12,6,9,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step277221 : Forces 13 101 13 [1,7,0,4,10,0,6,9,11,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189575 : Forces 13 101 12 [1,7,0,4,10,0,6,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step277218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277219⟩, True.intro⟩, True.intro⟩, step277220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277222 : Forces 13 101 13 [1,7,0,4,10,0,6,9,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step277223 : Forces 13 101 13 [1,7,12,4,10,0,6,9,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step277224 : Forces 13 101 13 [1,7,0,4,10,12,6,9,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step277225 : Forces 13 101 13 [1,7,0,4,10,0,6,9,12,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step189576 : Forces 13 101 12 [1,7,0,4,10,0,6,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step277222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277223⟩, True.intro⟩, True.intro⟩, step277224⟩, True.intro⟩, True.intro⟩, step277225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119225 : Forces 13 101 11 [1,7,0,4,10,0,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step189572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189573⟩, True.intro⟩, True.intro⟩, step189574⟩, True.intro⟩, True.intro⟩, step189575⟩, step189576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189577 : Forces 13 101 12 [1,7,0,4,0,10,6,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189578 : Forces 13 101 12 [1,7,11,4,0,10,6,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step189579 : Forces 13 101 12 [1,7,0,4,11,10,6,9,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step277226 : Forces 13 101 13 [1,7,0,4,0,10,6,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277227 : Forces 13 101 13 [1,7,12,4,0,10,6,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step277228 : Forces 13 101 13 [1,7,0,4,12,10,6,9,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step277229 : Forces 13 101 13 [1,7,0,4,0,10,6,9,11,12,2,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step189580 : Forces 13 101 12 [1,7,0,4,0,10,6,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step277226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277227⟩, True.intro⟩, step277228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189581 : Forces 13 101 12 [1,7,0,4,0,10,6,9,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step119226 : Forces 13 101 11 [1,7,0,4,0,10,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step189577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189578⟩, True.intro⟩, step189579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189580⟩, step189581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189582 : Forces 13 101 12 [1,7,0,4,0,0,6,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189583 : Forces 13 101 12 [1,7,11,4,0,0,6,9,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step189584 : Forces 13 101 12 [1,7,0,4,11,0,6,9,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step277230 : Forces 13 101 13 [1,7,0,4,0,11,6,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277231 : Forces 13 101 13 [1,7,12,4,0,11,6,9,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step362091 : Forces 13 101 14 [1,7,0,4,12,11,6,9,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362092 : Forces 13 101 14 [1,7,13,4,12,11,6,9,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step362093 : Forces 13 101 14 [1,7,0,4,12,11,6,9,10,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step277232 : Forces 13 101 13 [1,7,0,4,12,11,6,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step362091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277233 : Forces 13 101 13 [1,7,0,4,0,11,6,9,10,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189585 : Forces 13 101 12 [1,7,0,4,0,11,6,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step277230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277231⟩, True.intro⟩, step277232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189586 : Forces 13 101 12 [1,7,0,4,0,0,6,9,10,11,2,3] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step119227 : Forces 13 101 11 [1,7,0,4,0,0,6,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step189582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189583⟩, True.intro⟩, step189584⟩, step189585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119228 : Forces 13 101 11 [1,7,0,4,0,0,6,9,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64724 : Forces 13 101 10 [1,7,0,4,0,0,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step119223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119224⟩, True.intro⟩, step119225⟩, step119226⟩, True.intro⟩, True.intro⟩, step119227⟩, step119228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119229 : Forces 13 101 11 [1,7,0,4,0,0,6,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step189587 : Forces 13 101 12 [1,7,10,4,0,0,6,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step189588 : Forces 13 101 12 [1,7,10,4,11,0,6,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step189589 : Forces 13 101 12 [1,7,10,4,0,11,6,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step189590 : Forces 13 101 12 [1,7,10,4,0,0,6,11,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step189591 : Forces 13 101 12 [1,7,10,4,0,0,6,0,9,11,2,3] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step119230 : Forces 13 101 11 [1,7,10,4,0,0,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step189587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189588⟩, step189589⟩, True.intro⟩, step189590⟩, True.intro⟩, step189591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189592 : Forces 13 101 12 [1,7,0,4,10,0,6,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189593 : Forces 13 101 12 [1,7,11,4,10,0,6,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step277234 : Forces 13 101 13 [1,7,0,4,10,11,6,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277235 : Forces 13 101 13 [1,7,12,4,10,11,6,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step277236 : Forces 13 101 13 [1,7,0,4,10,11,6,12,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step277237 : Forces 13 101 13 [1,7,0,4,10,11,6,0,9,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189594 : Forces 13 101 12 [1,7,0,4,10,11,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step277234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277236⟩, True.intro⟩, step277237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277238 : Forces 13 101 13 [1,7,0,4,10,0,6,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277239 : Forces 13 101 13 [1,7,12,4,10,0,6,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step277240 : Forces 13 101 13 [1,7,0,4,10,12,6,11,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step277241 : Forces 13 101 13 [1,7,0,4,10,0,6,11,9,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189595 : Forces 13 101 12 [1,7,0,4,10,0,6,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step277238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277239⟩, True.intro⟩, True.intro⟩, step277240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277242 : Forces 13 101 13 [1,7,0,4,10,0,6,0,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step277243 : Forces 13 101 13 [1,7,12,4,10,0,6,0,9,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step277244 : Forces 13 101 13 [1,7,0,4,10,12,6,0,9,11,2,3] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step277245 : Forces 13 101 13 [1,7,0,4,10,0,6,12,9,11,2,3] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step189596 : Forces 13 101 12 [1,7,0,4,10,0,6,0,9,11,2,3] [] Required := by
  refine splitGap ?_ step277242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277243⟩, True.intro⟩, True.intro⟩, step277244⟩, True.intro⟩, step277245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119231 : Forces 13 101 11 [1,7,0,4,10,0,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step189592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189593⟩, True.intro⟩, True.intro⟩, step189594⟩, True.intro⟩, step189595⟩, True.intro⟩, step189596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189597 : Forces 13 101 12 [1,7,0,4,0,10,6,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step277246 : Forces 13 101 13 [1,7,11,4,0,10,6,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step277247 : Forces 13 101 13 [1,7,11,4,12,10,6,0,9,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step277248 : Forces 13 101 13 [1,7,11,4,0,10,6,12,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step277249 : Forces 13 101 13 [1,7,11,4,0,10,6,0,9,12,2,3] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step189598 : Forces 13 101 12 [1,7,11,4,0,10,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step277246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277247⟩, True.intro⟩, True.intro⟩, step277248⟩, True.intro⟩, step277249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277250 : Forces 13 101 13 [1,7,0,4,11,10,6,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277251 : Forces 13 101 13 [1,7,12,4,11,10,6,0,9,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step277252 : Forces 13 101 13 [1,7,0,4,11,10,6,12,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step277253 : Forces 13 101 13 [1,7,0,4,11,10,6,0,9,12,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step189599 : Forces 13 101 12 [1,7,0,4,11,10,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step277250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277252⟩, True.intro⟩, step277253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277254 : Forces 13 101 13 [1,7,0,4,0,10,6,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277255 : Forces 13 101 13 [1,7,12,4,0,10,6,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step277256 : Forces 13 101 13 [1,7,0,4,12,10,6,11,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step277257 : Forces 13 101 13 [1,7,0,4,0,10,6,11,9,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189600 : Forces 13 101 12 [1,7,0,4,0,10,6,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step277254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277255⟩, True.intro⟩, step277256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189601 : Forces 13 101 12 [1,7,0,4,0,10,6,0,9,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step119232 : Forces 13 101 11 [1,7,0,4,0,10,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step189597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189598⟩, True.intro⟩, step189599⟩, True.intro⟩, True.intro⟩, step189600⟩, True.intro⟩, step189601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189602 : Forces 13 101 12 [1,7,0,4,0,0,6,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189603 : Forces 13 101 12 [1,7,11,4,0,0,6,10,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step277258 : Forces 13 101 13 [1,7,0,4,11,0,6,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277259 : Forces 13 101 13 [1,7,12,4,11,0,6,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step362094 : Forces 13 101 14 [1,7,0,4,11,12,6,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362095 : Forces 13 101 14 [1,7,13,4,11,12,6,10,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step362096 : Forces 13 101 14 [1,7,0,4,11,12,6,10,9,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277260 : Forces 13 101 13 [1,7,0,4,11,12,6,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step362094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277261 : Forces 13 101 13 [1,7,0,4,11,0,6,10,9,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c831441882c518828c2)] ?_
  decide +kernel

theorem step189604 : Forces 13 101 12 [1,7,0,4,11,0,6,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step277258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277259⟩, True.intro⟩, True.intro⟩, step277260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277262 : Forces 13 101 13 [1,7,0,4,0,11,6,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277263 : Forces 13 101 13 [1,7,12,4,0,11,6,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step277264 : Forces 13 101 13 [1,7,0,4,12,11,6,10,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step277265 : Forces 13 101 13 [1,7,0,4,0,11,6,10,9,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189605 : Forces 13 101 12 [1,7,0,4,0,11,6,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step277262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277263⟩, True.intro⟩, step277264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189606 : Forces 13 101 12 [1,7,0,4,0,0,6,10,9,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119233 : Forces 13 101 11 [1,7,0,4,0,0,6,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step189602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189603⟩, True.intro⟩, step189604⟩, step189605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189607 : Forces 13 101 12 [1,7,0,4,0,0,6,0,9,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step189608 : Forces 13 101 12 [1,7,11,4,0,0,6,0,9,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189609 : Forces 13 101 12 [1,7,0,4,11,0,6,0,9,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step362097 : Forces 13 101 14 [1,7,0,4,0,11,6,0,9,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step362098 : Forces 13 101 14 [1,7,13,4,0,11,6,0,9,10,2,3] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step362099 : Forces 13 101 14 [1,7,0,4,13,11,6,0,9,10,2,3] [] Required := by
  refine collision 4 6 8 12 24 ?_
  decide +kernel

theorem step362100 : Forces 13 101 14 [1,7,0,4,0,11,6,13,9,10,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step277266 : Forces 13 101 13 [1,7,0,4,0,11,6,0,9,10,2,3] [] Required := by
  refine splitGap ?_ step362097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362098⟩, True.intro⟩, step362099⟩, True.intro⟩, True.intro⟩, step362100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189610 : Forces 13 101 12 [1,7,0,4,0,11,6,0,9,10,2,3] [] Required := by
  refine advance 9 11 ?_ step277266
  decide +kernel

theorem step189611 : Forces 13 101 12 [1,7,0,4,0,0,6,11,9,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step119234 : Forces 13 101 11 [1,7,0,4,0,0,6,0,9,10,2,3] [] Required := by
  refine splitGap ?_ step189607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189608⟩, True.intro⟩, step189609⟩, step189610⟩, True.intro⟩, step189611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64725 : Forces 13 101 10 [1,7,0,4,0,0,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step119229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119230⟩, True.intro⟩, step119231⟩, step119232⟩, True.intro⟩, step119233⟩, True.intro⟩, step119234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119235 : Forces 13 101 11 [1,7,0,4,0,0,6,0,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step119236 : Forces 13 101 11 [1,7,10,4,0,0,6,0,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step119237 : Forces 13 101 11 [1,7,0,4,10,0,6,0,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step277267 : Forces 13 101 13 [1,7,0,4,0,10,6,0,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step277268 : Forces 13 101 13 [1,7,12,4,0,10,6,0,0,9,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step277269 : Forces 13 101 13 [1,7,0,4,12,10,6,0,0,9,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step362101 : Forces 13 101 14 [1,7,0,4,0,10,6,12,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step362102 : Forces 13 101 14 [1,7,13,4,0,10,6,12,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step362103 : Forces 13 101 14 [1,7,0,4,13,10,6,12,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step435141 : Forces 13 101 16 [1,7,0,4,0,10,6,12,13,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step435142 : Forces 13 101 16 [1,7,15,4,0,10,6,12,13,9,2,3] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step435143 : Forces 13 101 16 [1,7,0,4,15,10,6,12,13,9,2,3] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step410630 : Forces 13 101 15 [1,7,0,4,0,10,6,12,13,9,2,3] [] Required := by
  refine splitGap ?_ step435141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435142⟩, True.intro⟩, step435143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362104 : Forces 13 101 14 [1,7,0,4,0,10,6,12,13,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410630
  decide +kernel

theorem step277270 : Forces 13 101 13 [1,7,0,4,0,10,6,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step362101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362102⟩, True.intro⟩, step362103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362105 : Forces 13 101 14 [1,7,0,4,0,10,6,0,12,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step362106 : Forces 13 101 14 [1,7,13,4,0,10,6,0,12,9,2,3] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step362107 : Forces 13 101 14 [1,7,0,4,13,10,6,0,12,9,2,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step435144 : Forces 13 101 16 [1,7,0,4,0,10,6,13,12,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step435145 : Forces 13 101 16 [1,7,15,4,0,10,6,13,12,9,2,3] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step435146 : Forces 13 101 16 [1,7,0,4,15,10,6,13,12,9,2,3] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step410631 : Forces 13 101 15 [1,7,0,4,0,10,6,13,12,9,2,3] [] Required := by
  refine splitGap ?_ step435144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435145⟩, True.intro⟩, step435146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362108 : Forces 13 101 14 [1,7,0,4,0,10,6,13,12,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410631
  decide +kernel

theorem step277271 : Forces 13 101 13 [1,7,0,4,0,10,6,0,12,9,2,3] [] Required := by
  refine splitGap ?_ step362105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362106⟩, True.intro⟩, step362107⟩, True.intro⟩, True.intro⟩, step362108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189612 : Forces 13 101 12 [1,7,0,4,0,10,6,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step277267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277268⟩, True.intro⟩, step277269⟩, True.intro⟩, True.intro⟩, step277270⟩, step277271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119238 : Forces 13 101 11 [1,7,0,4,0,10,6,0,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step189612
  decide +kernel

theorem step277272 : Forces 13 101 13 [1,7,0,4,0,0,6,10,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step277273 : Forces 13 101 13 [1,7,12,4,0,0,6,10,0,9,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step277274 : Forces 13 101 13 [1,7,0,4,12,0,6,10,0,9,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step362109 : Forces 13 101 14 [1,7,0,4,0,12,6,10,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step362110 : Forces 13 101 14 [1,7,13,4,0,12,6,10,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step362111 : Forces 13 101 14 [1,7,0,4,13,12,6,10,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step435147 : Forces 13 101 16 [1,7,0,4,0,12,6,10,13,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step435148 : Forces 13 101 16 [1,7,15,4,0,12,6,10,13,9,2,3] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step435149 : Forces 13 101 16 [1,7,0,4,15,12,6,10,13,9,2,3] [] Required := by
  refine collision 4 6 8 12 27 ?_
  decide +kernel

theorem step410632 : Forces 13 101 15 [1,7,0,4,0,12,6,10,13,9,2,3] [] Required := by
  refine splitGap ?_ step435147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435148⟩, True.intro⟩, step435149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362112 : Forces 13 101 14 [1,7,0,4,0,12,6,10,13,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410632
  decide +kernel

theorem step277275 : Forces 13 101 13 [1,7,0,4,0,12,6,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step362109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362110⟩, True.intro⟩, step362111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277276 : Forces 13 101 13 [1,7,0,4,0,0,6,10,12,9,2,3] [] Required := by
  refine priced 7 [(1,p 0x89e39482c418820c2)] ?_
  decide +kernel

theorem step189613 : Forces 13 101 12 [1,7,0,4,0,0,6,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step277272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277273⟩, True.intro⟩, step277274⟩, step277275⟩, True.intro⟩, True.intro⟩, step277276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119239 : Forces 13 101 11 [1,7,0,4,0,0,6,10,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step189613
  decide +kernel

theorem step277277 : Forces 13 101 13 [1,7,0,4,0,0,6,0,10,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step277278 : Forces 13 101 13 [1,7,12,4,0,0,6,0,10,9,2,3] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step362113 : Forces 13 101 14 [1,7,0,4,12,0,6,0,10,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step362114 : Forces 13 101 14 [1,7,13,4,12,0,6,0,10,9,2,3] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step362115 : Forces 13 101 14 [1,7,0,4,12,13,6,0,10,9,2,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step362116 : Forces 13 101 14 [1,7,0,4,12,0,6,13,10,9,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step277279 : Forces 13 101 13 [1,7,0,4,12,0,6,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step362113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362114⟩, True.intro⟩, True.intro⟩, step362115⟩, True.intro⟩, step362116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362117 : Forces 13 101 14 [1,7,0,4,0,12,6,0,10,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step362118 : Forces 13 101 14 [1,7,13,4,0,12,6,0,10,9,2,3] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step435150 : Forces 13 101 16 [1,7,0,4,13,12,6,0,10,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step435151 : Forces 13 101 16 [1,7,15,4,13,12,6,0,10,9,2,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step435152 : Forces 13 101 16 [1,7,0,4,13,12,6,15,10,9,2,3] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step410633 : Forces 13 101 15 [1,7,0,4,13,12,6,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step435150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362119 : Forces 13 101 14 [1,7,0,4,13,12,6,0,10,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410633
  decide +kernel

theorem step362120 : Forces 13 101 14 [1,7,0,4,0,12,6,13,10,9,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step277280 : Forces 13 101 13 [1,7,0,4,0,12,6,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step362117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362118⟩, True.intro⟩, step362119⟩, True.intro⟩, True.intro⟩, step362120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277281 : Forces 13 101 13 [1,7,0,4,0,0,6,12,10,9,2,3] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step189614 : Forces 13 101 12 [1,7,0,4,0,0,6,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step277277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277278⟩, True.intro⟩, step277279⟩, step277280⟩, True.intro⟩, step277281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119240 : Forces 13 101 11 [1,7,0,4,0,0,6,0,10,9,2,3] [] Required := by
  refine advance 9 11 ?_ step189614
  decide +kernel

theorem step64726 : Forces 13 101 10 [1,7,0,4,0,0,6,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step119235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119236⟩, True.intro⟩, step119237⟩, step119238⟩, True.intro⟩, step119239⟩, step119240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30552 : Forces 13 101 9 [1,7,0,4,0,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64721⟩, True.intro⟩, step64722⟩, step64723⟩, True.intro⟩, step64724⟩, step64725⟩, step64726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14015 : Forces 13 101 8 [1,7,0,4,0,0,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step30552
  decide +kernel

end Pure13L101
