import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72474 : Forces 13 101 10 [1,3,0,6,0,0,8,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step72475 : Forces 13 101 10 [1,3,9,6,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step131386 : Forces 13 101 11 [1,3,0,6,9,0,8,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step131387 : Forces 13 101 11 [1,3,10,6,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step206188 : Forces 13 101 12 [1,3,0,6,9,10,8,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step206189 : Forces 13 101 12 [1,3,11,6,9,10,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step206190 : Forces 13 101 12 [1,3,0,6,9,10,8,11,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step297339 : Forces 13 101 13 [1,3,0,6,9,10,8,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297340 : Forces 13 101 13 [1,3,12,6,9,10,8,0,11,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step374293 : Forces 13 101 14 [1,3,0,6,9,10,8,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374294 : Forces 13 101 14 [1,3,13,6,9,10,8,12,11,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step374295 : Forces 13 101 14 [1,3,0,6,9,10,8,12,11,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step297341 : Forces 13 101 13 [1,3,0,6,9,10,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step374293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297342 : Forces 13 101 13 [1,3,0,6,9,10,8,0,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step206191 : Forces 13 101 12 [1,3,0,6,9,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step297339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297341⟩, True.intro⟩, step297342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206192 : Forces 13 101 12 [1,3,0,6,9,10,8,0,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step131388 : Forces 13 101 11 [1,3,0,6,9,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step206188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206190⟩, step206191⟩, step206192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206193 : Forces 13 101 12 [1,3,0,6,9,0,8,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step206194 : Forces 13 101 12 [1,3,11,6,9,0,8,10,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step297343 : Forces 13 101 13 [1,3,0,6,9,11,8,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297344 : Forces 13 101 13 [1,3,12,6,9,11,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step374296 : Forces 13 101 14 [1,3,0,6,9,11,8,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374297 : Forces 13 101 14 [1,3,13,6,9,11,8,10,12,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step374298 : Forces 13 101 14 [1,3,0,6,9,11,8,10,12,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step297345 : Forces 13 101 13 [1,3,0,6,9,11,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step374296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297346 : Forces 13 101 13 [1,3,0,6,9,11,8,10,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206195 : Forces 13 101 12 [1,3,0,6,9,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step297343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297345⟩, step297346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297347 : Forces 13 101 13 [1,3,0,6,9,0,8,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297348 : Forces 13 101 13 [1,3,12,6,9,0,8,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step297349 : Forces 13 101 13 [1,3,0,6,9,12,8,10,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step374299 : Forces 13 101 14 [1,3,0,6,9,0,8,10,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374300 : Forces 13 101 14 [1,3,13,6,9,0,8,10,11,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step374301 : Forces 13 101 14 [1,3,0,6,9,13,8,10,11,12,5,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step297350 : Forces 13 101 13 [1,3,0,6,9,0,8,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step374299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374300⟩, True.intro⟩, True.intro⟩, step374301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206196 : Forces 13 101 12 [1,3,0,6,9,0,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step297347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297348⟩, True.intro⟩, True.intro⟩, step297349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206197 : Forces 13 101 12 [1,3,0,6,9,0,8,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131389 : Forces 13 101 11 [1,3,0,6,9,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step206193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206194⟩, True.intro⟩, True.intro⟩, step206195⟩, True.intro⟩, True.intro⟩, step206196⟩, step206197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206198 : Forces 13 101 12 [1,3,0,6,9,0,8,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step206199 : Forces 13 101 12 [1,3,11,6,9,0,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step297351 : Forces 13 101 13 [1,3,0,6,9,11,8,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297352 : Forces 13 101 13 [1,3,12,6,9,11,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step297353 : Forces 13 101 13 [1,3,0,6,9,11,8,12,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step297354 : Forces 13 101 13 [1,3,0,6,9,11,8,0,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206200 : Forces 13 101 12 [1,3,0,6,9,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step297351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297353⟩, True.intro⟩, step297354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297355 : Forces 13 101 13 [1,3,0,6,9,0,8,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297356 : Forces 13 101 13 [1,3,12,6,9,0,8,11,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step297357 : Forces 13 101 13 [1,3,0,6,9,12,8,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step297358 : Forces 13 101 13 [1,3,0,6,9,0,8,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206201 : Forces 13 101 12 [1,3,0,6,9,0,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step297355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297356⟩, True.intro⟩, True.intro⟩, step297357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297359 : Forces 13 101 13 [1,3,0,6,9,0,8,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step297360 : Forces 13 101 13 [1,3,12,6,9,0,8,0,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step297361 : Forces 13 101 13 [1,3,0,6,9,12,8,0,10,11,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step374302 : Forces 13 101 14 [1,3,0,6,9,0,8,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374303 : Forces 13 101 14 [1,3,13,6,9,0,8,12,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374304 : Forces 13 101 14 [1,3,0,6,9,13,8,12,10,11,5,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step297362 : Forces 13 101 13 [1,3,0,6,9,0,8,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step374302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374303⟩, True.intro⟩, True.intro⟩, step374304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206202 : Forces 13 101 12 [1,3,0,6,9,0,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step297359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297360⟩, True.intro⟩, True.intro⟩, step297361⟩, True.intro⟩, step297362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131390 : Forces 13 101 11 [1,3,0,6,9,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step206198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206199⟩, True.intro⟩, True.intro⟩, step206200⟩, True.intro⟩, step206201⟩, True.intro⟩, step206202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131391 : Forces 13 101 11 [1,3,0,6,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step72476 : Forces 13 101 10 [1,3,0,6,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131387⟩, True.intro⟩, True.intro⟩, step131388⟩, True.intro⟩, step131389⟩, step131390⟩, step131391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131392 : Forces 13 101 11 [1,3,0,6,0,9,8,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step131393 : Forces 13 101 11 [1,3,10,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step206203 : Forces 13 101 12 [1,3,0,6,10,9,8,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step206204 : Forces 13 101 12 [1,3,11,6,10,9,8,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step206205 : Forces 13 101 12 [1,3,0,6,10,9,8,11,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step297363 : Forces 13 101 13 [1,3,0,6,10,9,8,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297364 : Forces 13 101 13 [1,3,12,6,10,9,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step374305 : Forces 13 101 14 [1,3,0,6,10,9,8,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374306 : Forces 13 101 14 [1,3,13,6,10,9,8,12,11,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step374307 : Forces 13 101 14 [1,3,0,6,10,9,8,12,11,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step297365 : Forces 13 101 13 [1,3,0,6,10,9,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step374305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297366 : Forces 13 101 13 [1,3,0,6,10,9,8,0,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step206206 : Forces 13 101 12 [1,3,0,6,10,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step297363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297365⟩, True.intro⟩, step297366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206207 : Forces 13 101 12 [1,3,0,6,10,9,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131394 : Forces 13 101 11 [1,3,0,6,10,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step206203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206205⟩, step206206⟩, step206207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206208 : Forces 13 101 12 [1,3,0,6,0,9,8,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step206209 : Forces 13 101 12 [1,3,11,6,0,9,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step206210 : Forces 13 101 12 [1,3,0,6,11,9,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step297367 : Forces 13 101 13 [1,3,0,6,0,9,8,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step297368 : Forces 13 101 13 [1,3,12,6,0,9,8,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step297369 : Forces 13 101 13 [1,3,0,6,12,9,8,10,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step297370 : Forces 13 101 13 [1,3,0,6,0,9,8,10,11,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step206211 : Forces 13 101 12 [1,3,0,6,0,9,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step297367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297368⟩, True.intro⟩, step297369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206212 : Forces 13 101 12 [1,3,0,6,0,9,8,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131395 : Forces 13 101 11 [1,3,0,6,0,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step206208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206209⟩, True.intro⟩, step206210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206211⟩, step206212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206213 : Forces 13 101 12 [1,3,0,6,0,9,8,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step206214 : Forces 13 101 12 [1,3,11,6,0,9,8,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step206215 : Forces 13 101 12 [1,3,0,6,11,9,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step297371 : Forces 13 101 13 [1,3,0,6,0,9,8,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step297372 : Forces 13 101 13 [1,3,12,6,0,9,8,11,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step297373 : Forces 13 101 13 [1,3,0,6,12,9,8,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step297374 : Forces 13 101 13 [1,3,0,6,0,9,8,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206216 : Forces 13 101 12 [1,3,0,6,0,9,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step297371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297372⟩, True.intro⟩, step297373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297375 : Forces 13 101 13 [1,3,0,6,0,9,8,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step297376 : Forces 13 101 13 [1,3,12,6,0,9,8,0,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step297377 : Forces 13 101 13 [1,3,0,6,12,9,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step374308 : Forces 13 101 14 [1,3,0,6,0,9,8,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374309 : Forces 13 101 14 [1,3,13,6,0,9,8,12,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374310 : Forces 13 101 14 [1,3,0,6,13,9,8,12,10,11,5,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step297378 : Forces 13 101 13 [1,3,0,6,0,9,8,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step374308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374309⟩, True.intro⟩, step374310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206217 : Forces 13 101 12 [1,3,0,6,0,9,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step297375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297376⟩, True.intro⟩, step297377⟩, True.intro⟩, True.intro⟩, step297378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131396 : Forces 13 101 11 [1,3,0,6,0,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step206213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206214⟩, True.intro⟩, step206215⟩, True.intro⟩, True.intro⟩, step206216⟩, True.intro⟩, step206217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131397 : Forces 13 101 11 [1,3,0,6,0,9,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step72477 : Forces 13 101 10 [1,3,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131393⟩, True.intro⟩, step131394⟩, True.intro⟩, True.intro⟩, step131395⟩, step131396⟩, step131397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131398 : Forces 13 101 11 [1,3,0,6,0,0,8,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step131399 : Forces 13 101 11 [1,3,10,6,0,0,8,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step206218 : Forces 13 101 12 [1,3,0,6,10,0,8,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step206219 : Forces 13 101 12 [1,3,11,6,10,0,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step297379 : Forces 13 101 13 [1,3,0,6,10,11,8,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297380 : Forces 13 101 13 [1,3,12,6,10,11,8,9,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step297381 : Forces 13 101 13 [1,3,0,6,10,11,8,9,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step297382 : Forces 13 101 13 [1,3,0,6,10,11,8,9,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206220 : Forces 13 101 12 [1,3,0,6,10,11,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step297379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297381⟩, step297382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297383 : Forces 13 101 13 [1,3,0,6,10,0,8,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297384 : Forces 13 101 13 [1,3,12,6,10,0,8,9,11,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step297385 : Forces 13 101 13 [1,3,0,6,10,12,8,9,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step297386 : Forces 13 101 13 [1,3,0,6,10,0,8,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step206221 : Forces 13 101 12 [1,3,0,6,10,0,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step297383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297384⟩, True.intro⟩, True.intro⟩, step297385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206222 : Forces 13 101 12 [1,3,0,6,10,0,8,9,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131400 : Forces 13 101 11 [1,3,0,6,10,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step206218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206219⟩, True.intro⟩, True.intro⟩, step206220⟩, True.intro⟩, True.intro⟩, step206221⟩, step206222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206223 : Forces 13 101 12 [1,3,0,6,0,10,8,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step206224 : Forces 13 101 12 [1,3,11,6,0,10,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step206225 : Forces 13 101 12 [1,3,0,6,11,10,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step297387 : Forces 13 101 13 [1,3,0,6,0,10,8,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step297388 : Forces 13 101 13 [1,3,12,6,0,10,8,9,11,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step297389 : Forces 13 101 13 [1,3,0,6,12,10,8,9,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step297390 : Forces 13 101 13 [1,3,0,6,0,10,8,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step206226 : Forces 13 101 12 [1,3,0,6,0,10,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step297387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297388⟩, True.intro⟩, step297389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206227 : Forces 13 101 12 [1,3,0,6,0,10,8,9,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step131401 : Forces 13 101 11 [1,3,0,6,0,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step206223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206224⟩, True.intro⟩, step206225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206226⟩, step206227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206228 : Forces 13 101 12 [1,3,0,6,0,0,8,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step206229 : Forces 13 101 12 [1,3,11,6,0,0,8,9,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step206230 : Forces 13 101 12 [1,3,0,6,11,0,8,9,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step206231 : Forces 13 101 12 [1,3,0,6,0,11,8,9,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step297391 : Forces 13 101 13 [1,3,0,6,0,0,8,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step297392 : Forces 13 101 13 [1,3,12,6,0,0,8,9,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step297393 : Forces 13 101 13 [1,3,0,6,12,0,8,9,10,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step374311 : Forces 13 101 14 [1,3,0,6,0,12,8,9,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374312 : Forces 13 101 14 [1,3,13,6,0,12,8,9,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374313 : Forces 13 101 14 [1,3,0,6,13,12,8,9,10,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step297394 : Forces 13 101 13 [1,3,0,6,0,12,8,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step374311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374312⟩, True.intro⟩, step374313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206232 : Forces 13 101 12 [1,3,0,6,0,0,8,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step297391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297392⟩, True.intro⟩, step297393⟩, step297394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131402 : Forces 13 101 11 [1,3,0,6,0,0,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step206228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206229⟩, True.intro⟩, step206230⟩, step206231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131403 : Forces 13 101 11 [1,3,0,6,0,0,8,9,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step72478 : Forces 13 101 10 [1,3,0,6,0,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step131398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131399⟩, True.intro⟩, step131400⟩, step131401⟩, True.intro⟩, True.intro⟩, step131402⟩, step131403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131404 : Forces 13 101 11 [1,3,0,6,0,0,8,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step131405 : Forces 13 101 11 [1,3,10,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x193149264a0e44f18a40a51852882942),(5,p 0x3252924c941c79a2948),(1,p 0x52944c841c7962948)] ?_
  decide +kernel

theorem step206233 : Forces 13 101 12 [1,3,0,6,10,0,8,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step206234 : Forces 13 101 12 [1,3,11,6,10,0,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step297395 : Forces 13 101 13 [1,3,0,6,10,11,8,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297396 : Forces 13 101 13 [1,3,12,6,10,11,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step297397 : Forces 13 101 13 [1,3,0,6,10,11,8,12,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step297398 : Forces 13 101 13 [1,3,0,6,10,11,8,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206235 : Forces 13 101 12 [1,3,0,6,10,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step297395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297397⟩, True.intro⟩, step297398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297399 : Forces 13 101 13 [1,3,0,6,10,0,8,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297400 : Forces 13 101 13 [1,3,12,6,10,0,8,11,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step297401 : Forces 13 101 13 [1,3,0,6,10,12,8,11,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step297402 : Forces 13 101 13 [1,3,0,6,10,0,8,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206236 : Forces 13 101 12 [1,3,0,6,10,0,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step297399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297400⟩, True.intro⟩, True.intro⟩, step297401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206237 : Forces 13 101 12 [1,3,0,6,10,0,8,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131406 : Forces 13 101 11 [1,3,0,6,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step206233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206234⟩, True.intro⟩, True.intro⟩, step206235⟩, True.intro⟩, step206236⟩, True.intro⟩, step206237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206238 : Forces 13 101 12 [1,3,0,6,0,10,8,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step297403 : Forces 13 101 13 [1,3,11,6,0,10,8,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step297404 : Forces 13 101 13 [1,3,11,6,12,10,8,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step297405 : Forces 13 101 13 [1,3,11,6,0,10,8,12,9,0,5,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step297406 : Forces 13 101 13 [1,3,11,6,0,10,8,0,9,12,5,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step206239 : Forces 13 101 12 [1,3,11,6,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step297403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297404⟩, True.intro⟩, True.intro⟩, step297405⟩, True.intro⟩, step297406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297407 : Forces 13 101 13 [1,3,0,6,11,10,8,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297408 : Forces 13 101 13 [1,3,12,6,11,10,8,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step297409 : Forces 13 101 13 [1,3,0,6,11,10,8,12,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step297410 : Forces 13 101 13 [1,3,0,6,11,10,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step206240 : Forces 13 101 12 [1,3,0,6,11,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step297407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297409⟩, True.intro⟩, step297410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297411 : Forces 13 101 13 [1,3,0,6,0,10,8,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step297412 : Forces 13 101 13 [1,3,12,6,0,10,8,11,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step297413 : Forces 13 101 13 [1,3,0,6,12,10,8,11,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step297414 : Forces 13 101 13 [1,3,0,6,0,10,8,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206241 : Forces 13 101 12 [1,3,0,6,0,10,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step297411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297412⟩, True.intro⟩, step297413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206242 : Forces 13 101 12 [1,3,0,6,0,10,8,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step131407 : Forces 13 101 11 [1,3,0,6,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step206238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206239⟩, True.intro⟩, step206240⟩, True.intro⟩, True.intro⟩, step206241⟩, True.intro⟩, step206242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206243 : Forces 13 101 12 [1,3,0,6,0,0,8,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step206244 : Forces 13 101 12 [1,3,11,6,0,0,8,10,9,0,5,2] [] Required := by
  refine priced 2 [(1,p 0xb5287962948)] ?_
  decide +kernel

theorem step297415 : Forces 13 101 13 [1,3,0,6,11,0,8,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297416 : Forces 13 101 13 [1,3,12,6,11,0,8,10,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step374314 : Forces 13 101 14 [1,3,0,6,11,12,8,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374315 : Forces 13 101 14 [1,3,13,6,11,12,8,10,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step374316 : Forces 13 101 14 [1,3,0,6,11,12,8,10,9,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step297417 : Forces 13 101 13 [1,3,0,6,11,12,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step374314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297418 : Forces 13 101 13 [1,3,0,6,11,0,8,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206245 : Forces 13 101 12 [1,3,0,6,11,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step297415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297416⟩, True.intro⟩, True.intro⟩, step297417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206246 : Forces 13 101 12 [1,3,0,6,0,11,8,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step206247 : Forces 13 101 12 [1,3,0,6,0,0,8,10,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131408 : Forces 13 101 11 [1,3,0,6,0,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step206243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206244⟩, True.intro⟩, step206245⟩, step206246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206248 : Forces 13 101 12 [1,3,0,6,0,0,8,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step206249 : Forces 13 101 12 [1,3,11,6,0,0,8,0,9,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step206250 : Forces 13 101 12 [1,3,0,6,11,0,8,0,9,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step206251 : Forces 13 101 12 [1,3,0,6,0,11,8,0,9,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step206252 : Forces 13 101 12 [1,3,0,6,0,0,8,11,9,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step131409 : Forces 13 101 11 [1,3,0,6,0,0,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step206248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206249⟩, True.intro⟩, step206250⟩, step206251⟩, True.intro⟩, step206252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72479 : Forces 13 101 10 [1,3,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step131404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131405⟩, True.intro⟩, step131406⟩, step131407⟩, True.intro⟩, step131408⟩, True.intro⟩, step131409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131410 : Forces 13 101 11 [1,3,0,6,0,0,8,0,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step131411 : Forces 13 101 11 [1,3,10,6,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step131412 : Forces 13 101 11 [1,3,0,6,10,0,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step206253 : Forces 13 101 12 [1,3,0,6,0,10,8,0,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step206254 : Forces 13 101 12 [1,3,11,6,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step297419 : Forces 13 101 13 [1,3,0,6,11,10,8,0,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step297420 : Forces 13 101 13 [1,3,12,6,11,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374317 : Forces 13 101 14 [1,3,0,6,11,10,8,12,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374318 : Forces 13 101 14 [1,3,13,6,11,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374319 : Forces 13 101 14 [1,3,0,6,11,10,8,12,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step297421 : Forces 13 101 13 [1,3,0,6,11,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step374317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297422 : Forces 13 101 13 [1,3,0,6,11,10,8,0,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step206255 : Forces 13 101 12 [1,3,0,6,11,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step297419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297421⟩, step297422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297423 : Forces 13 101 13 [1,3,0,6,0,10,8,11,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step297424 : Forces 13 101 13 [1,3,12,6,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step297425 : Forces 13 101 13 [1,3,0,6,12,10,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step374320 : Forces 13 101 14 [1,3,0,6,0,10,8,11,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374321 : Forces 13 101 14 [1,3,13,6,0,10,8,11,12,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374322 : Forces 13 101 14 [1,3,0,6,13,10,8,11,12,9,5,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step297426 : Forces 13 101 13 [1,3,0,6,0,10,8,11,12,9,5,2] [] Required := by
  refine splitGap ?_ step374320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374321⟩, True.intro⟩, step374322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206256 : Forces 13 101 12 [1,3,0,6,0,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step297423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297424⟩, True.intro⟩, step297425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297427 : Forces 13 101 13 [1,3,0,6,0,10,8,0,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step297428 : Forces 13 101 13 [1,3,12,6,0,10,8,0,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step297429 : Forces 13 101 13 [1,3,0,6,12,10,8,0,11,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step297430 : Forces 13 101 13 [1,3,0,6,0,10,8,12,11,9,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step206257 : Forces 13 101 12 [1,3,0,6,0,10,8,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step297427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297428⟩, True.intro⟩, step297429⟩, True.intro⟩, True.intro⟩, step297430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131413 : Forces 13 101 11 [1,3,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step206253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206254⟩, True.intro⟩, step206255⟩, True.intro⟩, True.intro⟩, step206256⟩, step206257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206258 : Forces 13 101 12 [1,3,0,6,0,0,8,10,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step206259 : Forces 13 101 12 [1,3,11,6,0,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step297431 : Forces 13 101 13 [1,3,0,6,11,0,8,10,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step297432 : Forces 13 101 13 [1,3,12,6,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374323 : Forces 13 101 14 [1,3,0,6,11,12,8,10,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374324 : Forces 13 101 14 [1,3,13,6,11,12,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374325 : Forces 13 101 14 [1,3,0,6,11,12,8,10,13,9,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step297433 : Forces 13 101 13 [1,3,0,6,11,12,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step374323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374326 : Forces 13 101 14 [1,3,0,6,11,0,8,10,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374327 : Forces 13 101 14 [1,3,13,6,11,0,8,10,12,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374328 : Forces 13 101 14 [1,3,0,6,11,13,8,10,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step297434 : Forces 13 101 13 [1,3,0,6,11,0,8,10,12,9,5,2] [] Required := by
  refine splitGap ?_ step374326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374327⟩, True.intro⟩, True.intro⟩, step374328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206260 : Forces 13 101 12 [1,3,0,6,11,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step297431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297432⟩, True.intro⟩, True.intro⟩, step297433⟩, True.intro⟩, True.intro⟩, step297434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297435 : Forces 13 101 13 [1,3,0,6,0,11,8,10,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step297436 : Forces 13 101 13 [1,3,12,6,0,11,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step297437 : Forces 13 101 13 [1,3,0,6,12,11,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step374329 : Forces 13 101 14 [1,3,0,6,0,11,8,10,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374330 : Forces 13 101 14 [1,3,13,6,0,11,8,10,12,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374331 : Forces 13 101 14 [1,3,0,6,13,11,8,10,12,9,5,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step297438 : Forces 13 101 13 [1,3,0,6,0,11,8,10,12,9,5,2] [] Required := by
  refine splitGap ?_ step374329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374330⟩, True.intro⟩, step374331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206261 : Forces 13 101 12 [1,3,0,6,0,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step297435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297436⟩, True.intro⟩, step297437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297439 : Forces 13 101 13 [1,3,0,6,0,0,8,10,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step297440 : Forces 13 101 13 [1,3,12,6,0,0,8,10,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step297441 : Forces 13 101 13 [1,3,0,6,12,0,8,10,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step297442 : Forces 13 101 13 [1,3,0,6,0,12,8,10,11,9,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step206262 : Forces 13 101 12 [1,3,0,6,0,0,8,10,11,9,5,2] [] Required := by
  refine splitGap ?_ step297439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297440⟩, True.intro⟩, step297441⟩, step297442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131414 : Forces 13 101 11 [1,3,0,6,0,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step206258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206259⟩, True.intro⟩, step206260⟩, step206261⟩, True.intro⟩, True.intro⟩, step206262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206263 : Forces 13 101 12 [1,3,0,6,0,0,8,0,10,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step206264 : Forces 13 101 12 [1,3,11,6,0,0,8,0,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step297443 : Forces 13 101 13 [1,3,0,6,11,0,8,0,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step297444 : Forces 13 101 13 [1,3,12,6,11,0,8,0,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374332 : Forces 13 101 14 [1,3,0,6,11,12,8,0,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step374333 : Forces 13 101 14 [1,3,13,6,11,12,8,0,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374334 : Forces 13 101 14 [1,3,0,6,11,12,8,13,10,9,5,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step297445 : Forces 13 101 13 [1,3,0,6,11,12,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step374332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374335 : Forces 13 101 14 [1,3,0,6,11,0,8,12,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374336 : Forces 13 101 14 [1,3,13,6,11,0,8,12,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374337 : Forces 13 101 14 [1,3,0,6,11,13,8,12,10,9,5,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step297446 : Forces 13 101 13 [1,3,0,6,11,0,8,12,10,9,5,2] [] Required := by
  refine splitGap ?_ step374335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374336⟩, True.intro⟩, True.intro⟩, step374337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206265 : Forces 13 101 12 [1,3,0,6,11,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step297443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297444⟩, True.intro⟩, True.intro⟩, step297445⟩, True.intro⟩, step297446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206266 : Forces 13 101 12 [1,3,0,6,0,11,8,0,10,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step206267 : Forces 13 101 12 [1,3,0,6,0,0,8,11,10,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step131415 : Forces 13 101 11 [1,3,0,6,0,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step206263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206264⟩, True.intro⟩, step206265⟩, step206266⟩, True.intro⟩, step206267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72480 : Forces 13 101 10 [1,3,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step131410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131411⟩, True.intro⟩, step131412⟩, step131413⟩, True.intro⟩, step131414⟩, step131415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33636 : Forces 13 101 9 [1,3,0,6,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step72474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72475⟩, True.intro⟩, step72476⟩, step72477⟩, True.intro⟩, step72478⟩, step72479⟩, step72480⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
