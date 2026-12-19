import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62852 : Forces 13 101 10 [1,3,0,8,0,0,6,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step62853 : Forces 13 101 10 [1,3,9,8,0,0,6,0,0,0,2,5] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step116287 : Forces 13 101 11 [1,3,0,8,9,0,6,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step116288 : Forces 13 101 11 [1,3,10,8,9,0,6,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step185260 : Forces 13 101 12 [1,3,0,8,9,10,6,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step185261 : Forces 13 101 12 [1,3,11,8,9,10,6,0,0,0,2,5] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step185262 : Forces 13 101 12 [1,3,0,8,9,10,6,11,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step273395 : Forces 13 101 13 [1,3,0,8,9,10,6,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273396 : Forces 13 101 13 [1,3,12,8,9,10,6,0,11,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step360269 : Forces 13 101 14 [1,3,0,8,9,10,6,12,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360270 : Forces 13 101 14 [1,3,13,8,9,10,6,12,11,0,2,5] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step409589 : Forces 13 101 15 [1,3,0,8,9,10,6,12,11,13,2,5] [14] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step409590 : Forces 13 101 15 [1,3,14,8,9,10,6,12,11,13,2,5] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step360271 : Forces 13 101 14 [1,3,0,8,9,10,6,12,11,13,2,5] [] Required := by
  refine splitGap ?_ step409589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273397 : Forces 13 101 13 [1,3,0,8,9,10,6,12,11,0,2,5] [] Required := by
  refine splitGap ?_ step360269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273398 : Forces 13 101 13 [1,3,0,8,9,10,6,0,11,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185263 : Forces 13 101 12 [1,3,0,8,9,10,6,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step273395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273397⟩, True.intro⟩, step273398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273399 : Forces 13 101 13 [1,3,0,8,9,10,6,0,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step273400 : Forces 13 101 13 [1,3,12,8,9,10,6,0,0,11,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step273401 : Forces 13 101 13 [1,3,0,8,9,10,6,12,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step273402 : Forces 13 101 13 [1,3,0,8,9,10,6,0,12,11,2,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step185264 : Forces 13 101 12 [1,3,0,8,9,10,6,0,0,11,2,5] [] Required := by
  refine splitGap ?_ step273399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273401⟩, step273402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116289 : Forces 13 101 11 [1,3,0,8,9,10,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step185260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185262⟩, step185263⟩, step185264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185265 : Forces 13 101 12 [1,3,0,8,9,0,6,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step185266 : Forces 13 101 12 [1,3,11,8,9,0,6,10,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step185267 : Forces 13 101 12 [1,3,0,8,9,11,6,10,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step273403 : Forces 13 101 13 [1,3,0,8,9,0,6,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step273404 : Forces 13 101 13 [1,3,12,8,9,0,6,10,11,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step273405 : Forces 13 101 13 [1,3,0,8,9,12,6,10,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step273406 : Forces 13 101 13 [1,3,0,8,9,0,6,10,11,12,2,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step185268 : Forces 13 101 12 [1,3,0,8,9,0,6,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step273403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273404⟩, True.intro⟩, True.intro⟩, step273405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273407 : Forces 13 101 13 [1,3,0,8,9,0,6,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step273408 : Forces 13 101 13 [1,3,12,8,9,0,6,10,0,11,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step273409 : Forces 13 101 13 [1,3,0,8,9,12,6,10,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step409591 : Forces 13 101 15 [1,3,0,8,9,0,6,10,12,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step409592 : Forces 13 101 15 [1,3,14,8,9,0,6,10,12,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409593 : Forces 13 101 15 [1,3,0,8,9,14,6,10,12,11,2,5] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step360272 : Forces 13 101 14 [1,3,0,8,9,0,6,10,12,11,2,5] [] Required := by
  refine splitGap ?_ step409591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409592⟩, True.intro⟩, True.intro⟩, step409593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273410 : Forces 13 101 13 [1,3,0,8,9,0,6,10,12,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360272
  decide +kernel

theorem step185269 : Forces 13 101 12 [1,3,0,8,9,0,6,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step273407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273408⟩, True.intro⟩, True.intro⟩, step273409⟩, True.intro⟩, True.intro⟩, step273410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116290 : Forces 13 101 11 [1,3,0,8,9,0,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step185265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185266⟩, True.intro⟩, True.intro⟩, step185267⟩, True.intro⟩, True.intro⟩, step185268⟩, step185269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185270 : Forces 13 101 12 [1,3,0,8,9,0,6,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step185271 : Forces 13 101 12 [1,3,11,8,9,0,6,0,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step185272 : Forces 13 101 12 [1,3,0,8,9,11,6,0,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step185273 : Forces 13 101 12 [1,3,0,8,9,0,6,11,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step273411 : Forces 13 101 13 [1,3,0,8,9,0,6,0,10,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step273412 : Forces 13 101 13 [1,3,12,8,9,0,6,0,10,11,2,5] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step273413 : Forces 13 101 13 [1,3,0,8,9,12,6,0,10,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step273414 : Forces 13 101 13 [1,3,0,8,9,0,6,12,10,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step185274 : Forces 13 101 12 [1,3,0,8,9,0,6,0,10,11,2,5] [] Required := by
  refine splitGap ?_ step273411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273412⟩, True.intro⟩, True.intro⟩, step273413⟩, True.intro⟩, step273414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116291 : Forces 13 101 11 [1,3,0,8,9,0,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step185270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185271⟩, True.intro⟩, True.intro⟩, step185272⟩, True.intro⟩, step185273⟩, True.intro⟩, step185274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116292 : Forces 13 101 11 [1,3,0,8,9,0,6,0,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step62854 : Forces 13 101 10 [1,3,0,8,9,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116288⟩, True.intro⟩, True.intro⟩, step116289⟩, True.intro⟩, step116290⟩, step116291⟩, step116292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116293 : Forces 13 101 11 [1,3,0,8,0,9,6,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step116294 : Forces 13 101 11 [1,3,10,8,0,9,6,0,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step185275 : Forces 13 101 12 [1,3,0,8,10,9,6,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step185276 : Forces 13 101 12 [1,3,11,8,10,9,6,0,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step273415 : Forces 13 101 13 [1,3,0,8,10,9,6,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273416 : Forces 13 101 13 [1,3,12,8,10,9,6,11,0,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step360273 : Forces 13 101 14 [1,3,0,8,10,9,6,11,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360274 : Forces 13 101 14 [1,3,13,8,10,9,6,11,12,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step360275 : Forces 13 101 14 [1,3,0,8,10,9,6,11,12,13,2,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step273417 : Forces 13 101 13 [1,3,0,8,10,9,6,11,12,0,2,5] [] Required := by
  refine splitGap ?_ step360273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273418 : Forces 13 101 13 [1,3,0,8,10,9,6,11,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185277 : Forces 13 101 12 [1,3,0,8,10,9,6,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step273415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273417⟩, step273418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273419 : Forces 13 101 13 [1,3,0,8,10,9,6,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273420 : Forces 13 101 13 [1,3,12,8,10,9,6,0,11,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step273421 : Forces 13 101 13 [1,3,0,8,10,9,6,12,11,0,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step273422 : Forces 13 101 13 [1,3,0,8,10,9,6,0,11,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185278 : Forces 13 101 12 [1,3,0,8,10,9,6,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step273419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273421⟩, True.intro⟩, step273422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185279 : Forces 13 101 12 [1,3,0,8,10,9,6,0,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116295 : Forces 13 101 11 [1,3,0,8,10,9,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step185275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185277⟩, step185278⟩, step185279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185280 : Forces 13 101 12 [1,3,0,8,0,9,6,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step185281 : Forces 13 101 12 [1,3,11,8,0,9,6,10,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step273423 : Forces 13 101 13 [1,3,0,8,11,9,6,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273424 : Forces 13 101 13 [1,3,12,8,11,9,6,10,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step273425 : Forces 13 101 13 [1,3,0,8,11,9,6,10,12,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273426 : Forces 13 101 13 [1,3,0,8,11,9,6,10,0,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185282 : Forces 13 101 12 [1,3,0,8,11,9,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step273423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273425⟩, step273426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273427 : Forces 13 101 13 [1,3,0,8,0,9,6,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273428 : Forces 13 101 13 [1,3,12,8,0,9,6,10,11,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step273429 : Forces 13 101 13 [1,3,0,8,12,9,6,10,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step273430 : Forces 13 101 13 [1,3,0,8,0,9,6,10,11,12,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step185283 : Forces 13 101 12 [1,3,0,8,0,9,6,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step273427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273428⟩, True.intro⟩, step273429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273431 : Forces 13 101 13 [1,3,0,8,0,9,6,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step273432 : Forces 13 101 13 [1,3,12,8,0,9,6,10,0,11,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step409594 : Forces 13 101 15 [1,3,0,8,12,9,6,10,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409595 : Forces 13 101 15 [1,3,14,8,12,9,6,10,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409596 : Forces 13 101 15 [1,3,0,8,12,9,6,10,14,11,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step360276 : Forces 13 101 14 [1,3,0,8,12,9,6,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step409594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273433 : Forces 13 101 13 [1,3,0,8,12,9,6,10,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360276
  decide +kernel

theorem step273434 : Forces 13 101 13 [1,3,0,8,0,9,6,10,12,11,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step185284 : Forces 13 101 12 [1,3,0,8,0,9,6,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step273431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273432⟩, True.intro⟩, step273433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116296 : Forces 13 101 11 [1,3,0,8,0,9,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step185280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185281⟩, True.intro⟩, step185282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185283⟩, step185284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185285 : Forces 13 101 12 [1,3,0,8,0,9,6,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step185286 : Forces 13 101 12 [1,3,11,8,0,9,6,0,10,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step273435 : Forces 13 101 13 [1,3,0,8,11,9,6,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273436 : Forces 13 101 13 [1,3,12,8,11,9,6,0,10,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step273437 : Forces 13 101 13 [1,3,0,8,11,9,6,12,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273438 : Forces 13 101 13 [1,3,0,8,11,9,6,0,10,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185287 : Forces 13 101 12 [1,3,0,8,11,9,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step273435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273437⟩, True.intro⟩, step273438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273439 : Forces 13 101 13 [1,3,0,8,0,9,6,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273440 : Forces 13 101 13 [1,3,12,8,0,9,6,11,10,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step273441 : Forces 13 101 13 [1,3,0,8,12,9,6,11,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step360277 : Forces 13 101 14 [1,3,0,8,0,9,6,11,10,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step360278 : Forces 13 101 14 [1,3,13,8,0,9,6,11,10,12,2,5] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step360279 : Forces 13 101 14 [1,3,0,8,13,9,6,11,10,12,2,5] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step273442 : Forces 13 101 13 [1,3,0,8,0,9,6,11,10,12,2,5] [] Required := by
  refine splitGap ?_ step360277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360278⟩, True.intro⟩, step360279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185288 : Forces 13 101 12 [1,3,0,8,0,9,6,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step273439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273440⟩, True.intro⟩, step273441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273443 : Forces 13 101 13 [1,3,0,8,0,9,6,0,10,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step273444 : Forces 13 101 13 [1,3,12,8,0,9,6,0,10,11,2,5] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step273445 : Forces 13 101 13 [1,3,0,8,12,9,6,0,10,11,2,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step273446 : Forces 13 101 13 [1,3,0,8,0,9,6,12,10,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step185289 : Forces 13 101 12 [1,3,0,8,0,9,6,0,10,11,2,5] [] Required := by
  refine splitGap ?_ step273443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273444⟩, True.intro⟩, step273445⟩, True.intro⟩, True.intro⟩, step273446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116297 : Forces 13 101 11 [1,3,0,8,0,9,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step185285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185286⟩, True.intro⟩, step185287⟩, True.intro⟩, True.intro⟩, step185288⟩, True.intro⟩, step185289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185290 : Forces 13 101 12 [1,3,0,8,0,9,6,0,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step185291 : Forces 13 101 12 [1,3,11,8,0,9,6,0,0,10,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step360280 : Forces 13 101 14 [1,3,0,8,11,9,6,0,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step360281 : Forces 13 101 14 [1,3,13,8,11,9,6,0,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step360282 : Forces 13 101 14 [1,3,0,8,11,9,6,13,0,10,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step409597 : Forces 13 101 15 [1,3,0,8,11,9,6,0,13,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step409598 : Forces 13 101 15 [1,3,14,8,11,9,6,0,13,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409599 : Forces 13 101 15 [1,3,0,8,11,9,6,14,13,10,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step360283 : Forces 13 101 14 [1,3,0,8,11,9,6,0,13,10,2,5] [] Required := by
  refine splitGap ?_ step409597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273447 : Forces 13 101 13 [1,3,0,8,11,9,6,0,0,10,2,5] [] Required := by
  refine splitGap ?_ step360280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360282⟩, step360283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185292 : Forces 13 101 12 [1,3,0,8,11,9,6,0,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step273447
  decide +kernel

theorem step185293 : Forces 13 101 12 [1,3,0,8,0,9,6,11,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step360284 : Forces 13 101 14 [1,3,0,8,0,9,6,0,11,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step360285 : Forces 13 101 14 [1,3,13,8,0,9,6,0,11,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step360286 : Forces 13 101 14 [1,3,0,8,13,9,6,0,11,10,2,5] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step360287 : Forces 13 101 14 [1,3,0,8,0,9,6,13,11,10,2,5] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step273448 : Forces 13 101 13 [1,3,0,8,0,9,6,0,11,10,2,5] [] Required := by
  refine splitGap ?_ step360284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360285⟩, True.intro⟩, step360286⟩, True.intro⟩, True.intro⟩, step360287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185294 : Forces 13 101 12 [1,3,0,8,0,9,6,0,11,10,2,5] [] Required := by
  refine advance 9 11 ?_ step273448
  decide +kernel

theorem step116298 : Forces 13 101 11 [1,3,0,8,0,9,6,0,0,10,2,5] [] Required := by
  refine splitGap ?_ step185290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185291⟩, True.intro⟩, step185292⟩, True.intro⟩, True.intro⟩, step185293⟩, step185294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62855 : Forces 13 101 10 [1,3,0,8,0,9,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116294⟩, True.intro⟩, step116295⟩, True.intro⟩, True.intro⟩, step116296⟩, step116297⟩, step116298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116299 : Forces 13 101 11 [1,3,0,8,0,0,6,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step116300 : Forces 13 101 11 [1,3,10,8,0,0,6,9,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step185295 : Forces 13 101 12 [1,3,0,8,10,0,6,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step185296 : Forces 13 101 12 [1,3,11,8,10,0,6,9,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step273449 : Forces 13 101 13 [1,3,0,8,10,11,6,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273450 : Forces 13 101 13 [1,3,12,8,10,11,6,9,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step273451 : Forces 13 101 13 [1,3,0,8,10,11,6,9,12,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step360288 : Forces 13 101 14 [1,3,0,8,10,11,6,9,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step360289 : Forces 13 101 14 [1,3,13,8,10,11,6,9,0,12,2,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step360290 : Forces 13 101 14 [1,3,0,8,10,11,6,9,13,12,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step273452 : Forces 13 101 13 [1,3,0,8,10,11,6,9,0,12,2,5] [] Required := by
  refine splitGap ?_ step360288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185297 : Forces 13 101 12 [1,3,0,8,10,11,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step273449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273451⟩, step273452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273453 : Forces 13 101 13 [1,3,0,8,10,0,6,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step273454 : Forces 13 101 13 [1,3,12,8,10,0,6,9,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step273455 : Forces 13 101 13 [1,3,0,8,10,12,6,9,11,0,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step273456 : Forces 13 101 13 [1,3,0,8,10,0,6,9,11,12,2,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step185298 : Forces 13 101 12 [1,3,0,8,10,0,6,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step273453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273454⟩, True.intro⟩, True.intro⟩, step273455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185299 : Forces 13 101 12 [1,3,0,8,10,0,6,9,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116301 : Forces 13 101 11 [1,3,0,8,10,0,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step185295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185296⟩, True.intro⟩, True.intro⟩, step185297⟩, True.intro⟩, True.intro⟩, step185298⟩, step185299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185300 : Forces 13 101 12 [1,3,0,8,0,10,6,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step185301 : Forces 13 101 12 [1,3,11,8,0,10,6,9,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step273457 : Forces 13 101 13 [1,3,0,8,11,10,6,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273458 : Forces 13 101 13 [1,3,12,8,11,10,6,9,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step273459 : Forces 13 101 13 [1,3,0,8,11,10,6,9,12,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step273460 : Forces 13 101 13 [1,3,0,8,11,10,6,9,0,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185302 : Forces 13 101 12 [1,3,0,8,11,10,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step273457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273459⟩, step273460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273461 : Forces 13 101 13 [1,3,0,8,0,10,6,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273462 : Forces 13 101 13 [1,3,12,8,0,10,6,9,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step273463 : Forces 13 101 13 [1,3,0,8,12,10,6,9,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step273464 : Forces 13 101 13 [1,3,0,8,0,10,6,9,11,12,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step185303 : Forces 13 101 12 [1,3,0,8,0,10,6,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step273461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273462⟩, True.intro⟩, step273463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273465 : Forces 13 101 13 [1,3,0,8,0,10,6,9,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step273466 : Forces 13 101 13 [1,3,12,8,0,10,6,9,0,11,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step409600 : Forces 13 101 15 [1,3,0,8,12,10,6,9,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409601 : Forces 13 101 15 [1,3,14,8,12,10,6,9,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409602 : Forces 13 101 15 [1,3,0,8,12,10,6,9,14,11,2,5] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step360291 : Forces 13 101 14 [1,3,0,8,12,10,6,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step409600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273467 : Forces 13 101 13 [1,3,0,8,12,10,6,9,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360291
  decide +kernel

theorem step273468 : Forces 13 101 13 [1,3,0,8,0,10,6,9,12,11,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step185304 : Forces 13 101 12 [1,3,0,8,0,10,6,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step273465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273466⟩, True.intro⟩, step273467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116302 : Forces 13 101 11 [1,3,0,8,0,10,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step185300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185301⟩, True.intro⟩, step185302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185303⟩, step185304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185305 : Forces 13 101 12 [1,3,0,8,0,0,6,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step185306 : Forces 13 101 12 [1,3,11,8,0,0,6,9,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step185307 : Forces 13 101 12 [1,3,0,8,11,0,6,9,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step273469 : Forces 13 101 13 [1,3,0,8,0,11,6,9,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273470 : Forces 13 101 13 [1,3,12,8,0,11,6,9,10,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step360292 : Forces 13 101 14 [1,3,0,8,12,11,6,9,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360293 : Forces 13 101 14 [1,3,13,8,12,11,6,9,10,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step360294 : Forces 13 101 14 [1,3,0,8,12,11,6,9,10,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step273471 : Forces 13 101 13 [1,3,0,8,12,11,6,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step360292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273472 : Forces 13 101 13 [1,3,0,8,0,11,6,9,10,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185308 : Forces 13 101 12 [1,3,0,8,0,11,6,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step273469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273470⟩, True.intro⟩, step273471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185309 : Forces 13 101 12 [1,3,0,8,0,0,6,9,10,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step116303 : Forces 13 101 11 [1,3,0,8,0,0,6,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step185305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185306⟩, True.intro⟩, step185307⟩, step185308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185310 : Forces 13 101 12 [1,3,0,8,0,0,6,9,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step185311 : Forces 13 101 12 [1,3,11,8,0,0,6,9,0,10,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step360295 : Forces 13 101 14 [1,3,0,8,11,0,6,9,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360296 : Forces 13 101 14 [1,3,13,8,11,0,6,9,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step360297 : Forces 13 101 14 [1,3,0,8,11,13,6,9,0,10,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step409603 : Forces 13 101 15 [1,3,0,8,11,0,6,9,13,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step409604 : Forces 13 101 15 [1,3,14,8,11,0,6,9,13,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409605 : Forces 13 101 15 [1,3,0,8,11,14,6,9,13,10,2,5] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step360298 : Forces 13 101 14 [1,3,0,8,11,0,6,9,13,10,2,5] [] Required := by
  refine splitGap ?_ step409603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409604⟩, True.intro⟩, True.intro⟩, step409605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273473 : Forces 13 101 13 [1,3,0,8,11,0,6,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step360295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360296⟩, True.intro⟩, True.intro⟩, step360297⟩, True.intro⟩, True.intro⟩, step360298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185312 : Forces 13 101 12 [1,3,0,8,11,0,6,9,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step273473
  decide +kernel

theorem step185313 : Forces 13 101 12 [1,3,0,8,0,11,6,9,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step185314 : Forces 13 101 12 [1,3,0,8,0,0,6,9,11,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step116304 : Forces 13 101 11 [1,3,0,8,0,0,6,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step185310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185311⟩, True.intro⟩, step185312⟩, step185313⟩, True.intro⟩, True.intro⟩, step185314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62856 : Forces 13 101 10 [1,3,0,8,0,0,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step116299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116300⟩, True.intro⟩, step116301⟩, step116302⟩, True.intro⟩, True.intro⟩, step116303⟩, step116304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116305 : Forces 13 101 11 [1,3,0,8,0,0,6,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step116306 : Forces 13 101 11 [1,3,10,8,0,0,6,0,9,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step185315 : Forces 13 101 12 [1,3,0,8,10,0,6,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step185316 : Forces 13 101 12 [1,3,11,8,10,0,6,0,9,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(833,p 0x4a10)] ?_
  decide +kernel

theorem step273474 : Forces 13 101 13 [1,3,0,8,10,11,6,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273475 : Forces 13 101 13 [1,3,12,8,10,11,6,0,9,0,2,5] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step273476 : Forces 13 101 13 [1,3,0,8,10,11,6,12,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step273477 : Forces 13 101 13 [1,3,0,8,10,11,6,0,9,12,2,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step185317 : Forces 13 101 12 [1,3,0,8,10,11,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step273474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273476⟩, True.intro⟩, step273477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273478 : Forces 13 101 13 [1,3,0,8,10,0,6,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step273479 : Forces 13 101 13 [1,3,12,8,10,0,6,11,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step273480 : Forces 13 101 13 [1,3,0,8,10,12,6,11,9,0,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step273481 : Forces 13 101 13 [1,3,0,8,10,0,6,11,9,12,2,5] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step185318 : Forces 13 101 12 [1,3,0,8,10,0,6,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step273478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273479⟩, True.intro⟩, True.intro⟩, step273480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185319 : Forces 13 101 12 [1,3,0,8,10,0,6,0,9,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116307 : Forces 13 101 11 [1,3,0,8,10,0,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step185315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185316⟩, True.intro⟩, True.intro⟩, step185317⟩, True.intro⟩, step185318⟩, True.intro⟩, step185319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185320 : Forces 13 101 12 [1,3,0,8,0,10,6,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step185321 : Forces 13 101 12 [1,3,11,8,0,10,6,0,9,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x325a924c941c420c3c62902946),(1,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step273482 : Forces 13 101 13 [1,3,0,8,11,10,6,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273483 : Forces 13 101 13 [1,3,12,8,11,10,6,0,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step273484 : Forces 13 101 13 [1,3,0,8,11,10,6,12,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step273485 : Forces 13 101 13 [1,3,0,8,11,10,6,0,9,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185322 : Forces 13 101 12 [1,3,0,8,11,10,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step273482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273484⟩, True.intro⟩, step273485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273486 : Forces 13 101 13 [1,3,0,8,0,10,6,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273487 : Forces 13 101 13 [1,3,12,8,0,10,6,11,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step273488 : Forces 13 101 13 [1,3,0,8,12,10,6,11,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step273489 : Forces 13 101 13 [1,3,0,8,0,10,6,11,9,12,2,5] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step185323 : Forces 13 101 12 [1,3,0,8,0,10,6,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step273486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273487⟩, True.intro⟩, step273488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273490 : Forces 13 101 13 [1,3,0,8,0,10,6,0,9,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step273491 : Forces 13 101 13 [1,3,12,8,0,10,6,0,9,11,2,5] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step273492 : Forces 13 101 13 [1,3,0,8,12,10,6,0,9,11,2,5] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step273493 : Forces 13 101 13 [1,3,0,8,0,10,6,12,9,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step185324 : Forces 13 101 12 [1,3,0,8,0,10,6,0,9,11,2,5] [] Required := by
  refine splitGap ?_ step273490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273491⟩, True.intro⟩, step273492⟩, True.intro⟩, True.intro⟩, step273493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116308 : Forces 13 101 11 [1,3,0,8,0,10,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step185320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185321⟩, True.intro⟩, step185322⟩, True.intro⟩, True.intro⟩, step185323⟩, True.intro⟩, step185324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185325 : Forces 13 101 12 [1,3,0,8,0,0,6,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step185326 : Forces 13 101 12 [1,3,11,8,0,0,6,10,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step185327 : Forces 13 101 12 [1,3,0,8,11,0,6,10,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step273494 : Forces 13 101 13 [1,3,0,8,0,11,6,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273495 : Forces 13 101 13 [1,3,12,8,0,11,6,10,9,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step360299 : Forces 13 101 14 [1,3,0,8,12,11,6,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360300 : Forces 13 101 14 [1,3,13,8,12,11,6,10,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step360301 : Forces 13 101 14 [1,3,0,8,12,11,6,10,9,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step273496 : Forces 13 101 13 [1,3,0,8,12,11,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step360299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273497 : Forces 13 101 13 [1,3,0,8,0,11,6,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185328 : Forces 13 101 12 [1,3,0,8,0,11,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step273494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273495⟩, True.intro⟩, step273496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185329 : Forces 13 101 12 [1,3,0,8,0,0,6,10,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step116309 : Forces 13 101 11 [1,3,0,8,0,0,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step185325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185326⟩, True.intro⟩, step185327⟩, step185328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185330 : Forces 13 101 12 [1,3,0,8,0,0,6,0,9,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step185331 : Forces 13 101 12 [1,3,11,8,0,0,6,0,9,10,2,5] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step185332 : Forces 13 101 12 [1,3,0,8,11,0,6,0,9,10,2,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step185333 : Forces 13 101 12 [1,3,0,8,0,11,6,0,9,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step185334 : Forces 13 101 12 [1,3,0,8,0,0,6,11,9,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step116310 : Forces 13 101 11 [1,3,0,8,0,0,6,0,9,10,2,5] [] Required := by
  refine splitGap ?_ step185330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185331⟩, True.intro⟩, step185332⟩, step185333⟩, True.intro⟩, step185334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62857 : Forces 13 101 10 [1,3,0,8,0,0,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step116305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116306⟩, True.intro⟩, step116307⟩, step116308⟩, True.intro⟩, step116309⟩, True.intro⟩, step116310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116311 : Forces 13 101 11 [1,3,0,8,0,0,6,0,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step116312 : Forces 13 101 11 [1,3,10,8,0,0,6,0,0,9,2,5] [] Required := by
  refine priced 3 [(1,p 0x134c841c79a2948)] ?_
  decide +kernel

theorem step273498 : Forces 13 101 13 [1,3,0,8,10,0,6,0,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step273499 : Forces 13 101 13 [1,3,12,8,10,0,6,0,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step273500 : Forces 13 101 13 [1,3,0,8,10,12,6,0,0,9,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step273501 : Forces 13 101 13 [1,3,0,8,10,0,6,12,0,9,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step360302 : Forces 13 101 14 [1,3,0,8,10,0,6,0,12,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step360303 : Forces 13 101 14 [1,3,13,8,10,0,6,0,12,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step360304 : Forces 13 101 14 [1,3,0,8,10,13,6,0,12,9,2,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step409606 : Forces 13 101 15 [1,3,0,8,10,0,6,13,12,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step409607 : Forces 13 101 15 [1,3,14,8,10,0,6,13,12,9,2,5] [] Required := by
  refine collision 0 5 7 11 36 ?_
  decide +kernel

theorem step434614 : Forces 13 101 16 [1,3,0,8,10,14,6,13,12,9,2,5] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step434615 : Forces 13 101 16 [1,3,15,8,10,14,6,13,12,9,2,5] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step409608 : Forces 13 101 15 [1,3,0,8,10,14,6,13,12,9,2,5] [] Required := by
  refine splitGap ?_ step434614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360305 : Forces 13 101 14 [1,3,0,8,10,0,6,13,12,9,2,5] [] Required := by
  refine splitGap ?_ step409606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409607⟩, True.intro⟩, True.intro⟩, step409608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273502 : Forces 13 101 13 [1,3,0,8,10,0,6,0,12,9,2,5] [] Required := by
  refine splitGap ?_ step360302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360303⟩, True.intro⟩, True.intro⟩, step360304⟩, True.intro⟩, step360305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185335 : Forces 13 101 12 [1,3,0,8,10,0,6,0,0,9,2,5] [] Required := by
  refine splitGap ?_ step273498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273499⟩, True.intro⟩, True.intro⟩, step273500⟩, True.intro⟩, step273501⟩, step273502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116313 : Forces 13 101 11 [1,3,0,8,10,0,6,0,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step185335
  decide +kernel

theorem step116314 : Forces 13 101 11 [1,3,0,8,0,10,6,0,0,9,2,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step116315 : Forces 13 101 11 [1,3,0,8,0,0,6,10,0,9,2,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step273503 : Forces 13 101 13 [1,3,0,8,0,0,6,0,10,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step273504 : Forces 13 101 13 [1,3,12,8,0,0,6,0,10,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step360306 : Forces 13 101 14 [1,3,0,8,12,0,6,0,10,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step360307 : Forces 13 101 14 [1,3,13,8,12,0,6,0,10,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step360308 : Forces 13 101 14 [1,3,0,8,12,13,6,0,10,9,2,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step360309 : Forces 13 101 14 [1,3,0,8,12,0,6,13,10,9,2,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step273505 : Forces 13 101 13 [1,3,0,8,12,0,6,0,10,9,2,5] [] Required := by
  refine splitGap ?_ step360306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360307⟩, True.intro⟩, True.intro⟩, step360308⟩, True.intro⟩, step360309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273506 : Forces 13 101 13 [1,3,0,8,0,12,6,0,10,9,2,5] [] Required := by
  refine priced 10002 [(833,p 0x2e4a0e21061e314824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step273507 : Forces 13 101 13 [1,3,0,8,0,0,6,12,10,9,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step185336 : Forces 13 101 12 [1,3,0,8,0,0,6,0,10,9,2,5] [] Required := by
  refine splitGap ?_ step273503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273504⟩, True.intro⟩, step273505⟩, step273506⟩, True.intro⟩, step273507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116316 : Forces 13 101 11 [1,3,0,8,0,0,6,0,10,9,2,5] [] Required := by
  refine advance 9 11 ?_ step185336
  decide +kernel

theorem step62858 : Forces 13 101 10 [1,3,0,8,0,0,6,0,0,9,2,5] [] Required := by
  refine splitGap ?_ step116311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116312⟩, True.intro⟩, step116313⟩, step116314⟩, True.intro⟩, step116315⟩, step116316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29518 : Forces 13 101 9 [1,3,0,8,0,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step62852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62853⟩, True.intro⟩, step62854⟩, step62855⟩, True.intro⟩, step62856⟩, step62857⟩, step62858⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
