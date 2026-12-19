import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24258 : Forces 13 101 9 [1,2,0,6,0,0,7,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step24259 : Forces 13 101 9 [1,2,8,6,0,0,7,0,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step24260 : Forces 13 101 9 [1,2,0,6,8,0,7,0,0,5,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8cae520e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step54384 : Forces 13 101 10 [1,2,0,6,0,8,7,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step54385 : Forces 13 101 10 [1,2,9,6,0,8,7,0,0,5,0,4] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step54386 : Forces 13 101 10 [1,2,0,6,9,8,7,0,0,5,0,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step105313 : Forces 13 101 11 [1,2,0,6,0,8,7,9,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105314 : Forces 13 101 11 [1,2,10,6,0,8,7,9,0,5,0,4] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step105315 : Forces 13 101 11 [1,2,0,6,10,8,7,9,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step105316 : Forces 13 101 11 [1,2,0,6,0,8,7,9,10,5,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step105317 : Forces 13 101 11 [1,2,0,6,0,8,7,9,0,5,10,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step54387 : Forces 13 101 10 [1,2,0,6,0,8,7,9,0,5,0,4] [] Required := by
  refine splitGap ?_ step105313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105314⟩, True.intro⟩, step105315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105316⟩, True.intro⟩, step105317⟩, True.intro⟩
  decide +kernel

theorem step54388 : Forces 13 101 10 [1,2,0,6,0,8,7,0,9,5,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step105318 : Forces 13 101 11 [1,2,0,6,0,8,7,0,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step105319 : Forces 13 101 11 [1,2,10,6,0,8,7,0,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step105320 : Forces 13 101 11 [1,2,0,6,10,8,7,0,0,5,9,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step170947 : Forces 13 101 12 [1,2,0,6,0,8,7,10,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step170948 : Forces 13 101 12 [1,2,11,6,0,8,7,10,0,5,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step170949 : Forces 13 101 12 [1,2,0,6,11,8,7,10,0,5,9,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step170950 : Forces 13 101 12 [1,2,0,6,0,8,7,10,11,5,9,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step105321 : Forces 13 101 11 [1,2,0,6,0,8,7,10,0,5,9,4] [] Required := by
  refine splitGap ?_ step170947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170948⟩, True.intro⟩, step170949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105322 : Forces 13 101 11 [1,2,0,6,0,8,7,0,10,5,9,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step54389 : Forces 13 101 10 [1,2,0,6,0,8,7,0,0,5,9,4] [] Required := by
  refine splitGap ?_ step105318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105319⟩, True.intro⟩, step105320⟩, True.intro⟩, True.intro⟩, step105321⟩, step105322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24261 : Forces 13 101 9 [1,2,0,6,0,8,7,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54385⟩, True.intro⟩, step54386⟩, True.intro⟩, True.intro⟩, step54387⟩, step54388⟩, True.intro⟩, step54389⟩, True.intro⟩
  decide +kernel

theorem step54390 : Forces 13 101 10 [1,2,0,6,0,0,7,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step54391 : Forces 13 101 10 [1,2,9,6,0,0,7,8,0,5,0,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step54392 : Forces 13 101 10 [1,2,0,6,9,0,7,8,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step105323 : Forces 13 101 11 [1,2,0,6,0,9,7,8,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105324 : Forces 13 101 11 [1,2,10,6,0,9,7,8,0,5,0,4] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step105325 : Forces 13 101 11 [1,2,0,6,10,9,7,8,0,5,0,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step105326 : Forces 13 101 11 [1,2,0,6,0,9,7,8,10,5,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step105327 : Forces 13 101 11 [1,2,0,6,0,9,7,8,0,5,10,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step54393 : Forces 13 101 10 [1,2,0,6,0,9,7,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step105323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105324⟩, True.intro⟩, step105325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105326⟩, True.intro⟩, step105327⟩, True.intro⟩
  decide +kernel

theorem step54394 : Forces 13 101 10 [1,2,0,6,0,0,7,8,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step105328 : Forces 13 101 11 [1,2,0,6,0,0,7,8,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step105329 : Forces 13 101 11 [1,2,10,6,0,0,7,8,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step170951 : Forces 13 101 12 [1,2,0,6,10,0,7,8,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170952 : Forces 13 101 12 [1,2,11,6,10,0,7,8,0,5,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step170953 : Forces 13 101 12 [1,2,0,6,10,11,7,8,0,5,9,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step170954 : Forces 13 101 12 [1,2,0,6,10,0,7,8,11,5,9,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step105330 : Forces 13 101 11 [1,2,0,6,10,0,7,8,0,5,9,4] [] Required := by
  refine splitGap ?_ step170951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170952⟩, True.intro⟩, True.intro⟩, step170953⟩, True.intro⟩, True.intro⟩, step170954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170955 : Forces 13 101 12 [1,2,0,6,0,10,7,8,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step170956 : Forces 13 101 12 [1,2,11,6,0,10,7,8,0,5,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step170957 : Forces 13 101 12 [1,2,0,6,11,10,7,8,0,5,9,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step170958 : Forces 13 101 12 [1,2,0,6,0,10,7,8,11,5,9,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step105331 : Forces 13 101 11 [1,2,0,6,0,10,7,8,0,5,9,4] [] Required := by
  refine splitGap ?_ step170955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170956⟩, True.intro⟩, step170957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105332 : Forces 13 101 11 [1,2,0,6,0,0,7,8,10,5,9,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step54395 : Forces 13 101 10 [1,2,0,6,0,0,7,8,0,5,9,4] [] Required := by
  refine splitGap ?_ step105328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105329⟩, True.intro⟩, step105330⟩, step105331⟩, True.intro⟩, True.intro⟩, step105332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24262 : Forces 13 101 9 [1,2,0,6,0,0,7,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step54390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54391⟩, True.intro⟩, step54392⟩, step54393⟩, True.intro⟩, True.intro⟩, step54394⟩, True.intro⟩, step54395⟩, True.intro⟩
  decide +kernel

theorem step24263 : Forces 13 101 9 [1,2,0,6,0,0,7,0,8,5,0,4] [] Required := by
  refine priced 9997 [(56,p 0x64c5a862d264b41c9a239482c518828c2),(57,p 0x64c5a862d264b41c99e39482c518828c2),(395,p 0x64c5a862d254a41c89e39482c518828c2),(509,p 0x64c5a862d254a41c89e394824418820c2),(339,p 0x64c5a862d254941c89e394824418820c2),(56,p 0x64c5a862d254941c89e314824418820c2)] ?_
  decide +kernel

theorem step54396 : Forces 13 101 10 [1,2,0,6,0,0,7,0,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step54397 : Forces 13 101 10 [1,2,9,6,0,0,7,0,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step105333 : Forces 13 101 11 [1,2,0,6,9,0,7,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105334 : Forces 13 101 11 [1,2,10,6,9,0,7,0,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105335 : Forces 13 101 11 [1,2,0,6,9,10,7,0,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step105336 : Forces 13 101 11 [1,2,0,6,9,0,7,10,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step105337 : Forces 13 101 11 [1,2,0,6,9,0,7,0,10,5,8,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step54398 : Forces 13 101 10 [1,2,0,6,9,0,7,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step105333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105334⟩, True.intro⟩, True.intro⟩, step105335⟩, True.intro⟩, step105336⟩, step105337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105338 : Forces 13 101 11 [1,2,0,6,0,9,7,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step105339 : Forces 13 101 11 [1,2,10,6,0,9,7,0,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105340 : Forces 13 101 11 [1,2,0,6,10,9,7,0,0,5,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step105341 : Forces 13 101 11 [1,2,0,6,0,9,7,10,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step105342 : Forces 13 101 11 [1,2,0,6,0,9,7,0,10,5,8,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step54399 : Forces 13 101 10 [1,2,0,6,0,9,7,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step105338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105339⟩, True.intro⟩, step105340⟩, True.intro⟩, True.intro⟩, step105341⟩, step105342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105343 : Forces 13 101 11 [1,2,0,6,0,0,7,9,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step105344 : Forces 13 101 11 [1,2,10,6,0,0,7,9,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105345 : Forces 13 101 11 [1,2,0,6,10,0,7,9,0,5,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step105346 : Forces 13 101 11 [1,2,0,6,0,10,7,9,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step105347 : Forces 13 101 11 [1,2,0,6,0,0,7,9,10,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step54400 : Forces 13 101 10 [1,2,0,6,0,0,7,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step105343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105344⟩, True.intro⟩, step105345⟩, step105346⟩, True.intro⟩, True.intro⟩, step105347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54401 : Forces 13 101 10 [1,2,0,6,0,0,7,0,9,5,8,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step24264 : Forces 13 101 9 [1,2,0,6,0,0,7,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step54396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54397⟩, True.intro⟩, step54398⟩, step54399⟩, True.intro⟩, step54400⟩, step54401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10993 : Forces 13 101 8 [1,2,0,6,0,0,7,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step24258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24259⟩, True.intro⟩, step24260⟩, step24261⟩, True.intro⟩, step24262⟩, step24263⟩, True.intro⟩, step24264⟩, True.intro⟩
  decide +kernel

theorem step24265 : Forces 13 101 9 [1,2,0,6,0,0,0,7,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step24266 : Forces 13 101 9 [1,2,8,6,0,0,0,7,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step24267 : Forces 13 101 9 [1,2,0,6,8,0,0,7,0,5,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step54402 : Forces 13 101 10 [1,2,0,6,0,8,0,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54403 : Forces 13 101 10 [1,2,9,6,0,8,0,7,0,5,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step54404 : Forces 13 101 10 [1,2,0,6,9,8,0,7,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step105348 : Forces 13 101 11 [1,2,0,6,0,8,9,7,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105349 : Forces 13 101 11 [1,2,10,6,0,8,9,7,0,5,0,4] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step105350 : Forces 13 101 11 [1,2,0,6,10,8,9,7,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step105351 : Forces 13 101 11 [1,2,0,6,0,8,9,7,10,5,0,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step170959 : Forces 13 101 12 [1,2,0,6,0,8,9,7,0,5,10,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step170960 : Forces 13 101 12 [1,2,11,6,0,8,9,7,0,5,10,4] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step170961 : Forces 13 101 12 [1,2,0,6,11,8,9,7,0,5,10,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step170962 : Forces 13 101 12 [1,2,0,6,0,8,9,7,11,5,10,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step105352 : Forces 13 101 11 [1,2,0,6,0,8,9,7,0,5,10,4] [] Required := by
  refine splitGap ?_ step170959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170960⟩, True.intro⟩, step170961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54405 : Forces 13 101 10 [1,2,0,6,0,8,9,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step105348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105349⟩, True.intro⟩, step105350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105351⟩, True.intro⟩, step105352⟩, True.intro⟩
  decide +kernel

theorem step54406 : Forces 13 101 10 [1,2,0,6,0,8,0,7,9,5,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step105353 : Forces 13 101 11 [1,2,0,6,0,8,0,7,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105354 : Forces 13 101 11 [1,2,10,6,0,8,0,7,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step105355 : Forces 13 101 11 [1,2,0,6,10,8,0,7,0,5,9,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step105356 : Forces 13 101 11 [1,2,0,6,0,8,10,7,0,5,9,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step105357 : Forces 13 101 11 [1,2,0,6,0,8,0,7,10,5,9,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54407 : Forces 13 101 10 [1,2,0,6,0,8,0,7,0,5,9,4] [] Required := by
  refine splitGap ?_ step105353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105354⟩, True.intro⟩, step105355⟩, True.intro⟩, step105356⟩, True.intro⟩, step105357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24268 : Forces 13 101 9 [1,2,0,6,0,8,0,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step54402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54403⟩, True.intro⟩, step54404⟩, True.intro⟩, step54405⟩, True.intro⟩, step54406⟩, True.intro⟩, step54407⟩, True.intro⟩
  decide +kernel

theorem step54408 : Forces 13 101 10 [1,2,0,6,0,0,8,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step54409 : Forces 13 101 10 [1,2,9,6,0,0,8,7,0,5,0,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step54410 : Forces 13 101 10 [1,2,0,6,9,0,8,7,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step105358 : Forces 13 101 11 [1,2,0,6,0,9,8,7,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105359 : Forces 13 101 11 [1,2,10,6,0,9,8,7,0,5,0,4] [] Required := by
  refine priced 10003 [(50,p 0x19316a3262502d271493111ca40e51862883142),(273,p 0x19316a32625029271493111ca40e51862883142),(50,p 0x19316a326250292712931118a40c51852882942),(249,p 0x64c5a8c98940a49c4a4c4462903146),(50,p 0x3262d464c4a0524e3c52902946),(149,p 0x19316a2a4a503c52902946),(149,p 0x64c5a852523c52902946),(149,p 0x3262d429291a2948),(100,p 0xc98b50a4a4314a),(448,p 0xc98b50a4a4294a),(149,p 0xc98b5094a4294a)] ?_
  decide +kernel

theorem step105360 : Forces 13 101 11 [1,2,0,6,10,9,8,7,0,5,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step105361 : Forces 13 101 11 [1,2,0,6,0,9,8,7,10,5,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step105362 : Forces 13 101 11 [1,2,0,6,0,9,8,7,0,5,10,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step54411 : Forces 13 101 10 [1,2,0,6,0,9,8,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step105358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105359⟩, True.intro⟩, step105360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105361⟩, True.intro⟩, step105362⟩, True.intro⟩
  decide +kernel

theorem step54412 : Forces 13 101 10 [1,2,0,6,0,0,8,7,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step105363 : Forces 13 101 11 [1,2,0,6,0,0,8,7,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step105364 : Forces 13 101 11 [1,2,10,6,0,0,8,7,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step170963 : Forces 13 101 12 [1,2,0,6,10,0,8,7,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170964 : Forces 13 101 12 [1,2,11,6,10,0,8,7,0,5,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step258604 : Forces 13 101 13 [1,2,0,6,10,11,8,7,0,5,9,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step258605 : Forces 13 101 13 [1,2,12,6,10,11,8,7,0,5,9,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step258606 : Forces 13 101 13 [1,2,0,6,10,11,8,7,12,5,9,4] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step170965 : Forces 13 101 12 [1,2,0,6,10,11,8,7,0,5,9,4] [] Required := by
  refine splitGap ?_ step258604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170966 : Forces 13 101 12 [1,2,0,6,10,0,8,7,11,5,9,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step105365 : Forces 13 101 11 [1,2,0,6,10,0,8,7,0,5,9,4] [] Required := by
  refine splitGap ?_ step170963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170964⟩, True.intro⟩, True.intro⟩, step170965⟩, True.intro⟩, True.intro⟩, step170966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105366 : Forces 13 101 11 [1,2,0,6,0,10,8,7,0,5,9,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step105367 : Forces 13 101 11 [1,2,0,6,0,0,8,7,10,5,9,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step54413 : Forces 13 101 10 [1,2,0,6,0,0,8,7,0,5,9,4] [] Required := by
  refine splitGap ?_ step105363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105364⟩, True.intro⟩, step105365⟩, step105366⟩, True.intro⟩, True.intro⟩, step105367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24269 : Forces 13 101 9 [1,2,0,6,0,0,8,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step54408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54409⟩, True.intro⟩, step54410⟩, step54411⟩, True.intro⟩, True.intro⟩, step54412⟩, True.intro⟩, step54413⟩, True.intro⟩
  decide +kernel

theorem step24270 : Forces 13 101 9 [1,2,0,6,0,0,0,7,8,5,0,4] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step54414 : Forces 13 101 10 [1,2,0,6,0,0,0,7,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step54415 : Forces 13 101 10 [1,2,9,6,0,0,0,7,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step105368 : Forces 13 101 11 [1,2,0,6,9,0,0,7,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step105369 : Forces 13 101 11 [1,2,10,6,9,0,0,7,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step170967 : Forces 13 101 12 [1,2,0,6,9,10,0,7,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step170968 : Forces 13 101 12 [1,2,11,6,9,10,0,7,0,5,8,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step404875 : Forces 13 101 15 [1,2,0,6,9,10,11,7,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404876 : Forces 13 101 15 [1,2,14,6,9,10,11,7,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404877 : Forces 13 101 15 [1,2,0,6,9,10,11,7,14,5,8,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step351035 : Forces 13 101 14 [1,2,0,6,9,10,11,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step404875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258607 : Forces 13 101 13 [1,2,0,6,9,10,11,7,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step351035
  decide +kernel

theorem step170969 : Forces 13 101 12 [1,2,0,6,9,10,11,7,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step258607
  decide +kernel

theorem step170970 : Forces 13 101 12 [1,2,0,6,9,10,0,7,11,5,8,4] [] Required := by
  refine priced 9 [(1,p 0xa90730839439c82c518828c2)] ?_
  decide +kernel

theorem step105370 : Forces 13 101 11 [1,2,0,6,9,10,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step170967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170969⟩, True.intro⟩, step170970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105371 : Forces 13 101 11 [1,2,0,6,9,0,10,7,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step105372 : Forces 13 101 11 [1,2,0,6,9,0,0,7,10,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step54416 : Forces 13 101 10 [1,2,0,6,9,0,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step105368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105369⟩, True.intro⟩, True.intro⟩, step105370⟩, step105371⟩, True.intro⟩, step105372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105373 : Forces 13 101 11 [1,2,0,6,0,9,0,7,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105374 : Forces 13 101 11 [1,2,10,6,0,9,0,7,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step170971 : Forces 13 101 12 [1,2,0,6,10,9,0,7,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step170972 : Forces 13 101 12 [1,2,11,6,10,9,0,7,0,5,8,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step404878 : Forces 13 101 15 [1,2,0,6,10,9,11,7,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404879 : Forces 13 101 15 [1,2,14,6,10,9,11,7,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404880 : Forces 13 101 15 [1,2,0,6,10,9,11,7,14,5,8,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step351036 : Forces 13 101 14 [1,2,0,6,10,9,11,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step404878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258608 : Forces 13 101 13 [1,2,0,6,10,9,11,7,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step351036
  decide +kernel

theorem step170973 : Forces 13 101 12 [1,2,0,6,10,9,11,7,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step258608
  decide +kernel

theorem step170974 : Forces 13 101 12 [1,2,0,6,10,9,0,7,11,5,8,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step105375 : Forces 13 101 11 [1,2,0,6,10,9,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step170971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170973⟩, True.intro⟩, step170974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105376 : Forces 13 101 11 [1,2,0,6,0,9,10,7,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step105377 : Forces 13 101 11 [1,2,0,6,0,9,0,7,10,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step54417 : Forces 13 101 10 [1,2,0,6,0,9,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step105373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105374⟩, True.intro⟩, step105375⟩, True.intro⟩, step105376⟩, True.intro⟩, step105377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105378 : Forces 13 101 11 [1,2,0,6,0,0,9,7,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step105379 : Forces 13 101 11 [1,2,10,6,0,0,9,7,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105380 : Forces 13 101 11 [1,2,0,6,10,0,9,7,0,5,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step170975 : Forces 13 101 12 [1,2,0,6,0,10,9,7,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step170976 : Forces 13 101 12 [1,2,11,6,0,10,9,7,0,5,8,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step170977 : Forces 13 101 12 [1,2,0,6,11,10,9,7,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step170978 : Forces 13 101 12 [1,2,0,6,0,10,9,7,11,5,8,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step105381 : Forces 13 101 11 [1,2,0,6,0,10,9,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step170975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170976⟩, True.intro⟩, step170977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105382 : Forces 13 101 11 [1,2,0,6,0,0,9,7,10,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step54418 : Forces 13 101 10 [1,2,0,6,0,0,9,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step105378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105379⟩, True.intro⟩, step105380⟩, step105381⟩, True.intro⟩, True.intro⟩, step105382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54419 : Forces 13 101 10 [1,2,0,6,0,0,0,7,9,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step24271 : Forces 13 101 9 [1,2,0,6,0,0,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step54414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54415⟩, True.intro⟩, step54416⟩, step54417⟩, step54418⟩, True.intro⟩, step54419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10994 : Forces 13 101 8 [1,2,0,6,0,0,0,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step24265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24266⟩, True.intro⟩, step24267⟩, step24268⟩, step24269⟩, True.intro⟩, step24270⟩, True.intro⟩, step24271⟩, True.intro⟩
  decide +kernel

theorem step10995 : Forces 13 101 8 [1,2,0,6,0,0,0,0,7,5,0,4] [] Required := by
  refine priced 10000 [(769,p 0xc98b50c5a4caa99e39482c518828c2),(257,p 0xc98b50c5a4aa689e394824418820c2),(256,p 0xc98b50c5a49a279e314824418820c2),(256,p 0xb5ac79a294a),(513,p 0xb5ac318c)] ?_
  decide +kernel

end Pure13L101
