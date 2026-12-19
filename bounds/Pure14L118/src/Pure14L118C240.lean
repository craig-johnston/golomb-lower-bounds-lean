import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28327 : Forces 14 118 11 [1,3,0,0,0,5,9,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step28328 : Forces 14 118 11 [1,3,10,0,0,5,9,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step52323 : Forces 14 118 12 [1,3,0,10,0,5,9,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step52324 : Forces 14 118 12 [1,3,11,10,0,5,9,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step91398 : Forces 14 118 13 [1,3,0,10,11,5,9,0,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step91399 : Forces 14 118 13 [1,3,12,10,11,5,9,0,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step91400 : Forces 14 118 13 [1,3,0,10,11,5,9,12,0,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step135233 : Forces 14 118 14 [1,3,0,10,11,5,9,0,12,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step135234 : Forces 14 118 14 [1,3,13,10,11,5,9,0,12,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step135235 : Forces 14 118 14 [1,3,0,10,11,5,9,13,12,7,0,6,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step135236 : Forces 14 118 14 [1,3,0,10,11,5,9,0,12,7,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step91401 : Forces 14 118 13 [1,3,0,10,11,5,9,0,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step135233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135235⟩, True.intro⟩, True.intro⟩, step135236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91402 : Forces 14 118 13 [1,3,0,10,11,5,9,0,0,7,12,6,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step52325 : Forces 14 118 12 [1,3,0,10,11,5,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91400⟩, step91401⟩, True.intro⟩, step91402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91403 : Forces 14 118 13 [1,3,0,10,0,5,9,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step91404 : Forces 14 118 13 [1,3,12,10,0,5,9,11,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step91405 : Forces 14 118 13 [1,3,0,10,12,5,9,11,0,7,0,6,2] [] Required := by
  refine priced 9997 [(333,p 0xd9ab51b2d2814938a4984a4a34618830c2),(667,p 0x366ad45ca4a04a4e24418820c2),(333,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step135237 : Forces 14 118 14 [1,3,0,10,0,5,9,11,12,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135238 : Forces 14 118 14 [1,3,13,10,0,5,9,11,12,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step135239 : Forces 14 118 14 [1,3,0,10,13,5,9,11,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step135240 : Forces 14 118 14 [1,3,0,10,0,5,9,11,12,7,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step91406 : Forces 14 118 13 [1,3,0,10,0,5,9,11,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step135237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135238⟩, True.intro⟩, step135239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91407 : Forces 14 118 13 [1,3,0,10,0,5,9,11,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step52326 : Forces 14 118 12 [1,3,0,10,0,5,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91404⟩, True.intro⟩, step91405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91406⟩, True.intro⟩, step91407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91408 : Forces 14 118 13 [1,3,0,10,0,5,9,0,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step135241 : Forces 14 118 14 [1,3,12,10,0,5,9,0,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step135242 : Forces 14 118 14 [1,3,12,10,13,5,9,0,11,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step135243 : Forces 14 118 14 [1,3,12,10,0,5,9,13,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step135244 : Forces 14 118 14 [1,3,12,10,0,5,9,0,11,7,13,6,2] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step91409 : Forces 14 118 13 [1,3,12,10,0,5,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step135241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135242⟩, True.intro⟩, True.intro⟩, step135243⟩, True.intro⟩, True.intro⟩, step135244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135245 : Forces 14 118 14 [1,3,0,10,12,5,9,0,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step135246 : Forces 14 118 14 [1,3,13,10,12,5,9,0,11,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step135247 : Forces 14 118 14 [1,3,0,10,12,5,9,13,11,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step135248 : Forces 14 118 14 [1,3,0,10,12,5,9,0,11,7,13,6,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step91410 : Forces 14 118 13 [1,3,0,10,12,5,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step135245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135247⟩, True.intro⟩, True.intro⟩, step135248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135249 : Forces 14 118 14 [1,3,0,10,0,5,9,12,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135250 : Forces 14 118 14 [1,3,13,10,0,5,9,12,11,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step135251 : Forces 14 118 14 [1,3,0,10,13,5,9,12,11,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step135252 : Forces 14 118 14 [1,3,0,10,0,5,9,12,11,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step91411 : Forces 14 118 13 [1,3,0,10,0,5,9,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step135249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135250⟩, True.intro⟩, step135251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91412 : Forces 14 118 13 [1,3,0,10,0,5,9,0,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52327 : Forces 14 118 12 [1,3,0,10,0,5,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step91408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91409⟩, True.intro⟩, step91410⟩, True.intro⟩, True.intro⟩, step91411⟩, True.intro⟩, True.intro⟩, step91412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52328 : Forces 14 118 12 [1,3,0,10,0,5,9,0,0,7,11,6,2] [] Required := by
  refine priced 10002 [(333,p 0xdaa4a0e250622394824418820c2),(334,p 0xbaa4a0e250622394824418820c2),(333,p 0xbaa4a0e21061e394824418820c2),(667,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step28329 : Forces 14 118 11 [1,3,0,10,0,5,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step52323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52324⟩, True.intro⟩, step52325⟩, True.intro⟩, True.intro⟩, step52326⟩, step52327⟩, True.intro⟩, step52328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52329 : Forces 14 118 12 [1,3,0,0,10,5,9,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step52330 : Forces 14 118 12 [1,3,11,0,10,5,9,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step91413 : Forces 14 118 13 [1,3,0,11,10,5,9,0,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step91414 : Forces 14 118 13 [1,3,12,11,10,5,9,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step91415 : Forces 14 118 13 [1,3,0,11,10,5,9,12,0,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step91416 : Forces 14 118 13 [1,3,0,11,10,5,9,0,12,7,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x1b356a1ab4972907148309414420834618830c2),(4,p 0xd9ab50d5a4a948389418420a34518828c2),(3,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step91417 : Forces 14 118 13 [1,3,0,11,10,5,9,0,0,7,12,6,2] [] Required := by
  refine priced 4 [(1,p 0x154c841c420c24318818c2)] ?_
  decide +kernel

theorem step52331 : Forces 14 118 12 [1,3,0,11,10,5,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91415⟩, step91416⟩, True.intro⟩, step91417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91418 : Forces 14 118 13 [1,3,0,0,10,5,9,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step91419 : Forces 14 118 13 [1,3,12,0,10,5,9,11,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step91420 : Forces 14 118 13 [1,3,0,12,10,5,9,11,0,7,0,6,2] [] Required := by
  refine priced 9997 [(333,p 0xd9ab51b2d2814938a4984a4a34618830c2),(667,p 0x366ad45ca4a04a4e24418820c2),(333,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step135253 : Forces 14 118 14 [1,3,0,0,10,5,9,11,12,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step135254 : Forces 14 118 14 [1,3,13,0,10,5,9,11,12,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step135255 : Forces 14 118 14 [1,3,0,13,10,5,9,11,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step135256 : Forces 14 118 14 [1,3,0,0,10,5,9,11,12,7,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step91421 : Forces 14 118 13 [1,3,0,0,10,5,9,11,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step135253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135254⟩, step135255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91422 : Forces 14 118 13 [1,3,0,0,10,5,9,11,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step52332 : Forces 14 118 12 [1,3,0,0,10,5,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91419⟩, step91420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91421⟩, True.intro⟩, step91422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91423 : Forces 14 118 13 [1,3,0,0,10,5,9,0,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step91424 : Forces 14 118 13 [1,3,12,0,10,5,9,0,11,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step135257 : Forces 14 118 14 [1,3,0,12,10,5,9,0,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step135258 : Forces 14 118 14 [1,3,13,12,10,5,9,0,11,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step135259 : Forces 14 118 14 [1,3,0,12,10,5,9,13,11,7,0,6,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step135260 : Forces 14 118 14 [1,3,0,12,10,5,9,0,11,7,13,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c24418820c2)] ?_
  decide +kernel

theorem step91425 : Forces 14 118 13 [1,3,0,12,10,5,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step135257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135259⟩, True.intro⟩, True.intro⟩, step135260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135261 : Forces 14 118 14 [1,3,0,0,10,5,9,12,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step135262 : Forces 14 118 14 [1,3,13,0,10,5,9,12,11,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step135263 : Forces 14 118 14 [1,3,0,13,10,5,9,12,11,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step135264 : Forces 14 118 14 [1,3,0,0,10,5,9,12,11,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step91426 : Forces 14 118 13 [1,3,0,0,10,5,9,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step135261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135262⟩, step135263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91427 : Forces 14 118 13 [1,3,0,0,10,5,9,0,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52333 : Forces 14 118 12 [1,3,0,0,10,5,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step91423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91424⟩, step91425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91426⟩, True.intro⟩, True.intro⟩, step91427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52334 : Forces 14 118 12 [1,3,0,0,10,5,9,0,0,7,11,6,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step28330 : Forces 14 118 11 [1,3,0,0,10,5,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step52329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52330⟩, step52331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52332⟩, step52333⟩, True.intro⟩, step52334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52335 : Forces 14 118 12 [1,3,0,0,0,5,9,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step52336 : Forces 14 118 12 [1,3,11,0,0,5,9,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step91428 : Forces 14 118 13 [1,3,0,11,0,5,9,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step135265 : Forces 14 118 14 [1,3,12,11,0,5,9,10,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step135266 : Forces 14 118 14 [1,3,12,11,13,5,9,10,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step135267 : Forces 14 118 14 [1,3,12,11,0,5,9,10,13,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step135268 : Forces 14 118 14 [1,3,12,11,0,5,9,10,0,7,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step91429 : Forces 14 118 13 [1,3,12,11,0,5,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step135265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135267⟩, True.intro⟩, step135268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91430 : Forces 14 118 13 [1,3,0,11,12,5,9,10,0,7,0,6,2] [] Required := by
  refine priced 9997 [(333,p 0xd9ab51b2d2814938a4984a4a34618830c2),(667,p 0x366ad45ca4a04a4e24418820c2),(333,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step91431 : Forces 14 118 13 [1,3,0,11,0,5,9,10,12,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step91432 : Forces 14 118 13 [1,3,0,11,0,5,9,10,0,7,12,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step52337 : Forces 14 118 12 [1,3,0,11,0,5,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91429⟩, True.intro⟩, step91430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91431⟩, True.intro⟩, step91432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91433 : Forces 14 118 13 [1,3,0,0,11,5,9,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step91434 : Forces 14 118 13 [1,3,12,0,11,5,9,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step91435 : Forces 14 118 13 [1,3,0,12,11,5,9,10,0,7,0,6,2] [] Required := by
  refine priced 9997 [(333,p 0xd9ab51b2d2814938a4984a4a34618830c2),(667,p 0x366ad45ca4a04a4e24418820c2),(333,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step91436 : Forces 14 118 13 [1,3,0,0,11,5,9,10,12,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step91437 : Forces 14 118 13 [1,3,0,0,11,5,9,10,0,7,12,6,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step52338 : Forces 14 118 12 [1,3,0,0,11,5,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step91433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91434⟩, step91435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91436⟩, True.intro⟩, step91437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91438 : Forces 14 118 13 [1,3,0,0,0,5,9,10,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step135269 : Forces 14 118 14 [1,3,12,0,0,5,9,10,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step135270 : Forces 14 118 14 [1,3,12,13,0,5,9,10,11,7,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step135271 : Forces 14 118 14 [1,3,12,0,13,5,9,10,11,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step135272 : Forces 14 118 14 [1,3,12,0,0,5,9,10,11,7,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step91439 : Forces 14 118 13 [1,3,12,0,0,5,9,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step135269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135270⟩, step135271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91440 : Forces 14 118 13 [1,3,0,12,0,5,9,10,11,7,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a86ad22d6826394834618830c2),(833,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step91441 : Forces 14 118 13 [1,3,0,0,12,5,9,10,11,7,0,6,2] [] Required := by
  refine priced 9999 [(476,p 0x6cd5a86ad2356816b39134618830c2),(476,p 0x1b356a16b48d24418820c2),(477,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step91442 : Forces 14 118 13 [1,3,0,0,0,5,9,10,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52339 : Forces 14 118 12 [1,3,0,0,0,5,9,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step91438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91439⟩, step91440⟩, step91441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52340 : Forces 14 118 12 [1,3,0,0,0,5,9,10,0,7,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step28331 : Forces 14 118 11 [1,3,0,0,0,5,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step52335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52336⟩, step52337⟩, step52338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52339⟩, True.intro⟩, step52340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52341 : Forces 14 118 12 [1,3,0,0,0,5,9,0,10,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step52342 : Forces 14 118 12 [1,3,11,0,0,5,9,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step91443 : Forces 14 118 13 [1,3,0,11,0,5,9,0,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step135273 : Forces 14 118 14 [1,3,12,11,0,5,9,0,10,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step135274 : Forces 14 118 14 [1,3,12,11,13,5,9,0,10,7,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step135275 : Forces 14 118 14 [1,3,12,11,0,5,9,13,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step135276 : Forces 14 118 14 [1,3,12,11,0,5,9,0,10,7,13,6,2] [] Required := by
  refine collision 1 4 9 12 26 ?_
  decide +kernel

theorem step91444 : Forces 14 118 13 [1,3,12,11,0,5,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step135273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135274⟩, True.intro⟩, True.intro⟩, step135275⟩, True.intro⟩, True.intro⟩, step135276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91445 : Forces 14 118 13 [1,3,0,11,12,5,9,0,10,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step135277 : Forces 14 118 14 [1,3,0,11,0,5,9,12,10,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135278 : Forces 14 118 14 [1,3,13,11,0,5,9,12,10,7,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step135279 : Forces 14 118 14 [1,3,0,11,13,5,9,12,10,7,0,6,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step135280 : Forces 14 118 14 [1,3,0,11,0,5,9,12,10,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step91446 : Forces 14 118 13 [1,3,0,11,0,5,9,12,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step135277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135278⟩, True.intro⟩, step135279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91447 : Forces 14 118 13 [1,3,0,11,0,5,9,0,10,7,12,6,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step52343 : Forces 14 118 12 [1,3,0,11,0,5,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step91443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91444⟩, True.intro⟩, step91445⟩, True.intro⟩, True.intro⟩, step91446⟩, True.intro⟩, True.intro⟩, step91447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91448 : Forces 14 118 13 [1,3,0,0,11,5,9,0,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step91449 : Forces 14 118 13 [1,3,12,0,11,5,9,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step135281 : Forces 14 118 14 [1,3,0,12,11,5,9,0,10,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step135282 : Forces 14 118 14 [1,3,13,12,11,5,9,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step135283 : Forces 14 118 14 [1,3,0,12,11,5,9,13,10,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step135284 : Forces 14 118 14 [1,3,0,12,11,5,9,0,10,7,13,6,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step91450 : Forces 14 118 13 [1,3,0,12,11,5,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step135281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135283⟩, True.intro⟩, True.intro⟩, step135284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91451 : Forces 14 118 13 [1,3,0,0,11,5,9,12,10,7,0,6,2] [] Required := by
  refine priced 10000 [(886,p 0x366ad4356916b40f34518828c2),(253,p 0xd96b5091c318818c2),(127,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step91452 : Forces 14 118 13 [1,3,0,0,11,5,9,0,10,7,12,6,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step52344 : Forces 14 118 12 [1,3,0,0,11,5,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step91448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91449⟩, step91450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91451⟩, True.intro⟩, True.intro⟩, step91452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91453 : Forces 14 118 13 [1,3,0,0,0,5,9,11,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step91454 : Forces 14 118 13 [1,3,12,0,0,5,9,11,10,7,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d691e68841842082102),(1,p 0x2d6b1a2108),(1,p 0x162108)] ?_
  decide +kernel

theorem step91455 : Forces 14 118 13 [1,3,0,12,0,5,9,11,10,7,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a86ad22d6826394834618830c2),(833,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step91456 : Forces 14 118 13 [1,3,0,0,12,5,9,11,10,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step91457 : Forces 14 118 13 [1,3,0,0,0,5,9,11,10,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step52345 : Forces 14 118 12 [1,3,0,0,0,5,9,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step91453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91454⟩, step91455⟩, step91456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52346 : Forces 14 118 12 [1,3,0,0,0,5,9,0,10,7,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28332 : Forces 14 118 11 [1,3,0,0,0,5,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step52341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52342⟩, step52343⟩, step52344⟩, True.intro⟩, True.intro⟩, step52345⟩, True.intro⟩, True.intro⟩, step52346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28333 : Forces 14 118 11 [1,3,0,0,0,5,9,0,0,7,10,6,2] [] Required := by
  refine priced 10001 [(244,p 0x1b5ca41c520c44f24418820c2),(244,p 0x1754941c420c3cd24418820c2),(894,p 0x174c841c420c3cd24418820c2),(244,p 0x174c841c420c3cd1c318818c2),(81,p 0x154c841c420c3cd1c318818c2),(244,p 0x154c841c420c3cb1c318818c2),(82,p 0x4a52)] ?_
  decide +kernel

theorem step14956 : Forces 14 118 10 [1,3,0,0,0,5,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step28327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28328⟩, step28329⟩, step28330⟩, True.intro⟩, True.intro⟩, step28331⟩, step28332⟩, True.intro⟩, step28333⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
