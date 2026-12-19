import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31672 : Forces 14 118 11 [1,3,0,6,0,0,9,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31673 : Forces 14 118 11 [1,3,10,6,0,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x6cd5a8baa520e44f18a40a51852882942),(1,p 0xd96b5154c841c79a2948),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step31674 : Forces 14 118 11 [1,3,0,6,10,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step58356 : Forces 14 118 12 [1,3,0,6,0,10,9,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step58357 : Forces 14 118 12 [1,3,11,6,0,10,9,0,0,8,0,5,2] [] Required := by
  refine priced 9 [(2,p 0x365ad455321071a2948),(1,p 0x5ad655121071a2948)] ?_
  decide +kernel

theorem step100021 : Forces 14 118 13 [1,3,0,6,11,10,9,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step100022 : Forces 14 118 13 [1,3,12,6,11,10,9,0,0,8,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step100023 : Forces 14 118 13 [1,3,0,6,11,10,9,12,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step100024 : Forces 14 118 13 [1,3,0,6,11,10,9,0,12,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step100025 : Forces 14 118 13 [1,3,0,6,11,10,9,0,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58358 : Forces 14 118 12 [1,3,0,6,11,10,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step100021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100023⟩, step100024⟩, True.intro⟩, step100025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100026 : Forces 14 118 13 [1,3,0,6,0,10,9,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step100027 : Forces 14 118 13 [1,3,12,6,0,10,9,11,0,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xd9ab517292814938f18a40a51852882942),(1,p 0x366ad454a4a04a4e3462902946)] ?_
  decide +kernel

theorem step140828 : Forces 14 118 14 [1,3,0,6,12,10,9,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140829 : Forces 14 118 14 [1,3,13,6,12,10,9,11,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step165272 : Forces 14 118 15 [1,3,0,6,12,10,9,11,13,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165273 : Forces 14 118 15 [1,3,14,6,12,10,9,11,13,8,0,5,2] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step165274 : Forces 14 118 15 [1,3,0,6,12,10,9,11,13,8,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step140830 : Forces 14 118 14 [1,3,0,6,12,10,9,11,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step165272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140831 : Forces 14 118 14 [1,3,0,6,12,10,9,11,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100028 : Forces 14 118 13 [1,3,0,6,12,10,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step140828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140830⟩, True.intro⟩, step140831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100029 : Forces 14 118 13 [1,3,0,6,0,10,9,11,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step100030 : Forces 14 118 13 [1,3,0,6,0,10,9,11,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58359 : Forces 14 118 12 [1,3,0,6,0,10,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step100026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100027⟩, True.intro⟩, step100028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100029⟩, True.intro⟩, step100030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58360 : Forces 14 118 12 [1,3,0,6,0,10,9,0,11,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step58361 : Forces 14 118 12 [1,3,0,6,0,10,9,0,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step31675 : Forces 14 118 11 [1,3,0,6,0,10,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step58356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58357⟩, True.intro⟩, step58358⟩, True.intro⟩, True.intro⟩, step58359⟩, step58360⟩, True.intro⟩, step58361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58362 : Forces 14 118 12 [1,3,0,6,0,0,9,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step58363 : Forces 14 118 12 [1,3,11,6,0,0,9,10,0,8,0,5,2] [] Required := by
  refine priced 9998 [(1111,p 0x366ad45ca4a0524e44f18a40a51852882942),(370,p 0x6cd5a8a94940a49c89a2948)] ?_
  decide +kernel

theorem step100031 : Forces 14 118 13 [1,3,0,6,11,0,9,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100032 : Forces 14 118 13 [1,3,12,6,11,0,9,10,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step140832 : Forces 14 118 14 [1,3,0,6,11,12,9,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140833 : Forces 14 118 14 [1,3,13,6,11,12,9,10,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step140834 : Forces 14 118 14 [1,3,0,6,11,12,9,10,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step140835 : Forces 14 118 14 [1,3,0,6,11,12,9,10,0,8,13,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step100033 : Forces 14 118 13 [1,3,0,6,11,12,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step140832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140834⟩, True.intro⟩, step140835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100034 : Forces 14 118 13 [1,3,0,6,11,0,9,10,12,8,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a45ad04c8314418834518828c2),(1,p 0xd9ab50d5a45ad04c831439882c518828c2),(1,p 0x6cd5a862d244831439882c518828c2)] ?_
  decide +kernel

theorem step100035 : Forces 14 118 13 [1,3,0,6,11,0,9,10,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58364 : Forces 14 118 12 [1,3,0,6,11,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step100031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100032⟩, True.intro⟩, True.intro⟩, step100033⟩, True.intro⟩, True.intro⟩, step100034⟩, True.intro⟩, step100035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100036 : Forces 14 118 13 [1,3,0,6,0,11,9,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step100037 : Forces 14 118 13 [1,3,12,6,0,11,9,10,0,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xd9ab517292814938f18a40a51852882942),(1,p 0x366ad454a4a04a4e3462902946)] ?_
  decide +kernel

theorem step140836 : Forces 14 118 14 [1,3,0,6,12,11,9,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140837 : Forces 14 118 14 [1,3,13,6,12,11,9,10,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step140838 : Forces 14 118 14 [1,3,0,6,12,11,9,10,13,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step140839 : Forces 14 118 14 [1,3,0,6,12,11,9,10,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step100038 : Forces 14 118 13 [1,3,0,6,12,11,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step140836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140838⟩, True.intro⟩, step140839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100039 : Forces 14 118 13 [1,3,0,6,0,11,9,10,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step100040 : Forces 14 118 13 [1,3,0,6,0,11,9,10,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58365 : Forces 14 118 12 [1,3,0,6,0,11,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step100036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100037⟩, True.intro⟩, step100038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100039⟩, True.intro⟩, step100040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58366 : Forces 14 118 12 [1,3,0,6,0,0,9,10,11,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step58367 : Forces 14 118 12 [1,3,0,6,0,0,9,10,0,8,11,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step31676 : Forces 14 118 11 [1,3,0,6,0,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step58362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58363⟩, True.intro⟩, step58364⟩, step58365⟩, True.intro⟩, True.intro⟩, step58366⟩, True.intro⟩, step58367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31677 : Forces 14 118 11 [1,3,0,6,0,0,9,0,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step31678 : Forces 14 118 11 [1,3,0,6,0,0,9,0,0,8,10,5,2] [] Required := by
  refine priced 40 [(1,p 0x1b54941c89e39482c518828c2),(1,p 0x1b54941c89e39482c418820c2),(4,p 0x1754941c89e314824418820c2),(2,p 0x21081a294a),(2,p 0x8420294a)] ?_
  decide +kernel

theorem step17300 : Forces 14 118 10 [1,3,0,6,0,0,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31673⟩, True.intro⟩, step31674⟩, step31675⟩, True.intro⟩, step31676⟩, step31677⟩, True.intro⟩, step31678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31679 : Forces 14 118 11 [1,3,0,6,0,0,0,9,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step31680 : Forces 14 118 11 [1,3,10,6,0,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a2a52504d13c62902946),(1,p 0x1ab59525282279a2948)] ?_
  decide +kernel

theorem step58368 : Forces 14 118 12 [1,3,0,6,10,0,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step58369 : Forces 14 118 12 [1,3,11,6,10,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step100041 : Forces 14 118 13 [1,3,0,6,10,11,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step100042 : Forces 14 118 13 [1,3,12,6,10,11,0,9,0,8,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step100043 : Forces 14 118 13 [1,3,0,6,10,11,12,9,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step100044 : Forces 14 118 13 [1,3,0,6,10,11,0,9,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step100045 : Forces 14 118 13 [1,3,0,6,10,11,0,9,0,8,12,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step58370 : Forces 14 118 12 [1,3,0,6,10,11,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step100041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100043⟩, True.intro⟩, step100044⟩, True.intro⟩, step100045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100046 : Forces 14 118 13 [1,3,0,6,10,0,11,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100047 : Forces 14 118 13 [1,3,12,6,10,0,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step140840 : Forces 14 118 14 [1,3,0,6,10,12,11,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140841 : Forces 14 118 14 [1,3,13,6,10,12,11,9,0,8,0,5,2] [] Required := by
  refine collision 1 5 5 8 32 ?_
  decide +kernel

theorem step140842 : Forces 14 118 14 [1,3,0,6,10,12,11,9,13,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step140843 : Forces 14 118 14 [1,3,0,6,10,12,11,9,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100048 : Forces 14 118 13 [1,3,0,6,10,12,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step140840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140842⟩, True.intro⟩, step140843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100049 : Forces 14 118 13 [1,3,0,6,10,0,11,9,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step100050 : Forces 14 118 13 [1,3,0,6,10,0,11,9,0,8,12,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step58371 : Forces 14 118 12 [1,3,0,6,10,0,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step100046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100047⟩, True.intro⟩, True.intro⟩, step100048⟩, True.intro⟩, True.intro⟩, step100049⟩, True.intro⟩, step100050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58372 : Forces 14 118 12 [1,3,0,6,10,0,0,9,11,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step58373 : Forces 14 118 12 [1,3,0,6,10,0,0,9,0,8,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31681 : Forces 14 118 11 [1,3,0,6,10,0,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step58368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58369⟩, True.intro⟩, True.intro⟩, step58370⟩, step58371⟩, True.intro⟩, step58372⟩, True.intro⟩, step58373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58374 : Forces 14 118 12 [1,3,0,6,0,10,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step58375 : Forces 14 118 12 [1,3,11,6,0,10,0,9,0,8,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x366ad46cb4a0a9473111ca40c51862883142),(833,p 0x6cc5a8a94941120e61a3148),(417,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step100051 : Forces 14 118 13 [1,3,0,6,11,10,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step100052 : Forces 14 118 13 [1,3,12,6,11,10,0,9,0,8,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step100053 : Forces 14 118 13 [1,3,0,6,11,10,12,9,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step100054 : Forces 14 118 13 [1,3,0,6,11,10,0,9,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step100055 : Forces 14 118 13 [1,3,0,6,11,10,0,9,0,8,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58376 : Forces 14 118 12 [1,3,0,6,11,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step100051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100053⟩, True.intro⟩, step100054⟩, True.intro⟩, step100055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100056 : Forces 14 118 13 [1,3,0,6,0,10,11,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step100057 : Forces 14 118 13 [1,3,12,6,0,10,11,9,0,8,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step140844 : Forces 14 118 14 [1,3,0,6,12,10,11,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140845 : Forces 14 118 14 [1,3,13,6,12,10,11,9,0,8,0,5,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step140846 : Forces 14 118 14 [1,3,0,6,12,10,11,9,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step140847 : Forces 14 118 14 [1,3,0,6,12,10,11,9,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100058 : Forces 14 118 13 [1,3,0,6,12,10,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step140844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140846⟩, True.intro⟩, step140847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100059 : Forces 14 118 13 [1,3,0,6,0,10,11,9,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step100060 : Forces 14 118 13 [1,3,0,6,0,10,11,9,0,8,12,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step58377 : Forces 14 118 12 [1,3,0,6,0,10,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step100056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100057⟩, True.intro⟩, step100058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100059⟩, True.intro⟩, step100060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100061 : Forces 14 118 13 [1,3,0,6,0,10,0,9,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step100062 : Forces 14 118 13 [1,3,12,6,0,10,0,9,11,8,0,5,2] [] Required := by
  refine priced 11 [(1,p 0xd9ab50b5a4a90730f18a40a51852882942),(1,p 0xd96b5111ce61a2948)] ?_
  decide +kernel

theorem step100063 : Forces 14 118 13 [1,3,0,6,12,10,0,9,11,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step140848 : Forces 14 118 14 [1,3,0,6,0,10,12,9,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140849 : Forces 14 118 14 [1,3,13,6,0,10,12,9,11,8,0,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step140850 : Forces 14 118 14 [1,3,0,6,13,10,12,9,11,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step140851 : Forces 14 118 14 [1,3,0,6,0,10,12,9,11,8,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step100064 : Forces 14 118 13 [1,3,0,6,0,10,12,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step140848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140849⟩, True.intro⟩, step140850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100065 : Forces 14 118 13 [1,3,0,6,0,10,0,9,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step58378 : Forces 14 118 12 [1,3,0,6,0,10,0,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step100061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100062⟩, True.intro⟩, step100063⟩, True.intro⟩, step100064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100066 : Forces 14 118 13 [1,3,0,6,0,10,0,9,0,8,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step100067 : Forces 14 118 13 [1,3,12,6,0,10,0,9,0,8,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step100068 : Forces 14 118 13 [1,3,0,6,12,10,0,9,0,8,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step100069 : Forces 14 118 13 [1,3,0,6,0,10,12,9,0,8,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step100070 : Forces 14 118 13 [1,3,0,6,0,10,0,9,12,8,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step58379 : Forces 14 118 12 [1,3,0,6,0,10,0,9,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step100066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100067⟩, True.intro⟩, step100068⟩, True.intro⟩, step100069⟩, True.intro⟩, step100070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31682 : Forces 14 118 11 [1,3,0,6,0,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step58374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58375⟩, True.intro⟩, step58376⟩, True.intro⟩, step58377⟩, True.intro⟩, step58378⟩, True.intro⟩, step58379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58380 : Forces 14 118 12 [1,3,0,6,0,0,10,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step58381 : Forces 14 118 12 [1,3,11,6,0,0,10,9,0,8,0,5,2] [] Required := by
  refine priced 9998 [(1111,p 0x366ad45ca4a0524e44f18a40a51852882942),(370,p 0x6cd5a8a94940a49c89a2948)] ?_
  decide +kernel

theorem step100071 : Forces 14 118 13 [1,3,0,6,11,0,10,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100072 : Forces 14 118 13 [1,3,12,6,11,0,10,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step140852 : Forces 14 118 14 [1,3,0,6,11,12,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140853 : Forces 14 118 14 [1,3,13,6,11,12,10,9,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step140854 : Forces 14 118 14 [1,3,0,6,11,12,10,9,13,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step165275 : Forces 14 118 15 [1,3,0,6,11,12,10,9,0,8,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step165276 : Forces 14 118 15 [1,3,14,6,11,12,10,9,0,8,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step165277 : Forces 14 118 15 [1,3,0,6,11,12,10,9,14,8,13,5,2] [] Required := by
  refine collision 4 8 8 13 42 ?_
  decide +kernel

theorem step140855 : Forces 14 118 14 [1,3,0,6,11,12,10,9,0,8,13,5,2] [] Required := by
  refine splitGap ?_ step165275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100073 : Forces 14 118 13 [1,3,0,6,11,12,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step140852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140854⟩, True.intro⟩, step140855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100074 : Forces 14 118 13 [1,3,0,6,11,0,10,9,12,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step100075 : Forces 14 118 13 [1,3,0,6,11,0,10,9,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58382 : Forces 14 118 12 [1,3,0,6,11,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step100071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100072⟩, True.intro⟩, True.intro⟩, step100073⟩, True.intro⟩, True.intro⟩, step100074⟩, True.intro⟩, step100075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100076 : Forces 14 118 13 [1,3,0,6,0,11,10,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step100077 : Forces 14 118 13 [1,3,12,6,0,11,10,9,0,8,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step140856 : Forces 14 118 14 [1,3,0,6,12,11,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140857 : Forces 14 118 14 [1,3,13,6,12,11,10,9,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step140858 : Forces 14 118 14 [1,3,0,6,12,11,10,9,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step140859 : Forces 14 118 14 [1,3,0,6,12,11,10,9,0,8,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step100078 : Forces 14 118 13 [1,3,0,6,12,11,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step140856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140858⟩, True.intro⟩, step140859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100079 : Forces 14 118 13 [1,3,0,6,0,11,10,9,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step100080 : Forces 14 118 13 [1,3,0,6,0,11,10,9,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58383 : Forces 14 118 12 [1,3,0,6,0,11,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step100076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100077⟩, True.intro⟩, step100078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100079⟩, True.intro⟩, step100080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58384 : Forces 14 118 12 [1,3,0,6,0,0,10,9,11,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step58385 : Forces 14 118 12 [1,3,0,6,0,0,10,9,0,8,11,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step31683 : Forces 14 118 11 [1,3,0,6,0,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step58380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58381⟩, True.intro⟩, step58382⟩, step58383⟩, True.intro⟩, True.intro⟩, step58384⟩, True.intro⟩, step58385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58386 : Forces 14 118 12 [1,3,0,6,0,0,0,9,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step58387 : Forces 14 118 12 [1,3,11,6,0,0,0,9,10,8,0,5,2] [] Required := by
  refine priced 2 [(1,p 0x316b226962948)] ?_
  decide +kernel

theorem step58388 : Forces 14 118 12 [1,3,0,6,11,0,0,9,10,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step100081 : Forces 14 118 13 [1,3,0,6,0,11,0,9,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step100082 : Forces 14 118 13 [1,3,12,6,0,11,0,9,10,8,0,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step100083 : Forces 14 118 13 [1,3,0,6,12,11,0,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step140860 : Forces 14 118 14 [1,3,0,6,0,11,12,9,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140861 : Forces 14 118 14 [1,3,13,6,0,11,12,9,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step140862 : Forces 14 118 14 [1,3,0,6,13,11,12,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step140863 : Forces 14 118 14 [1,3,0,6,0,11,12,9,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step100084 : Forces 14 118 13 [1,3,0,6,0,11,12,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step140860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140861⟩, True.intro⟩, step140862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100085 : Forces 14 118 13 [1,3,0,6,0,11,0,9,10,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58389 : Forces 14 118 12 [1,3,0,6,0,11,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step100081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100082⟩, True.intro⟩, step100083⟩, True.intro⟩, step100084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100086 : Forces 14 118 13 [1,3,0,6,0,0,11,9,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step100087 : Forces 14 118 13 [1,3,12,6,0,0,11,9,10,8,0,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step100088 : Forces 14 118 13 [1,3,0,6,12,0,11,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step140864 : Forces 14 118 14 [1,3,0,6,0,12,11,9,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140865 : Forces 14 118 14 [1,3,13,6,0,12,11,9,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step140866 : Forces 14 118 14 [1,3,0,6,13,12,11,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step140867 : Forces 14 118 14 [1,3,0,6,0,12,11,9,10,8,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100089 : Forces 14 118 13 [1,3,0,6,0,12,11,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step140864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140865⟩, True.intro⟩, step140866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100090 : Forces 14 118 13 [1,3,0,6,0,0,11,9,10,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58390 : Forces 14 118 12 [1,3,0,6,0,0,11,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step100086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100087⟩, True.intro⟩, step100088⟩, step100089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58391 : Forces 14 118 12 [1,3,0,6,0,0,0,9,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step31684 : Forces 14 118 11 [1,3,0,6,0,0,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step58386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58387⟩, True.intro⟩, step58388⟩, step58389⟩, step58390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31685 : Forces 14 118 11 [1,3,0,6,0,0,0,9,0,8,10,5,2] [] Required := by
  refine priced 10002 [(476,p 0x1b2d282a8a239482c518828c2),(238,p 0x1929282689e314824418820c2),(715,p 0x1729282289e314824418820c2),(476,p 0x79a294a)] ?_
  decide +kernel

theorem step17301 : Forces 14 118 10 [1,3,0,6,0,0,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31680⟩, True.intro⟩, step31681⟩, step31682⟩, step31683⟩, True.intro⟩, step31684⟩, True.intro⟩, step31685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31686 : Forces 14 118 11 [1,3,0,6,0,0,0,0,9,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa9a2394834518828c2),(2,p 0x6cd5a8aa689e314824418820c2),(2,p 0x356b2689e314a1c318818c2)] ?_
  decide +kernel

theorem step31687 : Forces 14 118 11 [1,3,10,6,0,0,0,0,9,8,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a85ad255544d18a40a51852882942)] ?_
  decide +kernel

theorem step31688 : Forces 14 118 11 [1,3,0,6,10,0,0,0,9,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step58392 : Forces 14 118 12 [1,3,0,6,0,10,0,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step58393 : Forces 14 118 12 [1,3,11,6,0,10,0,0,9,8,0,5,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step58394 : Forces 14 118 12 [1,3,0,6,11,10,0,0,9,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step58395 : Forces 14 118 12 [1,3,0,6,0,10,11,0,9,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step100091 : Forces 14 118 13 [1,3,0,6,0,10,0,11,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step100092 : Forces 14 118 13 [1,3,12,6,0,10,0,11,9,8,0,5,2] [] Required := by
  refine priced 11 [(1,p 0xd9ab50b5a4a90730f18a40a51852882942),(1,p 0xd96b5111ce61a2948)] ?_
  decide +kernel

theorem step100093 : Forces 14 118 13 [1,3,0,6,12,10,0,11,9,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step140868 : Forces 14 118 14 [1,3,0,6,0,10,12,11,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140869 : Forces 14 118 14 [1,3,13,6,0,10,12,11,9,8,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step140870 : Forces 14 118 14 [1,3,0,6,13,10,12,11,9,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step140871 : Forces 14 118 14 [1,3,0,6,0,10,12,11,9,8,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step100094 : Forces 14 118 13 [1,3,0,6,0,10,12,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step140868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140869⟩, True.intro⟩, step140870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100095 : Forces 14 118 13 [1,3,0,6,0,10,0,11,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step58396 : Forces 14 118 12 [1,3,0,6,0,10,0,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step100091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100092⟩, True.intro⟩, step100093⟩, True.intro⟩, step100094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58397 : Forces 14 118 12 [1,3,0,6,0,10,0,0,9,8,11,5,2] [] Required := by
  refine priced 10001 [(113,p 0x6d528e62a394834618830c2),(440,p 0x5d524e622394834518828c2),(11,p 0x55320e622314824418820c2),(599,p 0x55320e61e314824418820c2),(11,p 0x55120e61e294824318818c2),(130,p 0x113c7398314a1c318818c2),(50,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step31689 : Forces 14 118 11 [1,3,0,6,0,10,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step58392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58393⟩, True.intro⟩, step58394⟩, True.intro⟩, step58395⟩, step58396⟩, True.intro⟩, True.intro⟩, step58397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31690 : Forces 14 118 11 [1,3,0,6,0,0,10,0,9,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step58398 : Forces 14 118 12 [1,3,0,6,0,0,0,10,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step58399 : Forces 14 118 12 [1,3,11,6,0,0,0,10,9,8,0,5,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step58400 : Forces 14 118 12 [1,3,0,6,11,0,0,10,9,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step100096 : Forces 14 118 13 [1,3,0,6,0,11,0,10,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step100097 : Forces 14 118 13 [1,3,12,6,0,11,0,10,9,8,0,5,2] [] Required := by
  refine priced 11 [(1,p 0xd9ab50b5a4a90730f18a40a51852882942),(1,p 0xd96b5111ce61a2948)] ?_
  decide +kernel

theorem step100098 : Forces 14 118 13 [1,3,0,6,12,11,0,10,9,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step140872 : Forces 14 118 14 [1,3,0,6,0,11,12,10,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140873 : Forces 14 118 14 [1,3,13,6,0,11,12,10,9,8,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step140874 : Forces 14 118 14 [1,3,0,6,13,11,12,10,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step140875 : Forces 14 118 14 [1,3,0,6,0,11,12,10,9,8,13,5,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step100099 : Forces 14 118 13 [1,3,0,6,0,11,12,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step140872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140873⟩, True.intro⟩, step140874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100100 : Forces 14 118 13 [1,3,0,6,0,11,0,10,9,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58401 : Forces 14 118 12 [1,3,0,6,0,11,0,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step100096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100097⟩, True.intro⟩, step100098⟩, True.intro⟩, step100099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58402 : Forces 14 118 12 [1,3,0,6,0,0,11,10,9,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a499e39482c518828c2)] ?_
  decide +kernel

theorem step58403 : Forces 14 118 12 [1,3,0,6,0,0,0,10,9,8,11,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step31691 : Forces 14 118 11 [1,3,0,6,0,0,0,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step58398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58399⟩, True.intro⟩, step58400⟩, step58401⟩, step58402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31692 : Forces 14 118 11 [1,3,0,6,0,0,0,0,9,8,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step17302 : Forces 14 118 10 [1,3,0,6,0,0,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step31686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31687⟩, True.intro⟩, step31688⟩, step31689⟩, step31690⟩, step31691⟩, True.intro⟩, True.intro⟩, step31692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17303 : Forces 14 118 10 [1,3,0,6,0,0,0,0,0,8,9,5,2] [] Required := by
  refine priced 10003 [(556,p 0x36aa689e314824418820c2),(1111,p 0x2eaa289e314824418820c2),(1111,p 0x44739c294a)] ?_
  decide +kernel

theorem step17304 : Forces 14 118 10 [1,3,0,6,0,0,0,0,0,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa9a2394834518828c2),(2,p 0xdaaaa689e314824418820c2),(2,p 0x2a9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step17305 : Forces 14 118 10 [1,3,9,6,0,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step17306 : Forces 14 118 10 [1,3,0,6,9,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

end Pure14L118
