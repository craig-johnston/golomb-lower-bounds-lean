import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45907 : Forces 13 101 9 [3,1,0,5,0,7,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step45908 : Forces 13 101 9 [3,1,8,5,0,7,0,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a099273111ca40a51852882942),(1,p 0xcb2c92941320e61e3148),(1,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step45909 : Forces 13 101 9 [3,1,0,5,8,7,0,6,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step94187 : Forces 13 101 10 [3,1,0,5,0,7,8,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step94188 : Forces 13 101 10 [3,1,9,5,0,7,8,6,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step94189 : Forces 13 101 10 [3,1,0,5,9,7,8,6,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step94190 : Forces 13 101 10 [3,1,0,5,0,7,8,6,9,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step158336 : Forces 13 101 11 [3,1,0,5,0,7,8,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158337 : Forces 13 101 11 [3,1,10,5,0,7,8,6,0,9,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step158338 : Forces 13 101 11 [3,1,0,5,10,7,8,6,0,9,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step158339 : Forces 13 101 11 [3,1,0,5,0,7,8,6,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step158340 : Forces 13 101 11 [3,1,0,5,0,7,8,6,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step94191 : Forces 13 101 10 [3,1,0,5,0,7,8,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step158336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158337⟩, True.intro⟩, step158338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158339⟩, True.intro⟩, step158340⟩, True.intro⟩
  decide +kernel

theorem step158341 : Forces 13 101 11 [3,1,0,5,0,7,8,6,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step158342 : Forces 13 101 11 [3,1,10,5,0,7,8,6,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158343 : Forces 13 101 11 [3,1,0,5,10,7,8,6,0,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step158344 : Forces 13 101 11 [3,1,0,5,0,7,8,6,10,0,9,2] [] Required := by
  refine priced 10004 [(263,p 0xc98a48c520628e294626414834618830c2),(176,p 0x64c5246290294722394824418820c2),(965,p 0x32529229481e314824418820c2)] ?_
  decide +kernel

theorem step158345 : Forces 13 101 11 [3,1,0,5,0,7,8,6,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step94192 : Forces 13 101 10 [3,1,0,5,0,7,8,6,0,0,9,2] [] Required := by
  refine splitGap ?_ step158341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158342⟩, True.intro⟩, step158343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158344⟩, step158345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45910 : Forces 13 101 9 [3,1,0,5,0,7,8,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step94187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94188⟩, True.intro⟩, step94189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94190⟩, step94191⟩, step94192⟩, True.intro⟩
  decide +kernel

theorem step94193 : Forces 13 101 10 [3,1,0,5,0,7,0,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94194 : Forces 13 101 10 [3,1,9,5,0,7,0,6,8,0,0,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step94195 : Forces 13 101 10 [3,1,0,5,9,7,0,6,8,0,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step94196 : Forces 13 101 10 [3,1,0,5,0,7,9,6,8,0,0,2] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step94197 : Forces 13 101 10 [3,1,0,5,0,7,0,6,8,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step158346 : Forces 13 101 11 [3,1,0,5,0,7,0,6,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158347 : Forces 13 101 11 [3,1,10,5,0,7,0,6,8,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158348 : Forces 13 101 11 [3,1,0,5,10,7,0,6,8,0,9,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step158349 : Forces 13 101 11 [3,1,0,5,0,7,10,6,8,0,9,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5246290294722414834618830c2),(833,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step158350 : Forces 13 101 11 [3,1,0,5,0,7,0,6,8,10,9,2] [] Required := by
  refine priced 10000 [(208,p 0x1324e622394834618830c2),(417,p 0x1324e62239482c518828c2),(625,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step94198 : Forces 13 101 10 [3,1,0,5,0,7,0,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step158346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158347⟩, True.intro⟩, step158348⟩, True.intro⟩, step158349⟩, True.intro⟩, True.intro⟩, step158350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45911 : Forces 13 101 9 [3,1,0,5,0,7,0,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step94193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94194⟩, True.intro⟩, step94195⟩, True.intro⟩, step94196⟩, True.intro⟩, True.intro⟩, step94197⟩, step94198⟩, True.intro⟩
  decide +kernel

theorem step94199 : Forces 13 101 10 [3,1,0,5,0,7,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94200 : Forces 13 101 10 [3,1,9,5,0,7,0,6,0,8,0,2] [] Required := by
  refine priced 10001 [(411,p 0x3262d464c4a0a92731118a40c51852882942),(222,p 0x3262d464c4a0992731118a40c51852882942),(126,p 0x3262d464b4a0990731118a40a51852882942),(159,p 0x3262d45ca4a0990731114a40a51852882942),(601,p 0x19316a264a50448398314a),(32,p 0x64c5a8992940839c294a),(31,p 0x316b12948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step94201 : Forces 13 101 10 [3,1,0,5,9,7,0,6,0,8,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step158351 : Forces 13 101 11 [3,1,0,5,0,7,9,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158352 : Forces 13 101 11 [3,1,10,5,0,7,9,6,0,8,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step158353 : Forces 13 101 11 [3,1,0,5,10,7,9,6,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step158354 : Forces 13 101 11 [3,1,0,5,0,7,9,6,10,8,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step241797 : Forces 13 101 12 [3,1,0,5,0,7,9,6,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step241798 : Forces 13 101 12 [3,1,11,5,0,7,9,6,0,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step241799 : Forces 13 101 12 [3,1,0,5,11,7,9,6,0,8,10,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step241800 : Forces 13 101 12 [3,1,0,5,0,7,9,6,11,8,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step158355 : Forces 13 101 11 [3,1,0,5,0,7,9,6,0,8,10,2] [] Required := by
  refine splitGap ?_ step241797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241798⟩, True.intro⟩, step241799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94202 : Forces 13 101 10 [3,1,0,5,0,7,9,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step158351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158352⟩, True.intro⟩, step158353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158354⟩, True.intro⟩, step158355⟩, True.intro⟩
  decide +kernel

theorem step94203 : Forces 13 101 10 [3,1,0,5,0,7,0,6,9,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step158356 : Forces 13 101 11 [3,1,0,5,0,7,0,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158357 : Forces 13 101 11 [3,1,10,5,0,7,0,6,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158358 : Forces 13 101 11 [3,1,0,5,10,7,0,6,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step158359 : Forces 13 101 11 [3,1,0,5,0,7,10,6,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step158360 : Forces 13 101 11 [3,1,0,5,0,7,0,6,10,8,9,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step94204 : Forces 13 101 10 [3,1,0,5,0,7,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step158356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158357⟩, True.intro⟩, step158358⟩, True.intro⟩, step158359⟩, True.intro⟩, step158360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45912 : Forces 13 101 9 [3,1,0,5,0,7,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step94199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94200⟩, True.intro⟩, step94201⟩, True.intro⟩, step94202⟩, True.intro⟩, step94203⟩, True.intro⟩, step94204⟩, True.intro⟩
  decide +kernel

theorem step94205 : Forces 13 101 10 [3,1,0,5,0,7,0,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94206 : Forces 13 101 10 [3,1,9,5,0,7,0,6,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94207 : Forces 13 101 10 [3,1,0,5,9,7,0,6,0,0,8,2] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step241801 : Forces 13 101 12 [3,1,0,5,0,7,9,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241802 : Forces 13 101 12 [3,1,11,5,0,7,9,6,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step241803 : Forces 13 101 12 [3,1,0,5,11,7,9,6,0,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step337349 : Forces 13 101 13 [3,1,0,5,0,7,9,6,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337350 : Forces 13 101 13 [3,1,12,5,0,7,9,6,11,0,8,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step337351 : Forces 13 101 13 [3,1,0,5,12,7,9,6,11,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step337352 : Forces 13 101 13 [3,1,0,5,0,7,9,6,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step241804 : Forces 13 101 12 [3,1,0,5,0,7,9,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step337349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337350⟩, True.intro⟩, step337351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337353 : Forces 13 101 13 [3,1,0,5,0,7,9,6,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337354 : Forces 13 101 13 [3,1,12,5,0,7,9,6,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step337355 : Forces 13 101 13 [3,1,0,5,12,7,9,6,0,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step397643 : Forces 13 101 14 [3,1,0,5,0,7,9,6,12,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step397644 : Forces 13 101 14 [3,1,13,5,0,7,9,6,12,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step397645 : Forces 13 101 14 [3,1,0,5,13,7,9,6,12,11,8,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step337356 : Forces 13 101 13 [3,1,0,5,0,7,9,6,12,11,8,2] [] Required := by
  refine splitGap ?_ step397643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397644⟩, True.intro⟩, step397645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241805 : Forces 13 101 12 [3,1,0,5,0,7,9,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step337353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337354⟩, True.intro⟩, step337355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158361 : Forces 13 101 11 [3,1,0,5,0,7,9,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step241801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241802⟩, True.intro⟩, step241803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241804⟩, step241805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94208 : Forces 13 101 10 [3,1,0,5,0,7,9,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158361
  decide +kernel

theorem step241806 : Forces 13 101 12 [3,1,0,5,0,7,0,6,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241807 : Forces 13 101 12 [3,1,11,5,0,7,0,6,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step241808 : Forces 13 101 12 [3,1,0,5,11,7,0,6,9,0,8,2] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step337357 : Forces 13 101 13 [3,1,0,5,0,7,11,6,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337358 : Forces 13 101 13 [3,1,12,5,0,7,11,6,9,0,8,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step337359 : Forces 13 101 13 [3,1,0,5,12,7,11,6,9,0,8,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step337360 : Forces 13 101 13 [3,1,0,5,0,7,11,6,9,12,8,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step241809 : Forces 13 101 12 [3,1,0,5,0,7,11,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step337357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337358⟩, True.intro⟩, step337359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337361 : Forces 13 101 13 [3,1,0,5,0,7,0,6,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step337362 : Forces 13 101 13 [3,1,12,5,0,7,0,6,9,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step337363 : Forces 13 101 13 [3,1,0,5,12,7,0,6,9,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step337364 : Forces 13 101 13 [3,1,0,5,0,7,12,6,9,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step241810 : Forces 13 101 12 [3,1,0,5,0,7,0,6,9,11,8,2] [] Required := by
  refine splitGap ?_ step337361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337362⟩, True.intro⟩, step337363⟩, True.intro⟩, step337364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158362 : Forces 13 101 11 [3,1,0,5,0,7,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step241806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241807⟩, True.intro⟩, step241808⟩, True.intro⟩, step241809⟩, True.intro⟩, True.intro⟩, step241810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94209 : Forces 13 101 10 [3,1,0,5,0,7,0,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158362
  decide +kernel

theorem step241811 : Forces 13 101 12 [3,1,0,5,0,7,0,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241812 : Forces 13 101 12 [3,1,11,5,0,7,0,6,0,9,8,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step241813 : Forces 13 101 12 [3,1,0,5,11,7,0,6,0,9,8,2] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step241814 : Forces 13 101 12 [3,1,0,5,0,7,11,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step241815 : Forces 13 101 12 [3,1,0,5,0,7,0,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158363 : Forces 13 101 11 [3,1,0,5,0,7,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step241811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241812⟩, True.intro⟩, step241813⟩, True.intro⟩, step241814⟩, True.intro⟩, step241815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94210 : Forces 13 101 10 [3,1,0,5,0,7,0,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step158363
  decide +kernel

theorem step45913 : Forces 13 101 9 [3,1,0,5,0,7,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step94205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94206⟩, True.intro⟩, step94207⟩, True.intro⟩, step94208⟩, True.intro⟩, step94209⟩, step94210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20214 : Forces 13 101 8 [3,1,0,5,0,7,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step45907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45908⟩, True.intro⟩, step45909⟩, True.intro⟩, step45910⟩, True.intro⟩, step45911⟩, step45912⟩, step45913⟩, True.intro⟩
  decide +kernel

theorem step45914 : Forces 13 101 9 [3,1,0,5,0,0,7,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step45915 : Forces 13 101 9 [3,1,8,5,0,0,7,6,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step45916 : Forces 13 101 9 [3,1,0,5,8,0,7,6,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step94211 : Forces 13 101 10 [3,1,0,5,0,8,7,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step94212 : Forces 13 101 10 [3,1,9,5,0,8,7,6,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step94213 : Forces 13 101 10 [3,1,0,5,9,8,7,6,0,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0x1965931281493894984a4a34518828c2),(588,p 0x65964b4a04a4e2c518828c2),(589,p 0x32caa4a501c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step94214 : Forces 13 101 10 [3,1,0,5,0,8,7,6,9,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step158364 : Forces 13 101 11 [3,1,0,5,0,8,7,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158365 : Forces 13 101 11 [3,1,10,5,0,8,7,6,0,9,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step158366 : Forces 13 101 11 [3,1,0,5,10,8,7,6,0,9,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step158367 : Forces 13 101 11 [3,1,0,5,0,8,7,6,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step158368 : Forces 13 101 11 [3,1,0,5,0,8,7,6,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step94215 : Forces 13 101 10 [3,1,0,5,0,8,7,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step158364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158365⟩, True.intro⟩, step158366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158367⟩, True.intro⟩, step158368⟩, True.intro⟩
  decide +kernel

theorem step158369 : Forces 13 101 11 [3,1,0,5,0,8,7,6,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step158370 : Forces 13 101 11 [3,1,10,5,0,8,7,6,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158371 : Forces 13 101 11 [3,1,0,5,10,8,7,6,0,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step158372 : Forces 13 101 11 [3,1,0,5,0,8,7,6,10,0,9,2] [] Required := by
  refine priced 10004 [(263,p 0xc98a48c520628e294626414834618830c2),(176,p 0x64c5246290294722394824418820c2),(965,p 0x32529229481e314824418820c2)] ?_
  decide +kernel

theorem step158373 : Forces 13 101 11 [3,1,0,5,0,8,7,6,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step94216 : Forces 13 101 10 [3,1,0,5,0,8,7,6,0,0,9,2] [] Required := by
  refine splitGap ?_ step158369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158370⟩, True.intro⟩, step158371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158372⟩, step158373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45917 : Forces 13 101 9 [3,1,0,5,0,8,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step94211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94212⟩, True.intro⟩, step94213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94214⟩, step94215⟩, step94216⟩, True.intro⟩
  decide +kernel

theorem step45918 : Forces 13 101 9 [3,1,0,5,0,0,7,6,8,0,0,2] [] Required := by
  refine priced 10000 [(758,p 0x659314918a40a51c9a239482c518828c2),(151,p 0x659314914a40a51c9a239482c518828c2),(303,p 0x1964a52489a294824418820c2),(606,p 0xb5ac318c)] ?_
  decide +kernel

theorem step94217 : Forces 13 101 10 [3,1,0,5,0,0,7,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step94218 : Forces 13 101 10 [3,1,9,5,0,0,7,6,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step94219 : Forces 13 101 10 [3,1,0,5,9,0,7,6,0,8,0,2] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step158374 : Forces 13 101 11 [3,1,0,5,0,9,7,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158375 : Forces 13 101 11 [3,1,10,5,0,9,7,6,0,8,0,2] [] Required := by
  refine collision 1 4 5 7 16 ?_
  decide +kernel

theorem step158376 : Forces 13 101 11 [3,1,0,5,10,9,7,6,0,8,0,2] [] Required := by
  refine priced 10003 [(455,p 0x64c5a8c98940a49c4a4c2c518828c2),(227,p 0x3262d464a4a04a4e2c518820c2),(227,p 0x3262d464a4a04a4e24418820c2),(455,p 0x19316a2e4a5024418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step158377 : Forces 13 101 11 [3,1,0,5,0,9,7,6,10,8,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step241816 : Forces 13 101 12 [3,1,0,5,0,9,7,6,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step241817 : Forces 13 101 12 [3,1,11,5,0,9,7,6,0,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step241818 : Forces 13 101 12 [3,1,0,5,11,9,7,6,0,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step241819 : Forces 13 101 12 [3,1,0,5,0,9,7,6,11,8,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step158378 : Forces 13 101 11 [3,1,0,5,0,9,7,6,0,8,10,2] [] Required := by
  refine splitGap ?_ step241816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241817⟩, True.intro⟩, step241818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94220 : Forces 13 101 10 [3,1,0,5,0,9,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step158374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158375⟩, True.intro⟩, step158376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158377⟩, True.intro⟩, step158378⟩, True.intro⟩
  decide +kernel

theorem step94221 : Forces 13 101 10 [3,1,0,5,0,0,7,6,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step158379 : Forces 13 101 11 [3,1,0,5,0,0,7,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step158380 : Forces 13 101 11 [3,1,10,5,0,0,7,6,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158381 : Forces 13 101 11 [3,1,0,5,10,0,7,6,0,8,9,2] [] Required := by
  refine priced 9999 [(222,p 0x64c4a0524e4c831441882c518828c2),(222,p 0x64c4a0524e44831441882c518828c2),(445,p 0x64a4a0524e44831441882c518828c2),(222,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step158382 : Forces 13 101 11 [3,1,0,5,0,10,7,6,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step158383 : Forces 13 101 11 [3,1,0,5,0,0,7,6,10,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step94222 : Forces 13 101 10 [3,1,0,5,0,0,7,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step158379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158380⟩, True.intro⟩, step158381⟩, step158382⟩, True.intro⟩, True.intro⟩, step158383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45919 : Forces 13 101 9 [3,1,0,5,0,0,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step94217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94218⟩, True.intro⟩, step94219⟩, step94220⟩, True.intro⟩, True.intro⟩, step94221⟩, True.intro⟩, step94222⟩, True.intro⟩
  decide +kernel

theorem step94223 : Forces 13 101 10 [3,1,0,5,0,0,7,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step94224 : Forces 13 101 10 [3,1,9,5,0,0,7,6,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94225 : Forces 13 101 10 [3,1,0,5,9,0,7,6,0,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(277,p 0x1964b4a0524e44831439882c518828c2),(278,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step241820 : Forces 13 101 12 [3,1,0,5,0,9,7,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241821 : Forces 13 101 12 [3,1,11,5,0,9,7,6,0,0,8,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step241822 : Forces 13 101 12 [3,1,0,5,11,9,7,6,0,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step337365 : Forces 13 101 13 [3,1,0,5,0,9,7,6,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337366 : Forces 13 101 13 [3,1,12,5,0,9,7,6,11,0,8,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step337367 : Forces 13 101 13 [3,1,0,5,12,9,7,6,11,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step337368 : Forces 13 101 13 [3,1,0,5,0,9,7,6,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step241823 : Forces 13 101 12 [3,1,0,5,0,9,7,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step337365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337366⟩, True.intro⟩, step337367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337369 : Forces 13 101 13 [3,1,0,5,0,9,7,6,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337370 : Forces 13 101 13 [3,1,12,5,0,9,7,6,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step337371 : Forces 13 101 13 [3,1,0,5,12,9,7,6,0,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step337372 : Forces 13 101 13 [3,1,0,5,0,9,7,6,12,11,8,2] [] Required := by
  refine priced 10000 [(513,p 0x2241482c518828c2),(833,p 0x1e314824418820c2),(64,p 0x16294824418820c2),(32,p 0x162948)] ?_
  decide +kernel

theorem step241824 : Forces 13 101 12 [3,1,0,5,0,9,7,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step337369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337370⟩, True.intro⟩, step337371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158384 : Forces 13 101 11 [3,1,0,5,0,9,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step241820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241821⟩, True.intro⟩, step241822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241823⟩, step241824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94226 : Forces 13 101 10 [3,1,0,5,0,9,7,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158384
  decide +kernel

theorem step94227 : Forces 13 101 10 [3,1,0,5,0,0,7,6,9,0,8,2] [] Required := by
  refine priced 99 [(8,p 0x19314918a40a51c9a239482c518828c2),(1,p 0xc98a48a5209a239482c518828c2),(3,p 0x64a52489a294824418820c2),(6,p 0x318c)] ?_
  decide +kernel

theorem step241825 : Forces 13 101 12 [3,1,0,5,0,0,7,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step241826 : Forces 13 101 12 [3,1,11,5,0,0,7,6,0,9,8,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step337373 : Forces 13 101 13 [3,1,0,5,11,0,7,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step337374 : Forces 13 101 13 [3,1,12,5,11,0,7,6,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337375 : Forces 13 101 13 [3,1,0,5,11,12,7,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step337376 : Forces 13 101 13 [3,1,0,5,11,0,7,6,12,9,8,2] [] Required := by
  refine priced 10001 [(471,p 0x4c8314418834518828c2),(117,p 0x44731439882c518820c2),(118,p 0x44731439882c418820c2),(235,p 0x447314318824418820c2),(353,p 0x446314318824418820c2)] ?_
  decide +kernel

theorem step241827 : Forces 13 101 12 [3,1,0,5,11,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step337373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337374⟩, True.intro⟩, True.intro⟩, step337375⟩, True.intro⟩, True.intro⟩, step337376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337377 : Forces 13 101 13 [3,1,0,5,0,11,7,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337378 : Forces 13 101 13 [3,1,12,5,0,11,7,6,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337379 : Forces 13 101 13 [3,1,0,5,12,11,7,6,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step337380 : Forces 13 101 13 [3,1,0,5,0,11,7,6,12,9,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step241828 : Forces 13 101 12 [3,1,0,5,0,11,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step337377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337378⟩, True.intro⟩, step337379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241829 : Forces 13 101 12 [3,1,0,5,0,0,7,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158385 : Forces 13 101 11 [3,1,0,5,0,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step241825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241826⟩, True.intro⟩, step241827⟩, step241828⟩, True.intro⟩, True.intro⟩, step241829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94228 : Forces 13 101 10 [3,1,0,5,0,0,7,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step158385
  decide +kernel

theorem step45920 : Forces 13 101 9 [3,1,0,5,0,0,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step94223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94224⟩, True.intro⟩, step94225⟩, step94226⟩, True.intro⟩, True.intro⟩, step94227⟩, step94228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20215 : Forces 13 101 8 [3,1,0,5,0,0,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step45914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45915⟩, True.intro⟩, step45916⟩, step45917⟩, True.intro⟩, True.intro⟩, step45918⟩, step45919⟩, step45920⟩, True.intro⟩
  decide +kernel

theorem step45921 : Forces 13 101 9 [3,1,0,5,0,0,0,6,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step45922 : Forces 13 101 9 [3,1,8,5,0,0,0,6,7,0,0,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step45923 : Forces 13 101 9 [3,1,0,5,8,0,0,6,7,0,0,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step45924 : Forces 13 101 9 [3,1,0,5,0,8,0,6,7,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314918a41524e622394834618828c2),(1,p 0x659314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step45925 : Forces 13 101 9 [3,1,0,5,0,0,8,6,7,0,0,2] [] Required := by
  refine priced 10000 [(758,p 0x659314918a40a51c9a239482c518828c2),(151,p 0x659314914a40a51c9a239482c518828c2),(303,p 0x1964a52489a294824418820c2),(606,p 0xb5ac318c)] ?_
  decide +kernel

theorem step45926 : Forces 13 101 9 [3,1,0,5,0,0,0,6,7,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step94229 : Forces 13 101 10 [3,1,0,5,0,0,0,6,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step94230 : Forces 13 101 10 [3,1,9,5,0,0,0,6,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94231 : Forces 13 101 10 [3,1,0,5,9,0,0,6,7,0,8,2] [] Required := by
  refine priced 10001 [(571,p 0x19314918a4134c831439882c518828c2),(286,p 0x19314918a4134c731431882c518828c2),(286,p 0x19314916a4134c731431882c518820c2),(857,p 0x1e318c)] ?_
  decide +kernel

theorem step241830 : Forces 13 101 12 [3,1,0,5,0,9,0,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241831 : Forces 13 101 12 [3,1,11,5,0,9,0,6,7,0,8,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step241832 : Forces 13 101 12 [3,1,0,5,11,9,0,6,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step337381 : Forces 13 101 13 [3,1,0,5,0,9,11,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337382 : Forces 13 101 13 [3,1,12,5,0,9,11,6,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step337383 : Forces 13 101 13 [3,1,0,5,12,9,11,6,7,0,8,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step337384 : Forces 13 101 13 [3,1,0,5,0,9,11,6,7,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step241833 : Forces 13 101 12 [3,1,0,5,0,9,11,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step337381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337382⟩, True.intro⟩, step337383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241834 : Forces 13 101 12 [3,1,0,5,0,9,0,6,7,11,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step158386 : Forces 13 101 11 [3,1,0,5,0,9,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step241830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241831⟩, True.intro⟩, step241832⟩, True.intro⟩, step241833⟩, True.intro⟩, True.intro⟩, step241834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94232 : Forces 13 101 10 [3,1,0,5,0,9,0,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158386
  decide +kernel

theorem step94233 : Forces 13 101 10 [3,1,0,5,0,0,9,6,7,0,8,2] [] Required := by
  refine priced 99 [(8,p 0x19314918a40a51c9a239482c518828c2),(1,p 0xc98a48a5209a239482c518828c2),(3,p 0x64a52489a294824418820c2),(6,p 0x318c)] ?_
  decide +kernel

theorem step94234 : Forces 13 101 10 [3,1,0,5,0,0,0,6,7,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step45927 : Forces 13 101 9 [3,1,0,5,0,0,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step94229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94230⟩, True.intro⟩, step94231⟩, step94232⟩, step94233⟩, True.intro⟩, True.intro⟩, step94234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20216 : Forces 13 101 8 [3,1,0,5,0,0,0,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step45921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45922⟩, True.intro⟩, step45923⟩, step45924⟩, step45925⟩, True.intro⟩, True.intro⟩, step45926⟩, step45927⟩, True.intro⟩
  decide +kernel

end Pure13L101
