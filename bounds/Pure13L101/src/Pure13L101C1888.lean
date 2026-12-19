import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45928 : Forces 13 101 9 [3,1,0,5,0,0,0,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step45929 : Forces 13 101 9 [3,1,8,5,0,0,0,6,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step45930 : Forces 13 101 9 [3,1,0,5,8,0,0,6,0,7,0,2] [] Required := by
  refine priced 9997 [(476,p 0x64c5a8c9894154c8314418834618830c2),(476,p 0x64c5a8c98941544831439882c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step94235 : Forces 13 101 10 [3,1,0,5,0,8,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94236 : Forces 13 101 10 [3,1,9,5,0,8,0,6,0,7,0,2] [] Required := by
  refine priced 10001 [(411,p 0x3262d464c4a0a92731118a40c51852882942),(222,p 0x3262d464c4a0992731118a40c51852882942),(126,p 0x3262d464b4a0990731118a40a51852882942),(159,p 0x3262d45ca4a0990731114a40a51852882942),(601,p 0x19316a264a50448398314a),(32,p 0x64c5a8992940839c294a),(31,p 0x316b12948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step94237 : Forces 13 101 10 [3,1,0,5,9,8,0,6,0,7,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step158387 : Forces 13 101 11 [3,1,0,5,0,8,9,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158388 : Forces 13 101 11 [3,1,10,5,0,8,9,6,0,7,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step158389 : Forces 13 101 11 [3,1,0,5,10,8,9,6,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step158390 : Forces 13 101 11 [3,1,0,5,0,8,9,6,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step158391 : Forces 13 101 11 [3,1,0,5,0,8,9,6,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step94238 : Forces 13 101 10 [3,1,0,5,0,8,9,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step158387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158388⟩, True.intro⟩, step158389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158390⟩, True.intro⟩, step158391⟩, True.intro⟩
  decide +kernel

theorem step94239 : Forces 13 101 10 [3,1,0,5,0,8,0,6,9,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step158392 : Forces 13 101 11 [3,1,0,5,0,8,0,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158393 : Forces 13 101 11 [3,1,10,5,0,8,0,6,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158394 : Forces 13 101 11 [3,1,0,5,10,8,0,6,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step158395 : Forces 13 101 11 [3,1,0,5,0,8,10,6,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step158396 : Forces 13 101 11 [3,1,0,5,0,8,0,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step94240 : Forces 13 101 10 [3,1,0,5,0,8,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step158392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158393⟩, True.intro⟩, step158394⟩, True.intro⟩, step158395⟩, True.intro⟩, step158396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45931 : Forces 13 101 9 [3,1,0,5,0,8,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step94235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94236⟩, True.intro⟩, step94237⟩, True.intro⟩, step94238⟩, True.intro⟩, step94239⟩, True.intro⟩, step94240⟩, True.intro⟩
  decide +kernel

theorem step94241 : Forces 13 101 10 [3,1,0,5,0,0,8,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step94242 : Forces 13 101 10 [3,1,9,5,0,0,8,6,0,7,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step94243 : Forces 13 101 10 [3,1,0,5,9,0,8,6,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step158397 : Forces 13 101 11 [3,1,0,5,0,9,8,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158398 : Forces 13 101 11 [3,1,10,5,0,9,8,6,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step158399 : Forces 13 101 11 [3,1,0,5,10,9,8,6,0,7,0,2] [] Required := by
  refine priced 21 [(1,p 0x64c5a8c98940a49c4a4c34618830c2),(1,p 0x64c5a8c98940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step158400 : Forces 13 101 11 [3,1,0,5,0,9,8,6,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step158401 : Forces 13 101 11 [3,1,0,5,0,9,8,6,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step94244 : Forces 13 101 10 [3,1,0,5,0,9,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step158397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158398⟩, True.intro⟩, step158399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158400⟩, True.intro⟩, step158401⟩, True.intro⟩
  decide +kernel

theorem step94245 : Forces 13 101 10 [3,1,0,5,0,0,8,6,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step158402 : Forces 13 101 11 [3,1,0,5,0,0,8,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step158403 : Forces 13 101 11 [3,1,10,5,0,0,8,6,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step337385 : Forces 13 101 13 [3,1,0,5,10,0,8,6,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step337386 : Forces 13 101 13 [3,1,12,5,10,0,8,6,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step397646 : Forces 13 101 14 [3,1,0,5,10,12,8,6,0,7,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397647 : Forces 13 101 14 [3,1,13,5,10,12,8,6,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step397648 : Forces 13 101 14 [3,1,0,5,10,12,8,6,13,7,9,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step337387 : Forces 13 101 13 [3,1,0,5,10,12,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step397646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337388 : Forces 13 101 13 [3,1,0,5,10,0,8,6,12,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step241835 : Forces 13 101 12 [3,1,0,5,10,0,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step337385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337386⟩, True.intro⟩, True.intro⟩, step337387⟩, True.intro⟩, True.intro⟩, step337388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158404 : Forces 13 101 11 [3,1,0,5,10,0,8,6,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step241835
  decide +kernel

theorem step158405 : Forces 13 101 11 [3,1,0,5,0,10,8,6,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step158406 : Forces 13 101 11 [3,1,0,5,0,0,8,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step94246 : Forces 13 101 10 [3,1,0,5,0,0,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step158402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158403⟩, True.intro⟩, step158404⟩, step158405⟩, True.intro⟩, True.intro⟩, step158406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45932 : Forces 13 101 9 [3,1,0,5,0,0,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step94241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94242⟩, True.intro⟩, step94243⟩, step94244⟩, True.intro⟩, True.intro⟩, step94245⟩, True.intro⟩, step94246⟩, True.intro⟩
  decide +kernel

theorem step45933 : Forces 13 101 9 [3,1,0,5,0,0,0,6,8,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step94247 : Forces 13 101 10 [3,1,0,5,0,0,0,6,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step94248 : Forces 13 101 10 [3,1,9,5,0,0,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step241836 : Forces 13 101 12 [3,1,0,5,9,0,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step241837 : Forces 13 101 12 [3,1,11,5,9,0,0,6,0,7,8,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step337389 : Forces 13 101 13 [3,1,0,5,9,11,0,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step337390 : Forces 13 101 13 [3,1,12,5,9,11,0,6,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step397649 : Forces 13 101 14 [3,1,0,5,9,11,12,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397650 : Forces 13 101 14 [3,1,13,5,9,11,12,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397651 : Forces 13 101 14 [3,1,0,5,9,11,12,6,13,7,8,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step337391 : Forces 13 101 13 [3,1,0,5,9,11,12,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step397649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337392 : Forces 13 101 13 [3,1,0,5,9,11,0,6,12,7,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step241838 : Forces 13 101 12 [3,1,0,5,9,11,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step337389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337391⟩, True.intro⟩, step337392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241839 : Forces 13 101 12 [3,1,0,5,9,0,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step241840 : Forces 13 101 12 [3,1,0,5,9,0,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step158407 : Forces 13 101 11 [3,1,0,5,9,0,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step241836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241837⟩, True.intro⟩, True.intro⟩, step241838⟩, step241839⟩, True.intro⟩, step241840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94249 : Forces 13 101 10 [3,1,0,5,9,0,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step158407
  decide +kernel

theorem step241841 : Forces 13 101 12 [3,1,0,5,0,9,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241842 : Forces 13 101 12 [3,1,11,5,0,9,0,6,0,7,8,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step337393 : Forces 13 101 13 [3,1,0,5,11,9,0,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step337394 : Forces 13 101 13 [3,1,12,5,11,9,0,6,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step397652 : Forces 13 101 14 [3,1,0,5,11,9,12,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397653 : Forces 13 101 14 [3,1,13,5,11,9,12,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397654 : Forces 13 101 14 [3,1,0,5,11,9,12,6,13,7,8,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step337395 : Forces 13 101 13 [3,1,0,5,11,9,12,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step397652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337396 : Forces 13 101 13 [3,1,0,5,11,9,0,6,12,7,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step241843 : Forces 13 101 12 [3,1,0,5,11,9,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step337393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337395⟩, True.intro⟩, step337396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241844 : Forces 13 101 12 [3,1,0,5,0,9,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step241845 : Forces 13 101 12 [3,1,0,5,0,9,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step158408 : Forces 13 101 11 [3,1,0,5,0,9,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step241841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241842⟩, True.intro⟩, step241843⟩, True.intro⟩, step241844⟩, True.intro⟩, step241845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94250 : Forces 13 101 10 [3,1,0,5,0,9,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step158408
  decide +kernel

theorem step94251 : Forces 13 101 10 [3,1,0,5,0,0,9,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step94252 : Forces 13 101 10 [3,1,0,5,0,0,0,6,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step45934 : Forces 13 101 9 [3,1,0,5,0,0,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step94247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94248⟩, True.intro⟩, step94249⟩, step94250⟩, step94251⟩, True.intro⟩, step94252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20217 : Forces 13 101 8 [3,1,0,5,0,0,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step45928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45929⟩, True.intro⟩, step45930⟩, step45931⟩, step45932⟩, True.intro⟩, step45933⟩, True.intro⟩, step45934⟩, True.intro⟩
  decide +kernel

theorem step45935 : Forces 13 101 9 [3,1,0,5,0,0,0,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step45936 : Forces 13 101 9 [3,1,8,5,0,0,0,6,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step158409 : Forces 13 101 11 [3,1,0,5,8,0,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step158410 : Forces 13 101 11 [3,1,10,5,8,0,0,6,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step158411 : Forces 13 101 11 [3,1,0,5,8,10,0,6,0,0,7,2] [] Required := by
  refine priced 9997 [(417,p 0x1964c4a0b92730939441c834618830c2),(416,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step241846 : Forces 13 101 12 [3,1,0,5,8,0,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step241847 : Forces 13 101 12 [3,1,11,5,8,0,10,6,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step241848 : Forces 13 101 12 [3,1,0,5,8,11,10,6,0,0,7,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step241849 : Forces 13 101 12 [3,1,0,5,8,0,10,6,11,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step337397 : Forces 13 101 13 [3,1,0,5,8,0,10,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step337398 : Forces 13 101 13 [3,1,12,5,8,0,10,6,0,11,7,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step337399 : Forces 13 101 13 [3,1,0,5,8,12,10,6,0,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step337400 : Forces 13 101 13 [3,1,0,5,8,0,10,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step241850 : Forces 13 101 12 [3,1,0,5,8,0,10,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step337397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337398⟩, True.intro⟩, True.intro⟩, step337399⟩, True.intro⟩, True.intro⟩, step337400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158412 : Forces 13 101 11 [3,1,0,5,8,0,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step241846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241847⟩, True.intro⟩, True.intro⟩, step241848⟩, True.intro⟩, True.intro⟩, step241849⟩, step241850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158413 : Forces 13 101 11 [3,1,0,5,8,0,0,6,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step241851 : Forces 13 101 12 [3,1,0,5,8,0,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step241852 : Forces 13 101 12 [3,1,11,5,8,0,0,6,0,10,7,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step241853 : Forces 13 101 12 [3,1,0,5,8,11,0,6,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241854 : Forces 13 101 12 [3,1,0,5,8,0,11,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step241855 : Forces 13 101 12 [3,1,0,5,8,0,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158414 : Forces 13 101 11 [3,1,0,5,8,0,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step241851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241852⟩, True.intro⟩, True.intro⟩, step241853⟩, step241854⟩, True.intro⟩, step241855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94253 : Forces 13 101 10 [3,1,0,5,8,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step158409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158410⟩, True.intro⟩, True.intro⟩, step158411⟩, step158412⟩, True.intro⟩, step158413⟩, step158414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45937 : Forces 13 101 9 [3,1,0,5,8,0,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94253
  decide +kernel

theorem step158415 : Forces 13 101 11 [3,1,0,5,0,8,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158416 : Forces 13 101 11 [3,1,10,5,0,8,0,6,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step158417 : Forces 13 101 11 [3,1,0,5,10,8,0,6,0,0,7,2] [] Required := by
  refine priced 11 [(1,p 0x1964c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step241856 : Forces 13 101 12 [3,1,0,5,0,8,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241857 : Forces 13 101 12 [3,1,11,5,0,8,10,6,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step241858 : Forces 13 101 12 [3,1,0,5,11,8,10,6,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step337401 : Forces 13 101 13 [3,1,0,5,0,8,10,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337402 : Forces 13 101 13 [3,1,12,5,0,8,10,6,11,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step337403 : Forces 13 101 13 [3,1,0,5,12,8,10,6,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step397655 : Forces 13 101 14 [3,1,0,5,0,8,10,6,11,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step397656 : Forces 13 101 14 [3,1,13,5,0,8,10,6,11,12,7,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step397657 : Forces 13 101 14 [3,1,0,5,13,8,10,6,11,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step337404 : Forces 13 101 13 [3,1,0,5,0,8,10,6,11,12,7,2] [] Required := by
  refine splitGap ?_ step397655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397656⟩, True.intro⟩, step397657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241859 : Forces 13 101 12 [3,1,0,5,0,8,10,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step337401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337402⟩, True.intro⟩, step337403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241860 : Forces 13 101 12 [3,1,0,5,0,8,10,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step158418 : Forces 13 101 11 [3,1,0,5,0,8,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step241856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241857⟩, True.intro⟩, step241858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241859⟩, step241860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241861 : Forces 13 101 12 [3,1,0,5,0,8,0,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241862 : Forces 13 101 12 [3,1,11,5,0,8,0,6,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step241863 : Forces 13 101 12 [3,1,0,5,11,8,0,6,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step337405 : Forces 13 101 13 [3,1,0,5,0,8,11,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337406 : Forces 13 101 13 [3,1,12,5,0,8,11,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step337407 : Forces 13 101 13 [3,1,0,5,12,8,11,6,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step337408 : Forces 13 101 13 [3,1,0,5,0,8,11,6,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step241864 : Forces 13 101 12 [3,1,0,5,0,8,11,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step337405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337406⟩, True.intro⟩, step337407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337409 : Forces 13 101 13 [3,1,0,5,0,8,0,6,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step337410 : Forces 13 101 13 [3,1,12,5,0,8,0,6,10,11,7,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step337411 : Forces 13 101 13 [3,1,0,5,12,8,0,6,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step337412 : Forces 13 101 13 [3,1,0,5,0,8,12,6,10,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step241865 : Forces 13 101 12 [3,1,0,5,0,8,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step337409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337410⟩, True.intro⟩, step337411⟩, True.intro⟩, step337412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158419 : Forces 13 101 11 [3,1,0,5,0,8,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step241861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241862⟩, True.intro⟩, step241863⟩, True.intro⟩, step241864⟩, True.intro⟩, True.intro⟩, step241865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241866 : Forces 13 101 12 [3,1,0,5,0,8,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241867 : Forces 13 101 12 [3,1,11,5,0,8,0,6,0,10,7,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step241868 : Forces 13 101 12 [3,1,0,5,11,8,0,6,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241869 : Forces 13 101 12 [3,1,0,5,0,8,11,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step241870 : Forces 13 101 12 [3,1,0,5,0,8,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158420 : Forces 13 101 11 [3,1,0,5,0,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step241866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241867⟩, True.intro⟩, step241868⟩, True.intro⟩, step241869⟩, True.intro⟩, step241870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94254 : Forces 13 101 10 [3,1,0,5,0,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step158415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158416⟩, True.intro⟩, step158417⟩, True.intro⟩, step158418⟩, True.intro⟩, step158419⟩, step158420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45938 : Forces 13 101 9 [3,1,0,5,0,8,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94254
  decide +kernel

theorem step158421 : Forces 13 101 11 [3,1,0,5,0,0,8,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step158422 : Forces 13 101 11 [3,1,10,5,0,0,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step241871 : Forces 13 101 12 [3,1,0,5,10,0,8,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step241872 : Forces 13 101 12 [3,1,11,5,10,0,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step337413 : Forces 13 101 13 [3,1,0,5,10,11,8,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337414 : Forces 13 101 13 [3,1,12,5,10,11,8,6,0,0,7,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step337415 : Forces 13 101 13 [3,1,0,5,10,11,8,6,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step337416 : Forces 13 101 13 [3,1,0,5,10,11,8,6,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step241873 : Forces 13 101 12 [3,1,0,5,10,11,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step337413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337415⟩, step337416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337417 : Forces 13 101 13 [3,1,0,5,10,0,8,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337418 : Forces 13 101 13 [3,1,12,5,10,0,8,6,11,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step337419 : Forces 13 101 13 [3,1,0,5,10,12,8,6,11,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e2c518828c2),(370,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step337420 : Forces 13 101 13 [3,1,0,5,10,0,8,6,11,12,7,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step241874 : Forces 13 101 12 [3,1,0,5,10,0,8,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step337417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337418⟩, True.intro⟩, True.intro⟩, step337419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337421 : Forces 13 101 13 [3,1,0,5,10,0,8,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step337422 : Forces 13 101 13 [3,1,12,5,10,0,8,6,0,11,7,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step337423 : Forces 13 101 13 [3,1,0,5,10,12,8,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step337424 : Forces 13 101 13 [3,1,0,5,10,0,8,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step241875 : Forces 13 101 12 [3,1,0,5,10,0,8,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step337421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337422⟩, True.intro⟩, True.intro⟩, step337423⟩, True.intro⟩, True.intro⟩, step337424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158423 : Forces 13 101 11 [3,1,0,5,10,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step241871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241872⟩, True.intro⟩, True.intro⟩, step241873⟩, True.intro⟩, True.intro⟩, step241874⟩, step241875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241876 : Forces 13 101 12 [3,1,0,5,0,10,8,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241877 : Forces 13 101 12 [3,1,11,5,0,10,8,6,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step337425 : Forces 13 101 13 [3,1,0,5,11,10,8,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337426 : Forces 13 101 13 [3,1,12,5,11,10,8,6,0,0,7,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step337427 : Forces 13 101 13 [3,1,0,5,11,10,8,6,12,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step337428 : Forces 13 101 13 [3,1,0,5,11,10,8,6,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step241878 : Forces 13 101 12 [3,1,0,5,11,10,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step337425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337427⟩, step337428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337429 : Forces 13 101 13 [3,1,0,5,0,10,8,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337430 : Forces 13 101 13 [3,1,12,5,0,10,8,6,11,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step337431 : Forces 13 101 13 [3,1,0,5,12,10,8,6,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step397658 : Forces 13 101 14 [3,1,0,5,0,10,8,6,11,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step397659 : Forces 13 101 14 [3,1,13,5,0,10,8,6,11,12,7,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step397660 : Forces 13 101 14 [3,1,0,5,13,10,8,6,11,12,7,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step337432 : Forces 13 101 13 [3,1,0,5,0,10,8,6,11,12,7,2] [] Required := by
  refine splitGap ?_ step397658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397659⟩, True.intro⟩, step397660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241879 : Forces 13 101 12 [3,1,0,5,0,10,8,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step337429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337430⟩, True.intro⟩, step337431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241880 : Forces 13 101 12 [3,1,0,5,0,10,8,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step158424 : Forces 13 101 11 [3,1,0,5,0,10,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step241876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241877⟩, True.intro⟩, step241878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241879⟩, step241880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241881 : Forces 13 101 12 [3,1,0,5,0,0,8,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step241882 : Forces 13 101 12 [3,1,11,5,0,0,8,6,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step241883 : Forces 13 101 12 [3,1,0,5,11,0,8,6,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step337433 : Forces 13 101 13 [3,1,0,5,0,11,8,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337434 : Forces 13 101 13 [3,1,12,5,0,11,8,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step337435 : Forces 13 101 13 [3,1,0,5,12,11,8,6,10,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e2c518828c2),(370,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step337436 : Forces 13 101 13 [3,1,0,5,0,11,8,6,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step241884 : Forces 13 101 12 [3,1,0,5,0,11,8,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step337433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337434⟩, True.intro⟩, step337435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241885 : Forces 13 101 12 [3,1,0,5,0,0,8,6,10,11,7,2] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step158425 : Forces 13 101 11 [3,1,0,5,0,0,8,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step241881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241882⟩, True.intro⟩, step241883⟩, step241884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241886 : Forces 13 101 12 [3,1,0,5,0,0,8,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step241887 : Forces 13 101 12 [3,1,11,5,0,0,8,6,0,10,7,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step337437 : Forces 13 101 13 [3,1,0,5,11,0,8,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step337438 : Forces 13 101 13 [3,1,12,5,11,0,8,6,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step397661 : Forces 13 101 14 [3,1,0,5,11,12,8,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397662 : Forces 13 101 14 [3,1,13,5,11,12,8,6,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step397663 : Forces 13 101 14 [3,1,0,5,11,12,8,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step337439 : Forces 13 101 13 [3,1,0,5,11,12,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step397661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337440 : Forces 13 101 13 [3,1,0,5,11,0,8,6,12,10,7,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step241888 : Forces 13 101 12 [3,1,0,5,11,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step337437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337438⟩, True.intro⟩, True.intro⟩, step337439⟩, True.intro⟩, True.intro⟩, step337440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241889 : Forces 13 101 12 [3,1,0,5,0,11,8,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step241890 : Forces 13 101 12 [3,1,0,5,0,0,8,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158426 : Forces 13 101 11 [3,1,0,5,0,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step241886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241887⟩, True.intro⟩, step241888⟩, step241889⟩, True.intro⟩, True.intro⟩, step241890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94255 : Forces 13 101 10 [3,1,0,5,0,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step158421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158422⟩, True.intro⟩, step158423⟩, step158424⟩, True.intro⟩, True.intro⟩, step158425⟩, step158426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45939 : Forces 13 101 9 [3,1,0,5,0,0,8,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94255
  decide +kernel

theorem step158427 : Forces 13 101 11 [3,1,0,5,0,0,0,6,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step158428 : Forces 13 101 11 [3,1,10,5,0,0,0,6,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step158429 : Forces 13 101 11 [3,1,0,5,10,0,0,6,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step241891 : Forces 13 101 12 [3,1,0,5,0,10,0,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241892 : Forces 13 101 12 [3,1,11,5,0,10,0,6,8,0,7,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step241893 : Forces 13 101 12 [3,1,0,5,11,10,0,6,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step337441 : Forces 13 101 13 [3,1,0,5,0,10,11,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337442 : Forces 13 101 13 [3,1,12,5,0,10,11,6,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step337443 : Forces 13 101 13 [3,1,0,5,12,10,11,6,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step337444 : Forces 13 101 13 [3,1,0,5,0,10,11,6,8,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step241894 : Forces 13 101 12 [3,1,0,5,0,10,11,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step337441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337442⟩, True.intro⟩, step337443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241895 : Forces 13 101 12 [3,1,0,5,0,10,0,6,8,11,7,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step158430 : Forces 13 101 11 [3,1,0,5,0,10,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step241891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241892⟩, True.intro⟩, step241893⟩, True.intro⟩, step241894⟩, True.intro⟩, True.intro⟩, step241895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241896 : Forces 13 101 12 [3,1,0,5,0,0,10,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step241897 : Forces 13 101 12 [3,1,11,5,0,0,10,6,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step241898 : Forces 13 101 12 [3,1,0,5,11,0,10,6,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step337445 : Forces 13 101 13 [3,1,0,5,0,11,10,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337446 : Forces 13 101 13 [3,1,12,5,0,11,10,6,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step337447 : Forces 13 101 13 [3,1,0,5,12,11,10,6,8,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step337448 : Forces 13 101 13 [3,1,0,5,0,11,10,6,8,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step241899 : Forces 13 101 12 [3,1,0,5,0,11,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step337445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337446⟩, True.intro⟩, step337447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241900 : Forces 13 101 12 [3,1,0,5,0,0,10,6,8,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step158431 : Forces 13 101 11 [3,1,0,5,0,0,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step241896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241897⟩, True.intro⟩, step241898⟩, step241899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158432 : Forces 13 101 11 [3,1,0,5,0,0,0,6,8,10,7,2] [] Required := by
  refine priced 10000 [(667,p 0x269a239482c518828c2),(666,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step94256 : Forces 13 101 10 [3,1,0,5,0,0,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step158427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158428⟩, True.intro⟩, step158429⟩, step158430⟩, step158431⟩, True.intro⟩, True.intro⟩, step158432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45940 : Forces 13 101 9 [3,1,0,5,0,0,0,6,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94256
  decide +kernel

theorem step158433 : Forces 13 101 11 [3,1,0,5,0,0,0,6,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step158434 : Forces 13 101 11 [3,1,10,5,0,0,0,6,0,8,7,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step158435 : Forces 13 101 11 [3,1,0,5,10,0,0,6,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step241901 : Forces 13 101 12 [3,1,0,5,0,10,0,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241902 : Forces 13 101 12 [3,1,11,5,0,10,0,6,0,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step337449 : Forces 13 101 13 [3,1,0,5,11,10,0,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step337450 : Forces 13 101 13 [3,1,12,5,11,10,0,6,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step397664 : Forces 13 101 14 [3,1,0,5,11,10,12,6,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397665 : Forces 13 101 14 [3,1,13,5,11,10,12,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397666 : Forces 13 101 14 [3,1,0,5,11,10,12,6,13,8,7,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step337451 : Forces 13 101 13 [3,1,0,5,11,10,12,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step397664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337452 : Forces 13 101 13 [3,1,0,5,11,10,0,6,12,8,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step241903 : Forces 13 101 12 [3,1,0,5,11,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step337449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337451⟩, True.intro⟩, step337452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241904 : Forces 13 101 12 [3,1,0,5,0,10,11,6,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step241905 : Forces 13 101 12 [3,1,0,5,0,10,0,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step158436 : Forces 13 101 11 [3,1,0,5,0,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step241901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241902⟩, True.intro⟩, step241903⟩, True.intro⟩, step241904⟩, True.intro⟩, step241905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241906 : Forces 13 101 12 [3,1,0,5,0,0,10,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step241907 : Forces 13 101 12 [3,1,11,5,0,0,10,6,0,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step241908 : Forces 13 101 12 [3,1,0,5,11,0,10,6,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step337453 : Forces 13 101 13 [3,1,0,5,0,11,10,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337454 : Forces 13 101 13 [3,1,12,5,0,11,10,6,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337455 : Forces 13 101 13 [3,1,0,5,12,11,10,6,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step337456 : Forces 13 101 13 [3,1,0,5,0,11,10,6,12,8,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step241909 : Forces 13 101 12 [3,1,0,5,0,11,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step337453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337454⟩, True.intro⟩, step337455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241910 : Forces 13 101 12 [3,1,0,5,0,0,10,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step158437 : Forces 13 101 11 [3,1,0,5,0,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step241906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241907⟩, True.intro⟩, step241908⟩, step241909⟩, True.intro⟩, True.intro⟩, step241910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158438 : Forces 13 101 11 [3,1,0,5,0,0,0,6,10,8,7,2] [] Required := by
  refine priced 10000 [(667,p 0x269a239482c518828c2),(666,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step94257 : Forces 13 101 10 [3,1,0,5,0,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step158433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158434⟩, True.intro⟩, step158435⟩, step158436⟩, step158437⟩, True.intro⟩, step158438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45941 : Forces 13 101 9 [3,1,0,5,0,0,0,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step94257
  decide +kernel

theorem step20218 : Forces 13 101 8 [3,1,0,5,0,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step45935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45936⟩, True.intro⟩, step45937⟩, step45938⟩, step45939⟩, True.intro⟩, step45940⟩, step45941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20219 : Forces 13 101 8 [3,1,0,5,0,0,0,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a239482c518828c2),(1,p 0x1964c5249a689e314824418820c2),(1,p 0x64c5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step20220 : Forces 13 101 8 [3,1,7,5,0,0,0,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb262926534d11ca40a51852882942),(1,p 0x1964c5249a689e3148),(1,p 0x64c5289a279a2948)] ?_
  decide +kernel

theorem step20221 : Forces 13 101 8 [3,1,0,5,7,0,0,0,6,0,0,2] [] Required := by
  refine priced 9999 [(833,p 0xcb262926534c831439882c518828c2),(278,p 0xcb2629255344731439882c518828c2),(556,p 0x19294a1e318c)] ?_
  decide +kernel

end Pure13L101
