import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81590 : Forces 13 101 10 [1,4,0,0,0,0,0,3,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step81591 : Forces 13 101 10 [1,4,9,0,0,0,0,3,7,0,6,2] [] Required := by
  refine priced 9998 [(476,p 0x32629231482a9a268a41852082902),(476,p 0x32629231482689a58841842082102),(953,p 0x294a226962108),(714,p 0x226962108),(1667,p 0x6962108),(952,p 0x1a294a)] ?_
  decide +kernel

theorem step220533 : Forces 13 101 12 [1,4,0,9,0,0,0,3,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step313807 : Forces 13 101 13 [1,4,11,9,0,0,0,3,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step313808 : Forces 13 101 13 [1,4,11,9,12,0,0,3,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(1,p 0x22318c)] ?_
  decide +kernel

theorem step384400 : Forces 13 101 14 [1,4,11,9,0,12,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step384401 : Forces 13 101 14 [1,4,11,9,13,12,0,3,7,0,6,2] [] Required := by
  refine collision 0 4 4 6 25 ?_
  decide +kernel

theorem step384402 : Forces 13 101 14 [1,4,11,9,0,12,13,3,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step384403 : Forces 13 101 14 [1,4,11,9,0,12,0,3,7,13,6,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step313809 : Forces 13 101 13 [1,4,11,9,0,12,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384401⟩, True.intro⟩, step384402⟩, True.intro⟩, True.intro⟩, step384403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313810 : Forces 13 101 13 [1,4,11,9,0,0,12,3,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step313811 : Forces 13 101 13 [1,4,11,9,0,0,0,3,7,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step220534 : Forces 13 101 12 [1,4,11,9,0,0,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step313807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313808⟩, step313809⟩, step313810⟩, True.intro⟩, True.intro⟩, step313811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313812 : Forces 13 101 13 [1,4,0,9,11,0,0,3,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step384404 : Forces 13 101 14 [1,4,12,9,11,0,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step422206 : Forces 13 101 15 [1,4,12,9,11,13,0,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422207 : Forces 13 101 15 [1,4,12,9,11,13,14,3,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step422208 : Forces 13 101 15 [1,4,12,9,11,13,0,3,7,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step384405 : Forces 13 101 14 [1,4,12,9,11,13,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422207⟩, True.intro⟩, True.intro⟩, step422208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384406 : Forces 13 101 14 [1,4,12,9,11,0,13,3,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step384407 : Forces 13 101 14 [1,4,12,9,11,0,0,3,7,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step313813 : Forces 13 101 13 [1,4,12,9,11,0,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384405⟩, step384406⟩, True.intro⟩, True.intro⟩, step384407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384408 : Forces 13 101 14 [1,4,0,9,11,12,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step422209 : Forces 13 101 15 [1,4,13,9,11,12,0,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422210 : Forces 13 101 15 [1,4,13,9,11,12,14,3,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step422211 : Forces 13 101 15 [1,4,13,9,11,12,0,3,7,14,6,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step384409 : Forces 13 101 14 [1,4,13,9,11,12,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422210⟩, True.intro⟩, True.intro⟩, step422211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384410 : Forces 13 101 14 [1,4,0,9,11,12,13,3,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step384411 : Forces 13 101 14 [1,4,0,9,11,12,0,3,7,13,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step313814 : Forces 13 101 13 [1,4,0,9,11,12,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384410⟩, True.intro⟩, True.intro⟩, step384411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384412 : Forces 13 101 14 [1,4,0,9,11,0,12,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step384413 : Forces 13 101 14 [1,4,13,9,11,0,12,3,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step422212 : Forces 13 101 15 [1,4,0,9,11,13,12,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422213 : Forces 13 101 15 [1,4,14,9,11,13,12,3,7,0,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step422214 : Forces 13 101 15 [1,4,0,9,11,13,12,3,7,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384414 : Forces 13 101 14 [1,4,0,9,11,13,12,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384415 : Forces 13 101 14 [1,4,0,9,11,0,12,3,7,13,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step313815 : Forces 13 101 13 [1,4,0,9,11,0,12,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384413⟩, True.intro⟩, True.intro⟩, step384414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313816 : Forces 13 101 13 [1,4,0,9,11,0,0,3,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step220535 : Forces 13 101 12 [1,4,0,9,11,0,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step313812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313813⟩, True.intro⟩, True.intro⟩, step313814⟩, step313815⟩, True.intro⟩, True.intro⟩, step313816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313817 : Forces 13 101 13 [1,4,0,9,0,11,0,3,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step384416 : Forces 13 101 14 [1,4,12,9,0,11,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step422215 : Forces 13 101 15 [1,4,12,9,13,11,0,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422216 : Forces 13 101 15 [1,4,12,9,13,11,14,3,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step422217 : Forces 13 101 15 [1,4,12,9,13,11,0,3,7,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step384417 : Forces 13 101 14 [1,4,12,9,13,11,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422216⟩, True.intro⟩, True.intro⟩, step422217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384418 : Forces 13 101 14 [1,4,12,9,0,11,13,3,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step384419 : Forces 13 101 14 [1,4,12,9,0,11,0,3,7,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step313818 : Forces 13 101 13 [1,4,12,9,0,11,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384417⟩, True.intro⟩, step384418⟩, True.intro⟩, True.intro⟩, step384419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384420 : Forces 13 101 14 [1,4,0,9,12,11,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step422218 : Forces 13 101 15 [1,4,13,9,12,11,0,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422219 : Forces 13 101 15 [1,4,13,9,12,11,14,3,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step422220 : Forces 13 101 15 [1,4,13,9,12,11,0,3,7,14,6,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step384421 : Forces 13 101 14 [1,4,13,9,12,11,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422219⟩, True.intro⟩, True.intro⟩, step422220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384422 : Forces 13 101 14 [1,4,0,9,12,11,13,3,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step384423 : Forces 13 101 14 [1,4,0,9,12,11,0,3,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step313819 : Forces 13 101 13 [1,4,0,9,12,11,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384422⟩, True.intro⟩, True.intro⟩, step384423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384424 : Forces 13 101 14 [1,4,0,9,0,11,12,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step384425 : Forces 13 101 14 [1,4,13,9,0,11,12,3,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step384426 : Forces 13 101 14 [1,4,0,9,13,11,12,3,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step384427 : Forces 13 101 14 [1,4,0,9,0,11,12,3,7,13,6,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step313820 : Forces 13 101 13 [1,4,0,9,0,11,12,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384425⟩, True.intro⟩, step384426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313821 : Forces 13 101 13 [1,4,0,9,0,11,0,3,7,12,6,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step220536 : Forces 13 101 12 [1,4,0,9,0,11,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step313817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313818⟩, True.intro⟩, step313819⟩, True.intro⟩, step313820⟩, True.intro⟩, True.intro⟩, step313821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313822 : Forces 13 101 13 [1,4,0,9,0,0,11,3,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step313823 : Forces 13 101 13 [1,4,12,9,0,0,11,3,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step313824 : Forces 13 101 13 [1,4,0,9,12,0,11,3,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step384428 : Forces 13 101 14 [1,4,0,9,0,12,11,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step384429 : Forces 13 101 14 [1,4,13,9,0,12,11,3,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step440222 : Forces 13 101 16 [1,4,0,9,13,12,11,3,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step447633 : Forces 13 101 17 [1,4,15,9,13,12,11,3,7,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step447634 : Forces 13 101 17 [1,4,15,9,13,12,11,3,7,16,6,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step440223 : Forces 13 101 16 [1,4,15,9,13,12,11,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step447633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440224 : Forces 13 101 16 [1,4,0,9,13,12,11,3,7,15,6,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step422221 : Forces 13 101 15 [1,4,0,9,13,12,11,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step440222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384430 : Forces 13 101 14 [1,4,0,9,13,12,11,3,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step422221
  decide +kernel

theorem step384431 : Forces 13 101 14 [1,4,0,9,0,12,11,3,7,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step313825 : Forces 13 101 13 [1,4,0,9,0,12,11,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384429⟩, True.intro⟩, step384430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313826 : Forces 13 101 13 [1,4,0,9,0,0,11,3,7,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step220537 : Forces 13 101 12 [1,4,0,9,0,0,11,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step313822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313823⟩, True.intro⟩, step313824⟩, step313825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220538 : Forces 13 101 12 [1,4,0,9,0,0,0,3,7,11,6,2] [] Required := by
  refine priced 10000 [(667,p 0x269a239482c518828c2),(666,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step142395 : Forces 13 101 11 [1,4,0,9,0,0,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step220533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220534⟩, True.intro⟩, step220535⟩, step220536⟩, step220537⟩, True.intro⟩, True.intro⟩, step220538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81592 : Forces 13 101 10 [1,4,0,9,0,0,0,3,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step142395
  decide +kernel

theorem step220539 : Forces 13 101 12 [1,4,0,0,9,0,0,3,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step313827 : Forces 13 101 13 [1,4,11,0,9,0,0,3,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step384432 : Forces 13 101 14 [1,4,11,12,9,0,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step422222 : Forces 13 101 15 [1,4,11,12,9,13,0,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422223 : Forces 13 101 15 [1,4,11,12,9,13,14,3,7,0,6,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step422224 : Forces 13 101 15 [1,4,11,12,9,13,0,3,7,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step384433 : Forces 13 101 14 [1,4,11,12,9,13,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422223⟩, True.intro⟩, True.intro⟩, step422224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384434 : Forces 13 101 14 [1,4,11,12,9,0,13,3,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step384435 : Forces 13 101 14 [1,4,11,12,9,0,0,3,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step313828 : Forces 13 101 13 [1,4,11,12,9,0,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384433⟩, step384434⟩, True.intro⟩, True.intro⟩, step384435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384436 : Forces 13 101 14 [1,4,11,0,9,12,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step422225 : Forces 13 101 15 [1,4,11,13,9,12,0,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422226 : Forces 13 101 15 [1,4,11,13,9,12,14,3,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step422227 : Forces 13 101 15 [1,4,11,13,9,12,0,3,7,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step384437 : Forces 13 101 14 [1,4,11,13,9,12,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422226⟩, True.intro⟩, True.intro⟩, step422227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384438 : Forces 13 101 14 [1,4,11,0,9,12,13,3,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step384439 : Forces 13 101 14 [1,4,11,0,9,12,0,3,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step313829 : Forces 13 101 13 [1,4,11,0,9,12,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384437⟩, True.intro⟩, True.intro⟩, step384438⟩, True.intro⟩, True.intro⟩, step384439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313830 : Forces 13 101 13 [1,4,11,0,9,0,12,3,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step313831 : Forces 13 101 13 [1,4,11,0,9,0,0,3,7,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x154c831468a41852082902)] ?_
  decide +kernel

theorem step220540 : Forces 13 101 12 [1,4,11,0,9,0,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step313827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313828⟩, True.intro⟩, step313829⟩, step313830⟩, True.intro⟩, True.intro⟩, step313831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313832 : Forces 13 101 13 [1,4,0,11,9,0,0,3,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step384440 : Forces 13 101 14 [1,4,12,11,9,0,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step422228 : Forces 13 101 15 [1,4,12,11,9,13,0,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422229 : Forces 13 101 15 [1,4,12,11,9,13,14,3,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step422230 : Forces 13 101 15 [1,4,12,11,9,13,0,3,7,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step384441 : Forces 13 101 14 [1,4,12,11,9,13,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422229⟩, True.intro⟩, True.intro⟩, step422230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384442 : Forces 13 101 14 [1,4,12,11,9,0,13,3,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step384443 : Forces 13 101 14 [1,4,12,11,9,0,0,3,7,13,6,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step313833 : Forces 13 101 13 [1,4,12,11,9,0,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384441⟩, step384442⟩, True.intro⟩, True.intro⟩, step384443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384444 : Forces 13 101 14 [1,4,0,11,9,12,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step422231 : Forces 13 101 15 [1,4,13,11,9,12,0,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422232 : Forces 13 101 15 [1,4,13,11,9,12,14,3,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step422233 : Forces 13 101 15 [1,4,13,11,9,12,0,3,7,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step384445 : Forces 13 101 14 [1,4,13,11,9,12,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422232⟩, True.intro⟩, True.intro⟩, step422233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422234 : Forces 13 101 15 [1,4,0,11,9,12,13,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422235 : Forces 13 101 15 [1,4,14,11,9,12,13,3,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step422236 : Forces 13 101 15 [1,4,0,11,9,12,13,3,7,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step384446 : Forces 13 101 14 [1,4,0,11,9,12,13,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384447 : Forces 13 101 14 [1,4,0,11,9,12,0,3,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step313834 : Forces 13 101 13 [1,4,0,11,9,12,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384446⟩, True.intro⟩, True.intro⟩, step384447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384448 : Forces 13 101 14 [1,4,0,11,9,0,12,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step384449 : Forces 13 101 14 [1,4,13,11,9,0,12,3,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c83143188),(2,p 0x318c)] ?_
  decide +kernel

theorem step384450 : Forces 13 101 14 [1,4,0,11,9,13,12,3,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step384451 : Forces 13 101 14 [1,4,0,11,9,0,12,3,7,13,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step313835 : Forces 13 101 13 [1,4,0,11,9,0,12,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384449⟩, True.intro⟩, True.intro⟩, step384450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313836 : Forces 13 101 13 [1,4,0,11,9,0,0,3,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step220541 : Forces 13 101 12 [1,4,0,11,9,0,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step313832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313833⟩, True.intro⟩, True.intro⟩, step313834⟩, step313835⟩, True.intro⟩, True.intro⟩, step313836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313837 : Forces 13 101 13 [1,4,0,0,9,11,0,3,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step384452 : Forces 13 101 14 [1,4,12,0,9,11,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step422237 : Forces 13 101 15 [1,4,12,13,9,11,0,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422238 : Forces 13 101 15 [1,4,12,13,9,11,14,3,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step422239 : Forces 13 101 15 [1,4,12,13,9,11,0,3,7,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step384453 : Forces 13 101 14 [1,4,12,13,9,11,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422238⟩, True.intro⟩, True.intro⟩, step422239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384454 : Forces 13 101 14 [1,4,12,0,9,11,13,3,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step384455 : Forces 13 101 14 [1,4,12,0,9,11,0,3,7,13,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step313838 : Forces 13 101 13 [1,4,12,0,9,11,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384453⟩, True.intro⟩, True.intro⟩, step384454⟩, True.intro⟩, True.intro⟩, step384455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384456 : Forces 13 101 14 [1,4,0,12,9,11,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step422240 : Forces 13 101 15 [1,4,13,12,9,11,0,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422241 : Forces 13 101 15 [1,4,13,12,9,11,14,3,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step422242 : Forces 13 101 15 [1,4,13,12,9,11,0,3,7,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step384457 : Forces 13 101 14 [1,4,13,12,9,11,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422241⟩, True.intro⟩, True.intro⟩, step422242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422243 : Forces 13 101 15 [1,4,0,12,9,11,13,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440225 : Forces 13 101 16 [1,4,14,12,9,11,13,3,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step440226 : Forces 13 101 16 [1,4,14,12,9,11,13,3,7,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step422244 : Forces 13 101 15 [1,4,14,12,9,11,13,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step440225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422245 : Forces 13 101 15 [1,4,0,12,9,11,13,3,7,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step384458 : Forces 13 101 14 [1,4,0,12,9,11,13,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384459 : Forces 13 101 14 [1,4,0,12,9,11,0,3,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step313839 : Forces 13 101 13 [1,4,0,12,9,11,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384458⟩, True.intro⟩, True.intro⟩, step384459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384460 : Forces 13 101 14 [1,4,0,0,9,11,12,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step422246 : Forces 13 101 15 [1,4,13,0,9,11,12,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step422247 : Forces 13 101 15 [1,4,13,14,9,11,12,3,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step422248 : Forces 13 101 15 [1,4,13,0,9,11,12,3,7,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384461 : Forces 13 101 14 [1,4,13,0,9,11,12,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384462 : Forces 13 101 14 [1,4,0,13,9,11,12,3,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step384463 : Forces 13 101 14 [1,4,0,0,9,11,12,3,7,13,6,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step313840 : Forces 13 101 13 [1,4,0,0,9,11,12,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384461⟩, step384462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313841 : Forces 13 101 13 [1,4,0,0,9,11,0,3,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step220542 : Forces 13 101 12 [1,4,0,0,9,11,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step313837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313838⟩, step313839⟩, True.intro⟩, True.intro⟩, step313840⟩, True.intro⟩, True.intro⟩, step313841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220543 : Forces 13 101 12 [1,4,0,0,9,0,11,3,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x18c61218c6)] ?_
  decide +kernel

theorem step220544 : Forces 13 101 12 [1,4,0,0,9,0,0,3,7,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x2688e628d24418820c2)] ?_
  decide +kernel

theorem step142396 : Forces 13 101 11 [1,4,0,0,9,0,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step220539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220540⟩, step220541⟩, True.intro⟩, step220542⟩, step220543⟩, True.intro⟩, True.intro⟩, step220544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81593 : Forces 13 101 10 [1,4,0,0,9,0,0,3,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step142396
  decide +kernel

theorem step220545 : Forces 13 101 12 [1,4,0,0,0,9,0,3,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step313842 : Forces 13 101 13 [1,4,11,0,0,9,0,3,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step384464 : Forces 13 101 14 [1,4,11,12,0,9,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step422249 : Forces 13 101 15 [1,4,11,12,13,9,0,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422250 : Forces 13 101 15 [1,4,11,12,13,9,14,3,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step422251 : Forces 13 101 15 [1,4,11,12,13,9,0,3,7,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step384465 : Forces 13 101 14 [1,4,11,12,13,9,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422250⟩, True.intro⟩, True.intro⟩, step422251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384466 : Forces 13 101 14 [1,4,11,12,0,9,13,3,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step384467 : Forces 13 101 14 [1,4,11,12,0,9,0,3,7,13,6,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step313843 : Forces 13 101 13 [1,4,11,12,0,9,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384465⟩, True.intro⟩, step384466⟩, True.intro⟩, True.intro⟩, step384467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384468 : Forces 13 101 14 [1,4,11,0,12,9,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step422252 : Forces 13 101 15 [1,4,11,13,12,9,0,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422253 : Forces 13 101 15 [1,4,11,13,12,9,14,3,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step422254 : Forces 13 101 15 [1,4,11,13,12,9,0,3,7,14,6,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step384469 : Forces 13 101 14 [1,4,11,13,12,9,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422253⟩, True.intro⟩, True.intro⟩, step422254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384470 : Forces 13 101 14 [1,4,11,0,12,9,13,3,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step384471 : Forces 13 101 14 [1,4,11,0,12,9,0,3,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step313844 : Forces 13 101 13 [1,4,11,0,12,9,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384469⟩, True.intro⟩, True.intro⟩, step384470⟩, True.intro⟩, True.intro⟩, step384471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313845 : Forces 13 101 13 [1,4,11,0,0,9,12,3,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step313846 : Forces 13 101 13 [1,4,11,0,0,9,0,3,7,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step220546 : Forces 13 101 12 [1,4,11,0,0,9,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step313842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313843⟩, step313844⟩, True.intro⟩, step313845⟩, True.intro⟩, True.intro⟩, step313846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313847 : Forces 13 101 13 [1,4,0,11,0,9,0,3,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step384472 : Forces 13 101 14 [1,4,12,11,0,9,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step422255 : Forces 13 101 15 [1,4,12,11,13,9,0,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422256 : Forces 13 101 15 [1,4,12,11,13,9,14,3,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step422257 : Forces 13 101 15 [1,4,12,11,13,9,0,3,7,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step384473 : Forces 13 101 14 [1,4,12,11,13,9,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422256⟩, True.intro⟩, True.intro⟩, step422257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384474 : Forces 13 101 14 [1,4,12,11,0,9,13,3,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step384475 : Forces 13 101 14 [1,4,12,11,0,9,0,3,7,13,6,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step313848 : Forces 13 101 13 [1,4,12,11,0,9,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384473⟩, True.intro⟩, step384474⟩, True.intro⟩, True.intro⟩, step384475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384476 : Forces 13 101 14 [1,4,0,11,12,9,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step422258 : Forces 13 101 15 [1,4,13,11,12,9,0,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422259 : Forces 13 101 15 [1,4,13,11,12,9,14,3,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step422260 : Forces 13 101 15 [1,4,13,11,12,9,0,3,7,14,6,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step384477 : Forces 13 101 14 [1,4,13,11,12,9,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422259⟩, True.intro⟩, True.intro⟩, step422260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384478 : Forces 13 101 14 [1,4,0,11,12,9,13,3,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step384479 : Forces 13 101 14 [1,4,0,11,12,9,0,3,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step313849 : Forces 13 101 13 [1,4,0,11,12,9,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384478⟩, True.intro⟩, True.intro⟩, step384479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384480 : Forces 13 101 14 [1,4,0,11,0,9,12,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step384481 : Forces 13 101 14 [1,4,13,11,0,9,12,3,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step384482 : Forces 13 101 14 [1,4,0,11,13,9,12,3,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step384483 : Forces 13 101 14 [1,4,0,11,0,9,12,3,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step313850 : Forces 13 101 13 [1,4,0,11,0,9,12,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384481⟩, True.intro⟩, step384482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313851 : Forces 13 101 13 [1,4,0,11,0,9,0,3,7,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step220547 : Forces 13 101 12 [1,4,0,11,0,9,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step313847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313848⟩, True.intro⟩, step313849⟩, True.intro⟩, step313850⟩, True.intro⟩, True.intro⟩, step313851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313852 : Forces 13 101 13 [1,4,0,0,11,9,0,3,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step384484 : Forces 13 101 14 [1,4,12,0,11,9,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step422261 : Forces 13 101 15 [1,4,12,13,11,9,0,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422262 : Forces 13 101 15 [1,4,12,13,11,9,14,3,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step422263 : Forces 13 101 15 [1,4,12,13,11,9,0,3,7,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step384485 : Forces 13 101 14 [1,4,12,13,11,9,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422262⟩, True.intro⟩, True.intro⟩, step422263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384486 : Forces 13 101 14 [1,4,12,0,11,9,13,3,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step384487 : Forces 13 101 14 [1,4,12,0,11,9,0,3,7,13,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step313853 : Forces 13 101 13 [1,4,12,0,11,9,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384485⟩, True.intro⟩, True.intro⟩, step384486⟩, True.intro⟩, True.intro⟩, step384487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384488 : Forces 13 101 14 [1,4,0,12,11,9,0,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step422264 : Forces 13 101 15 [1,4,13,12,11,9,0,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422265 : Forces 13 101 15 [1,4,13,12,11,9,14,3,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step422266 : Forces 13 101 15 [1,4,13,12,11,9,0,3,7,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step384489 : Forces 13 101 14 [1,4,13,12,11,9,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422265⟩, True.intro⟩, True.intro⟩, step422266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384490 : Forces 13 101 14 [1,4,0,12,11,9,13,3,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step384491 : Forces 13 101 14 [1,4,0,12,11,9,0,3,7,13,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step313854 : Forces 13 101 13 [1,4,0,12,11,9,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384490⟩, True.intro⟩, True.intro⟩, step384491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384492 : Forces 13 101 14 [1,4,0,0,11,9,12,3,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step422267 : Forces 13 101 15 [1,4,13,0,11,9,12,3,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step422268 : Forces 13 101 15 [1,4,13,14,11,9,12,3,7,0,6,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step422269 : Forces 13 101 15 [1,4,13,0,11,9,12,3,7,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384493 : Forces 13 101 14 [1,4,13,0,11,9,12,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step422267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384494 : Forces 13 101 14 [1,4,0,13,11,9,12,3,7,0,6,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step384495 : Forces 13 101 14 [1,4,0,0,11,9,12,3,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step313855 : Forces 13 101 13 [1,4,0,0,11,9,12,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step384492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384493⟩, step384494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313856 : Forces 13 101 13 [1,4,0,0,11,9,0,3,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step220548 : Forces 13 101 12 [1,4,0,0,11,9,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step313852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313853⟩, step313854⟩, True.intro⟩, True.intro⟩, step313855⟩, True.intro⟩, True.intro⟩, step313856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220549 : Forces 13 101 12 [1,4,0,0,0,9,11,3,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e44d2c418820c2),(3,p 0x59218c6)] ?_
  decide +kernel

theorem step220550 : Forces 13 101 12 [1,4,0,0,0,9,0,3,7,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step142397 : Forces 13 101 11 [1,4,0,0,0,9,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step220545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220546⟩, step220547⟩, step220548⟩, True.intro⟩, step220549⟩, True.intro⟩, True.intro⟩, step220550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81594 : Forces 13 101 10 [1,4,0,0,0,9,0,3,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step142397
  decide +kernel

theorem step81595 : Forces 13 101 10 [1,4,0,0,0,0,9,3,7,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x326292314814a39344d2c518828c2),(1,p 0x326292314814a39344d2c418820c2),(4,p 0x1a59218c6)] ?_
  decide +kernel

theorem step81596 : Forces 13 101 10 [1,4,0,0,0,0,0,3,7,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step38951 : Forces 13 101 9 [1,4,0,0,0,0,0,3,7,0,6,2] [] Required := by
  refine splitGap ?_ step81590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81591⟩, step81592⟩, step81593⟩, step81594⟩, step81595⟩, True.intro⟩, True.intro⟩, step81596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17464 : Forces 13 101 8 [1,4,0,0,0,0,0,3,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step38951
  decide +kernel

end Pure13L101
